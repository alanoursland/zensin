/* Trusted QEMU virt platform glue. The gate emits the complete linked Zensin
 * program, including all hardware declarations, exactly once. */
#include "abi.h"
#include "rv64_kernel.c"

typedef uint64_t word;
typedef struct {
    word x[32];
    word pc, satp, data;
} Task;

extern char __rw_start[], __stack_top[], user_a[], user_b[], probe_a[], probe_b[];
extern void s_trap_entry(void);
extern _Noreturn void enter_user(Task *);

enum { A, B, PAGE = 4096, IMAGE = 0x80200000 };
enum { V = 1, R = 2, W = 4, X = 8, U = 16, ACCESSED = 64, DIRTY = 128 };
static _Alignas(PAGE) word supervisor[512], image[512], devices[512];
static Task tasks[2];
static word current, clean_reply_cap, denied, delivered, killed;

static void uart(const char *s) {
    while (*s) hw_uart_putc((unsigned char)*s++);
}

static void hex(word x) {
    if (x >= 16) hex(x >> 4);
    hw_uart_putc("0123456789abcdef"[x & 15]);
}

static _Noreturn void finish(unsigned code) {
    *(volatile uint32_t *)0x100000 = code;     /* virt SiFive test device */
    for (;;) __asm__ volatile ("wfi");
}

static _Noreturn void fail(unsigned line) {
    uart("FAIL line=0x"); hex(line);
    uart(" cause=0x"); hex(hw_read_scause());
    uart(" pc=0x"); hex(hw_read_sepc()); uart("\n");
    finish(0x13333);
}
#define CHECK(expr) do { if (!(expr)) fail(__LINE__); } while (0)

static word pte(word pa, word flags) {
    CHECK(!(pa & (PAGE - 1)) && !(pa >> 56));
    return Sv39Leaf_set_ppn(V | flags, pa >> 12);
}

static void map_supervisor(void) {
    /* Supervisor-only MMIO, allocator frames, and RX/RW image pages. */
    devices[0] = pte(0, R | W | ACCESSED | DIRTY);
    devices[128] = pte(0x10000000, R | W | ACCESSED | DIRTY);
    supervisor[0] = pte(RAM_BASE, R | W | ACCESSED | DIRTY);
    supervisor[1] = pte((word)image, 0);
    for (word pa = IMAGE; pa < (word)__stack_top; pa += PAGE) {
        word rights = pa < (word)__rw_start ? X : W | DIRTY;
        image[(pa - IMAGE) / PAGE] = pte(pa, R | ACCESSED | rights);
    }
}

static word *clear_page(word pa) {
    CHECK(pa > RAM_BASE && pa < RAM_BASE + TOTAL_FRAMES * PAGE && !(pa % PAGE));
    word *page = (word *)pa;
    for (unsigned i = 0; i < PAGE / sizeof(word); ++i) page[i] = 0;
    return page;
}

static void make_partition(word id, word code, word va) {
    Task *t = &tasks[id];
    word pt = 1 + 2 * id, data = pt + 1, asid = id + 1;
    word root_pa = RAM_BASE + pt * PAGE;
    /* boot_partition_domain enables translation itself. Seed its reserved
     * root with the common S-mode mappings before its first satp write. */
    CHECK(!is_frame_allocated(pt));
    word *root = clear_page(root_pa);
    root[0] = pte((word)devices, 0);
    root[2] = pte((word)supervisor, 0);
    t->satp = boot_partition_domain(pt, data, asid, (word)s_trap_entry, id, 3, id, asid);
    CHECK(t->satp && AsidTable_get_root_pt_pa(asid) == root_pa);
    CHECK(SatpCsr_get_asid(t->satp) == asid && SatpCsr_get_mode(t->satp) == 8);
    t->data = RAM_BASE + data * PAGE;
    CHECK(check_cap_access(id, t->data, PAGE, 3) == STATUS_OK);
    clear_page(t->data);
    word *middle = clear_page(alloc_specific_frame(5 + 2 * id));
    word *leaf = clear_page(alloc_specific_frame(6 + 2 * id));
    leaf[0] = pte(code, U | R | X | ACCESSED);
    leaf[(va - USER_TEXT) / PAGE] = pte(t->data, U | R | W | ACCESSED | DIRTY);
    middle[0] = pte((word)leaf, 0);
    root[1] = pte((word)middle, 0);
    t->pc = USER_TEXT;
    t->x[2] = va + PAGE;
}

static _Noreturn void resume(word id) {
    CHECK(id <= B && !(killed & (1UL << id)) && read_thread_state(id) == THREAD_READY);
    current = id;
    Task *t = &tasks[id];
    hw_write_satp(t->satp);
    hw_sfence_vma();
    record_tlb_shootdown(id + 1);
    hw_write_sepc(t->pc);
    enter_user(t);
}

_Noreturn void boot(void) {
    CHECK(alloc_specific_frame(0) == RAM_BASE);   /* M-mode reset page */
    map_supervisor();
    make_partition(A, (word)user_a, A_DATA);
    make_partition(B, (word)user_b, B_DATA);
    CHECK(tasks[A].satp != tasks[B].satp);
    CHECK(check_cap_access(A, tasks[B].data, 8, 1) == STATUS_DENIED);
    CHECK(check_cap_access(B, tasks[A].data, 8, 1) == STATUS_DENIED);
    establish_badged_ipc_channel(0, B, A, B_RECV, A_SEND, BADGE_A);
    establish_badged_ipc_channel(1, A, B, A_RECV, B_SEND, BADGE_B);
    CHECK(seal_send_cap(A_SEND) == STATUS_OK && seal_send_cap(B_SEND) == STATUS_OK);
    clean_reply_cap = ecc_vault[B_SEND];
    uart("SV39 ready asids=1,2\n");
    resume(B);
}

static void send(Task *t, word cap, word payload) {
    CHECK(cap == A_SEND || cap == B_SEND);
    word status = dispatch_sealed_ipc(current, current, t->data + PAGE - 8, cap, payload);
    CHECK(ep_caps[cap * CAP_STRIDE + 2] == 0);
    t->x[10] = status;
    if (current == A && cap == B_SEND) {
        CHECK(!denied && !delivered && status == STATUS_DENIED);
        CHECK(read_thread_state(B) == THREAD_BLOCKED_RECV && read_thread_msg(B) == 0);
        denied = 1;
        uart("DENIED wrong owner\n");
        return;
    }
    word peer = current ^ 1;
    CHECK(denied && status == IPC_OK && read_thread_state(peer) == THREAD_READY);
    Task *receiver = &tasks[peer];
    receiver->x[10] = read_thread_msg(peer);
    receiver->x[11] = read_thread_badge(peer);
    CHECK(receiver->x[10] == payload && receiver->x[11] == (current == A ? BADGE_A : BADGE_B));
    uart(current == A ? "IPC A>B msg=" : "IPC B>A msg=");
    hex(receiver->x[10]); uart(" badge="); hex(receiver->x[11]); uart("\n");
    if (current == A) {
        CHECK(!delivered && payload == REQUEST && ecc_vault[B_SEND] == clean_reply_cap);
        /* Hamming position 3 carries data bit 0, the actual RIGHT_SEND bit.
         * Force a physical memory upset between request and reply. */
        volatile word *codeword = &ecc_vault[B_SEND];
        *codeword ^= 1UL << 3;
        CHECK((*codeword ^ clean_reply_cap) == (1UL << 3));
        uart("SEU B_SEND bit=3\n");
    } else {
        CHECK(delivered == 1 && payload == REQUEST + 1);
        CHECK(ecc_stats[1] == 1 && ecc_stats[2] == 0 && ecc_vault[B_SEND] == clean_reply_cap);
        uart("SECDED healed=1 restored\n");
    }
    ++delivered;
}

static _Noreturn void page_fault(Task *t, word pc) {
    word bad;
    __asm__ volatile ("csrr %0, stval" : "=r"(bad));
    CHECK(kernel_trap_handler(0, 0) == TRAP_ACTION_KILL_TASK);
    CHECK(delivered == 2 && bad == (current == A ? B_DATA : A_DATA));
    word offset = current == A ? (word)probe_a - (word)user_a : (word)probe_b - (word)user_b;
    CHECK(pc == USER_TEXT + offset);
    /* Check the markers actually written by each U-mode program. */
    CHECK(*(volatile word *)(t->data + PAGE - 8) == REQUEST);
    if (current == A) CHECK(*(volatile word *)(t->data + PAGE - 16) == REQUEST + 1);
    uart(current == A ? "ISOLATED A fault=" : "ISOLATED B fault=");
    hex(bad); uart("\n");
    killed |= 1UL << current;
    if (current == B) resume(schedule_next_ready(B));
    CHECK(killed == 3 && kernel_counters[0] == 5 && kernel_counters[2] == 2);
    CHECK(kernel_counters[1] == 0 && kernel_counters[3] == 0);
    uart("PASS rv64 ipc=2 denied=1 healed=1 faults=2\n");
    finish(0x5555);
}

_Noreturn void handle_trap(Task *t) {
    word sstatus, satp;
    __asm__ volatile ("csrr %0, sstatus" : "=r"(sstatus));
    __asm__ volatile ("csrr %0, satp" : "=r"(satp));
    CHECK(!(sstatus & 0x100) && t == &tasks[current] && satp == t->satp);
    word pc = hw_read_sepc();
    CHECK(pc >= USER_TEXT && pc < USER_TEXT + PAGE);
    if (hw_read_scause() == SCAUSE_LOAD_PAGE_FAULT) page_fault(t, pc);
    CHECK(hw_read_scause() == SCAUSE_ECALL_UMODE);
    word op = t->x[10], cap = t->x[11], next = current;
    if (op == RECV) {
        CHECK(cap == (current == A ? A_RECV : B_RECV));
        CHECK(kernel_trap_handler(op, cap) == TRAP_ACTION_RESUME);
        CHECK(ipc_wait_recv(current, cap) == IPC_OK);
        CHECK(read_thread_state(current) == THREAD_BLOCKED_RECV);
        next = schedule_next_ready(current);
    } else {
        CHECK(op == SEND);
        send(t, cap, t->x[12]);
    }
    t->pc = hw_read_sepc();
    CHECK(t->pc == pc + 4);
    resume(next);
}
