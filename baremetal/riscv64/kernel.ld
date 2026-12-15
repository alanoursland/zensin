/* Identity map the supervisor image. Only the two dedicated RX pages get
 * user aliases, one per Sv39 root. Keep the allocator's first MiB separate. */
OUTPUT_ARCH(riscv)
ENTRY(_start)
PHDRS {
    reset PT_LOAD FLAGS(5);
    text  PT_LOAD FLAGS(5);
    data  PT_LOAD FLAGS(6);
}
SECTIONS {
    . = 0x80000000;
    .reset : { KEEP(*(.text.reset)) } :reset
    ASSERT(SIZEOF(.reset) <= 4096, "reset code exceeds reserved frame")

    . = 0x80200000;
    .text : { KEEP(*(.text.boot)) *(.text .text.*) } :text
    .rodata : { *(.rodata .rodata.* .srodata .srodata.*) } :text
    .user_a ALIGN(4096) : { KEEP(*(.user.a)) } :text
    .user_b ALIGN(4096) : { KEEP(*(.user.b)) } :text
    ASSERT(SIZEOF(.user_a) <= 4096 && SIZEOF(.user_b) <= 4096, "user code exceeds page")

    . = ALIGN(4096);
    __rw_start = .;
    .data : { *(.data .data.* .sdata .sdata.*) } :data
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.bss .bss.* .sbss .sbss.* COMMON)
        . = ALIGN(16);
        __bss_end = .;
        . += 16384;
        __stack_top = .;
    } :data
    ASSERT(__stack_top <= 0x80400000, "kernel exceeds mapped image")
}
