/* Platform boundary for the generated Zensin server. No protocol or document
 * state lives here. Both hosts expose a single short read or short write. */
#include <stdint.h>
extern uint64_t lsp_step(void);

#ifdef __wasm__
typedef struct { const void *ptr; uint32_t len; } Vec;
#define WASI(name) __attribute__((import_module("wasi_snapshot_preview1"), import_name(#name)))
WASI(fd_read) extern uint32_t fd_read(uint32_t, const Vec *, uint32_t, uint32_t *);
WASI(fd_write) extern uint32_t fd_write(uint32_t, const Vec *, uint32_t, uint32_t *);
WASI(proc_exit) extern void proc_exit(uint32_t) __attribute__((noreturn));

uint64_t lsp_read(uint8_t *p, uint64_t n) {
    Vec v = {p, (uint32_t)n};
    uint32_t got = 0;
    if (fd_read(0, &v, 1, &got) || got > n) proc_exit(1);
    return got;
}
uint64_t lsp_write(const uint8_t *p, uint64_t n) {
    Vec v = {p, (uint32_t)n};
    uint32_t sent = 0;
    if (fd_write(1, &v, 1, &sent) || sent > n) proc_exit(1);
    return sent;
}
void _start(void) {
    uint64_t status;
    do { status = lsp_step(); } while (status == 2);
    proc_exit((uint32_t)status);
}
#else
#include <stdlib.h>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#define read _read
#define write _write
#else
#include <unistd.h>
#endif
uint64_t lsp_read(uint8_t *p, uint64_t n) {
    int got = (int)read(0, p, (unsigned)n);
    if (got < 0) exit(1);
    return (uint64_t)got;
}
uint64_t lsp_write(const uint8_t *p, uint64_t n) {
    int sent = (int)write(1, p, (unsigned)n);
    if (sent < 0) exit(1);
    return (uint64_t)sent;
}
int main(void) {
#ifdef _WIN32
    if (_setmode(0, _O_BINARY) == -1 || _setmode(1, _O_BINARY) == -1) return 1;
#endif
    uint64_t status;
    do { status = lsp_step(); } while (status == 2);
    return (int)status;
}
#endif
