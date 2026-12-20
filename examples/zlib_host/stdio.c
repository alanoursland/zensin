/* Host for the generated zlib decompressor (examples/zlib_inflate.zs). It only
 * moves bytes: it reads the input and an optional preset dictionary into the
 * module's buffers, calls an entry point, and writes the output. It mirrors the
 * command line of deflate-spec (specs/Deflate/Cli.lean), so the two can be
 * compared byte for byte.
 *
 *   zlib-inflate                        a raw DEFLATE stream (RFC 1951)
 *   zlib-inflate --zlib                 a zlib stream (RFC 1950)
 *   zlib-inflate --zlib --dictionary F  a zlib stream with preset dictionary F
 *
 * Writes the output to stdout and "consumed N" to stderr and exits 0, or
 * writes "error" and exits 1 when the stream is rejected, or "error capacity"
 * and exits 3 when a buffer is too small.
 *
 * Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define IN_CAP 1048576u
#define OUT_CAP 8388608u

extern uint8_t input[IN_CAP];
extern uint8_t window[OUT_CAP];
extern uint64_t out_start[1], out_len[1], consumed[1];
extern uint64_t inflate_raw(uint64_t n);
extern uint64_t zlib_decompress(uint64_t n, uint64_t dict_n, uint64_t have_dict);

/* Reads all of f into buf; returns the length, or cap + 1 if it does not fit. */
static size_t read_all(FILE *f, uint8_t *buf, size_t cap) {
    size_t n = 0, got;
    while ((got = fread(buf + n, 1, cap - n, f)) > 0) {
        n += got;
        if (n == cap) {
            int c = fgetc(f);
            if (c != EOF) return cap + 1;
        }
    }
    return n;
}

int main(int argc, char **argv) {
    int zlib = argc >= 2 && strcmp(argv[1], "--zlib") == 0;
    const char *dict_path = NULL;
    if (zlib && argc == 4 && strcmp(argv[2], "--dictionary") == 0) dict_path = argv[3];
    else if (argc != (zlib ? 2 : 1)) {
        fputs("usage: zlib-inflate [--zlib [--dictionary FILE]]\n", stderr);
        return 2;
    }
    size_t dict_n = 0;
    if (dict_path) {
        FILE *f = fopen(dict_path, "rb");
        if (!f) { perror(dict_path); return 2; }
        dict_n = read_all(f, window, OUT_CAP);
        fclose(f);
        if (dict_n > OUT_CAP) { fputs("error capacity\n", stderr); return 3; }
    }
    size_t n = read_all(stdin, input, IN_CAP);
    if (n > IN_CAP) { fputs("error capacity\n", stderr); return 3; }
    uint64_t status = zlib ? zlib_decompress(n, dict_n, dict_path != NULL) : inflate_raw(n);
    if (status == 1) { fputs("error\n", stderr); return 1; }
    if (status != 0) { fputs("error capacity\n", stderr); return 3; }
    fwrite(window + out_start[0], 1, out_len[0] - out_start[0], stdout);
    fprintf(stderr, "consumed %llu\n", (unsigned long long)consumed[0]);
    return 0;
}
