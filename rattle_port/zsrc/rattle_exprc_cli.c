/* Translated from Rattle (https://github.com/anthropics/rattle)
 * Source: rattle/examples/exprc/cli/src/main.rt, at commit 3237c1496bb7566637d2bacf51c67d8c984d4e56
 * Copyright 2026 Anthropic PBC
 * Licensed under the Apache License, Version 2.0. See LICENSE-APACHE in this folder.
 * Modified: translated from Rattle to C, as the host of rattle_exprc.zs. Zensin has no
 * system calls, so this host does the reading and writing that main.rt does, and calls the
 * module's entry points. Input that doesn't fit the module's buffers exits with 3, where
 * Rattle would stop with out_of_memory. The --interpret option, which prints what the
 * program would print, is added for testing.
 *
 * Reads an expression, and writes an executable:
 *
 *   echo 1 2 add 7 mul neg | rattle-exprc > program
 *
 * With --interpret, writes what the executable would print instead. */
#include <errno.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>

#define IN_CAP 1048576u

extern uint8_t text[IN_CAP];
extern uint8_t out[];
extern uint64_t out_len[1];
extern uint8_t printed[];
extern uint64_t printed_len[1];
extern uint64_t full[1];
extern uint64_t exprc_parse(uint64_t n);
extern uint64_t exprc_compile(uint64_t root);
extern uint64_t exprc_interpret(uint64_t root);

enum { INPUT = 0, OUTPUT = 1, MESSAGES = 2 };
enum { COMPILED = 0, BAD_SYNTAX = 1, IO_FAILED = 2, NO_ROOM = 3 };
#define ERR UINT64_MAX

/* A write may take only some of the bytes. */
static int write_all(int file, const uint8_t *bytes, size_t n) {
    while (n > 0) {
        ssize_t written = write(file, bytes, n);
        if (written < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        bytes += written;
        n -= (size_t)written;
    }
    return 0;
}

/* Reads all of standard input into text; returns its length, IN_CAP + 1 if it doesn't fit,
 * or -1 if a read fails. */
static long read_input(void) {
    size_t n = 0;
    for (;;) {
        uint8_t extra;
        uint8_t *into = n < IN_CAP ? text + n : &extra;
        size_t room = n < IN_CAP ? IN_CAP - n : 1;
        ssize_t count = read(INPUT, into, room);
        if (count < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (count == 0) return (long)n;
        if (n >= IN_CAP) return (long)IN_CAP + 1;
        n += (size_t)count;
    }
}

static int usage(void) {
    static const char a[] = "usage: echo 1 2 add 7 mul neg | cli > program\n";
    static const char b[] =
        "It takes signed 64-bit integers and neg, not, add, sub, mul, and, or, xor.\n";
    (void)write_all(MESSAGES, (const uint8_t *)a, sizeof a - 1);
    (void)write_all(MESSAGES, (const uint8_t *)b, sizeof b - 1);
    return BAD_SYNTAX;
}

int main(int argc, char **argv) {
    int interpret = argc == 2 && strcmp(argv[1], "--interpret") == 0;
    if (argc > 2 || (argc == 2 && !interpret)) return usage();
    long n = read_input();
    if (n < 0) return IO_FAILED;
    if ((unsigned long)n > IN_CAP) return NO_ROOM;
    uint64_t root = exprc_parse((uint64_t)n);
    if (root == ERR) return full[0] ? NO_ROOM : usage();
    if (interpret) {
        exprc_interpret(root);
        return write_all(OUTPUT, printed, printed_len[0]) == 0 ? COMPILED : IO_FAILED;
    }
    if (exprc_compile(root) != 0) return NO_ROOM;
    return write_all(OUTPUT, out, out_len[0]) == 0 ? COMPILED : IO_FAILED;
}
