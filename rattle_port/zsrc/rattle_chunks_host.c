/* Host for rattle_chunks.zs: its thread::join, and a main that runs its test.
 *
 * Written for the Zensin port of Rattle's chunks example (rattle_chunks.zs). It is not
 * translated from Rattle: Rattle's thread::join and its standard library were not read.
 * Copyright 2026 Alan Oursland.
 * Licensed under the Apache License, Version 2.0, like the rest of this folder. See
 * LICENSE-APACHE in this folder.
 *
 * Exits with 0 if every chunk got one call with its own number and elements, else 1, as
 * Rattle's examples/chunks/tests does. */
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

typedef uint64_t (*work_fn)(uint64_t, uint64_t, uint64_t);

extern void between(uint64_t first, uint64_t stop, uint64_t base, uint64_t len, uint64_t size,
                    work_fn work);
extern uint64_t chunks_test(void);

struct half {
    uint64_t first, stop, base, len, size;
    work_fn work;
};

static void *run_half(void *arg) {
    struct half *h = arg;
    between(h->first, h->stop, h->base, h->len, h->size, h->work);
    return NULL;
}

/* Runs the back half on a new thread and the front half on this one, then waits. Like
 * thread::join, being refused a thread stops the program. */
void join_halves(uint64_t first, uint64_t middle, uint64_t stop, uint64_t base, uint64_t len,
                 uint64_t split, uint64_t size, work_fn work) {
    struct half back = {middle, stop, base + split, len - split, size, work};
    pthread_t thread;
    if (pthread_create(&thread, NULL, run_half, &back) != 0) abort();
    between(first, middle, base, split, size, work);
    if (pthread_join(thread, NULL) != 0) abort();
}

int main(void) {
    return (int)chunks_test();
}
