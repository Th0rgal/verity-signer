/* Host: cc -std=c99 offline/charged_test.c hal/charged.c hal/journal.c */
#include "../hal/charged.h"
#include "../hal/device.h"
#include "../hal/persistence.h"
#include <assert.h>
#include <string.h>

static uint32_t counters[34], pages[2][8], writes, increments;
static int blank[2], fail_write, fail_read, fail_increment, bad_postwrite;

uint32_t l_LeanKey_Fast_Journal_target(uint32_t left, uint32_t right) {
    return left <= right ? 0u : 1u;
}

/* Mock record codec, shared with the production journal wrapper. */
uint32_t l_LeanKey_Fast_Journal_demoWord(uint32_t slot, uint32_t ticket, uint32_t index) {
    return index == 6 ? ticket : index == 7 ? ~ticket : 0x12340000u + slot * 8 + index;
}

uint32_t l_LeanKey_Fast_Journal_decodeDemo(uint32_t slot, uint32_t a, uint32_t b, uint32_t c,
        uint32_t d, uint32_t e, uint32_t f, uint32_t ticket, uint32_t check) {
    uint32_t record[] = {a, b, c, d, e, f, ticket, check};
    for (unsigned i = 0; i < 8; ++i)
        if (record[i] != l_LeanKey_Fast_Journal_demoWord(slot, ticket, i)) return UINT32_MAX;
    return ticket <= 340000 ? ticket : UINT32_MAX;
}

static void record(unsigned slot, uint32_t ticket) {
    for (unsigned i = 0; i < 8; ++i)
        pages[slot][i] = l_LeanKey_Fast_Journal_demoWord(slot, ticket, i);
}

int charged_page_confirmed_blank(uint32_t slot) { return blank[slot]; }

int storage_read_block(uint32_t slot, uint32_t words[8]) {
    assert(slot < 2);
    memcpy(words, pages[slot], sizeof pages[slot]);
    return 1;
}

int storage_commit_block(uint32_t slot, const uint32_t words[8]) {
    assert(slot < 2);
    ++writes;
    if (fail_write == (int)slot) return 0;
    memcpy(pages[slot], words, sizeof pages[slot]);
    blank[slot] = 0;
    if (bad_postwrite) pages[slot][7] ^= 1;
    return 1;
}

int bao1x_counter_read(uint32_t slot, uint32_t *value) {
    assert(slot >= 128 && slot <= 161);
    *value = counters[slot - 128];
    return fail_read != (int)slot;
}

int bao1x_counter_increment(uint32_t slot, uint32_t expected) {
    assert(slot >= 128 && slot <= 161 && expected < 10000);
    assert(counters[slot - 128] == expected);
    if (fail_increment) return 0;
    ++increments;
    ++counters[slot - 128];
    return 1;
}

int main(void) {
    uint32_t pair[2] = {77, 88};
    fail_write = -1;
    assert(!charged_read(pair) && pair[0] == 77 && pair[1] == 88);
    assert(!charged_commit(0, 1) && !charged_initialize() && writes == 0);
    blank[0] = 1;
    assert(!charged_initialize() && writes == 0);
    blank[1] = 1;
    record(1, 1);
    assert(!charged_initialize() && writes == 0);
    memset(pages[1], 0, sizeof pages[1]);
    fail_write = 1;
    assert(!charged_initialize() && writes == 2);
    fail_write = -1;
    assert(charged_initialize() && writes == 3);
    assert(charged_initialize() && writes == 3 && increments == 0);

    assert(!charged_commit(1, 1) && !charged_commit(0, 2) && !charged_commit(0, 0));
    fail_read = 161;
    assert(!charged_commit(0, 1));
    fail_read = -1;
    fail_increment = 1;
    assert(!charged_commit(0, 1) && writes == 3 && increments == 0);
    fail_increment = 0;
    assert(charged_commit(0, 1) && counters[0] == 1);
    assert(!charged_commit(0, 1) && !charged_initialize());
    fail_write = 1;
    assert(!charged_commit(1, 2) && counters[0] == 2);
    fail_write = -1;
    assert(!charged_read(pair) && !charged_commit(1, 2) && !charged_initialize());
    assert(increments == 2);

    counters[0] = 9999;
    record(0, 9999);
    record(1, 9998);
    assert(charged_commit(1, 10000) && counters[0] == 10000);
    assert(charged_commit(0, 10001) && counters[1] == 1);
    counters[1] = 0;
    counters[33] = 1;
    assert(!charged_read(pair)); /* Same sum, hole in prefix. */
    counters[33] = 0;
    counters[0] = 10001;
    assert(!charged_read(pair)); /* Same sum, exhausted word over limit. */
    for (unsigned i = 0; i < 34; ++i) counters[i] = 10000;
    counters[33] = 9999;
    record(0, 339999);
    record(1, 339998);
    assert(charged_commit(1, 340000) && counters[33] == 10000);
    assert(!charged_commit(0, 340001) && charged_read(pair));
    record(0, 339998);
    assert(!charged_read(pair)); /* Recovered max matches but pair has a gap. */
    record(0, 340000);
    assert(!charged_read(pair)); /* Nonzero tie. */
    memset(counters, 0, sizeof counters);
    record(0, 0);
    record(1, 0);
    bad_postwrite = 1;
    assert(!charged_commit(0, 1) && !charged_read(pair));
    return 0;
}
