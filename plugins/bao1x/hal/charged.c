#include "charged.h"
#include "device.h"
#include "persistence.h"

#define FIRST_COUNTER 128u
#define LAST_COUNTER 161u
#define PER_COUNTER 10000u
#define CAPACITY ((LAST_COUNTER - FIRST_COUNTER + 1u) * PER_COUNTER)

extern uint32_t l_LeanKey_Fast_Journal_target(uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_Journal_demoWord(uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_Journal_decodeDemo(uint32_t, uint32_t, uint32_t, uint32_t,
                                                  uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern int charged_page_confirmed_blank(uint32_t) __attribute__((weak));

static int counter_total(uint32_t *total) {
    uint32_t sum = 0;
    int tail = 0;
    for (uint32_t slot = FIRST_COUNTER; slot <= LAST_COUNTER; ++slot) {
        uint32_t value;
        if (!bao1x_counter_read(slot, &value) || value > PER_COUNTER || (tail && value))
            return 0;
        sum += value;
        if (value < PER_COUNTER) tail = 1;
    }
    *total = sum;
    return 1;
}

int charged_read(uint32_t pair[2]) {
    uint32_t total, records[2];
    if (!pair || !counter_total(&total) || !journal_read(records)) return 0;
    uint32_t older = l_LeanKey_Fast_Journal_target(records[0], records[1]);
    if (older > 1 || records[older ^ 1u] != total ||
        records[older] != (total ? total - 1u : 0u)) return 0;
    pair[0] = records[0];
    pair[1] = records[1];
    return 1;
}

int charged_commit(uint32_t slot, uint32_t ticket) {
    uint32_t before[2], after[2];
    if (slot > 1 || !ticket || ticket > CAPACITY || !charged_read(before)) return 0;
    if (slot != l_LeanKey_Fast_Journal_target(before[0], before[1]) ||
        ticket != before[slot ^ 1u] + 1u) return 0;
    uint32_t consumed = ticket - 1u;
    if (!bao1x_counter_increment(FIRST_COUNTER + consumed / PER_COUNTER, consumed % PER_COUNTER))
        return 0;
    if (!journal_commit(slot, ticket) || !charged_read(after)) return 0;
    return after[slot] == ticket && after[slot ^ 1u] == before[slot ^ 1u];
}

int charged_initialize(void) {
    uint32_t total, words[8], pair[2];
    unsigned blank = 0;
    if (!counter_total(&total) || total != 0) return 0;
    /* Check both pages before changing either one. */
    for (uint32_t slot = 0; slot < 2; ++slot) {
        if (!storage_read_block(slot, words)) return 0;
        uint32_t ticket = l_LeanKey_Fast_Journal_decodeDemo(slot, words[0], words[1], words[2],
                                  words[3], words[4], words[5], words[6], words[7]);
        if (ticket == 0) continue;
        if (ticket != UINT32_MAX || !charged_page_confirmed_blank ||
            charged_page_confirmed_blank(slot) != 1) return 0;
        blank |= 1u << slot;
    }
    for (uint32_t slot = 0; slot < 2; ++slot) {
        if (!(blank & (1u << slot))) continue;
        for (unsigned i = 0; i < 8; ++i)
            words[i] = l_LeanKey_Fast_Journal_demoWord(slot, 0, i);
        if (!storage_commit_block(slot, words)) return 0;
    }
    return charged_read(pair) && pair[0] == 0 && pair[1] == 0;
}
