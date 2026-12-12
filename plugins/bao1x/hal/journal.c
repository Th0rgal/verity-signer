#include "device.h"

extern uint32_t l_LeanKey_Fast_Journal_demoWord(uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_Journal_decodeDemo(uint32_t, uint32_t, uint32_t, uint32_t,
                                               uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);

static uint32_t decode(uint32_t slot, const uint32_t words[8]) {
    return l_LeanKey_Fast_Journal_decodeDemo(slot, words[0], words[1], words[2], words[3],
                                           words[4], words[5], words[6], words[7]);
}

int journal_read(uint32_t slots[2]) {
    uint32_t words[8];
    for (uint32_t slot = 0; slot < 2; ++slot) {
        if (!storage_read_block(slot, words)) return 0;
        slots[slot] = decode(slot, words);
        if (slots[slot] == UINT32_MAX) return 0;
    }
    return 1;
}

int journal_commit(uint32_t slot, uint32_t ticket) {
    uint32_t words[8];
    if (!ticket) return 0;
    for (uint32_t index = 0; index < 8; ++index)
        words[index] = l_LeanKey_Fast_Journal_demoWord(slot, ticket, index);
    if (decode(slot, words) == UINT32_MAX) return 0;
    return storage_commit_block(slot, words);
}
