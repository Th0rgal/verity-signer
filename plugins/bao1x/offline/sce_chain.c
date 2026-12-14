#include "../hal/sce.h"

#if !defined(LEANKEY_OFFLINE_SCE_CHAIN) || !__STDC_HOSTED__
#error "Host-only candidate: enable LEANKEY_OFFLINE_SCE_CHAIN explicitly"
#endif

struct chain_io {
    void (*write_msg)(unsigned index, uint32_t word);
    int (*run)(void);
    uint32_t (*read_hout)(unsigned index);
    int (*idle)(void);
};

int sce_chain_candidate(const struct chain_io *io, uint8_t region[58],
                        unsigned start, unsigned stop)
{
    if (!io || !io->write_msg || !io->run || !io->read_hout || !io->idle ||
        !region || start > stop || stop > 15)
        return 0;
    if (start == stop)
        return 1;

    uint8_t state[200] = {0};
    for (unsigned byte = 0; byte < 58; ++byte)
        state[byte] = region[byte];
    state[58] = 1;
    state[135] = 0x80;

    for (unsigned step = start; step < stop; ++step) {
        if (!io->idle())
            return 0;
        for (unsigned byte = 0; byte < 4; ++byte)
            state[39 - byte] = (uint8_t)(step >> (8 * byte));
        unsigned first = step == start ? 0 : 9;
        unsigned limit = step == start ? 50 : 15;
        for (unsigned word = first; word < limit; ++word) {
            uint32_t value = 0;
            for (unsigned byte = 0; byte < 4; ++byte)
                value |= (uint32_t)state[4 * word + byte] << (8 * byte);
            io->write_msg(word ^ 1u, value);
        }
        if (!io->run())
            return 0;
        for (unsigned word = 0; word < 5; ++word) {
            uint32_t value = io->read_hout(word ^ 1u);
            for (unsigned byte = 0; byte < 4 && 4 * word + byte < 18; ++byte)
                state[40 + 4 * word + byte] = (uint8_t)(value >> (8 * byte));
        }
        if (!io->idle())
            return 0;
    }
    for (unsigned byte = 36; byte < 58; ++byte)
        region[byte] = state[byte];
    return 1;
}
