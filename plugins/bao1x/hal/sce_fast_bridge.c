#include "device.h"
#include "sce_fast.h"

extern uint8_t *l_LeanKey_Fast_wotsValues(uint8_t *state, uint32_t layer, uint32_t tree,
                                         uint32_t leaf, uint8_t signing);
extern uint8_t *l_LeanKey_Fast_put32(uint8_t *state, uint32_t off, uint32_t val);
extern uint8_t *l_LeanKey_Fast_copy(uint8_t *state, uint32_t src, uint32_t dst, uint32_t len);

uint8_t *leankey_sce_permute(uint8_t *state)
{
    if (state != arena || !sce_permute(state))
        __builtin_trap();
    return state;
}

uint8_t *leankey_sce_sponge(uint8_t dom, uint64_t src, uint64_t dst, uint8_t *state)
{
    uint32_t src_off = (uint32_t)src;
    uint32_t src_len = (uint32_t)(src >> 32);
    uint32_t dst_off = (uint32_t)dst;
    uint32_t dst_len = (uint32_t)(dst >> 32);
    if (state != arena ||
        src_off < 400u || src_off > 65536u || src_len > 65536u - src_off ||
        dst_off < 400u || dst_off > 65536u || dst_len > 65536u - dst_off ||
        !sce_fast_sponge(dom, src_off, src_len, dst_off, dst_len, state))
        __builtin_trap();
    return state;
}

uint8_t *leankey_sce_chainF(uint64_t r_packed, uint8_t *state, uint32_t j, uint32_t stop)
{
    uint32_t off = (uint32_t)r_packed;
    uint32_t len = (uint32_t)(r_packed >> 32);
    if (state != arena || off < 400u || len < 58u || len > 65536u || off > 65536u - len)
        __builtin_trap();
    if (j >= stop)
        return state;
    if (!sce_fast_chain(off, state, j, stop))
        __builtin_trap();
    return state;
}

uint8_t *leankey_sce_forsLevel(uint8_t *state, uint32_t base, uint32_t width,
                               uint32_t stride, uint32_t pos)
{
    if (state != arena)
        __builtin_trap();
    if (pos >= width)
        return state;
    if ((stride != 18u && stride != 36u) ||
        (uint64_t)width * stride > 65536u - 4096u ||
        (uint64_t)width * 18u > 65536u - 4096u ||
        !sce_fast_fors_level(state, base, width, stride, pos))
        __builtin_trap();
    return state;
}

uint8_t *leankey_sce_tryCounter(uint8_t *state, uint32_t layer, uint32_t tree,
                                uint32_t leaf, uint32_t dst, uint32_t counter)
{
    if (state != arena)
        __builtin_trap();
    uint32_t found = 0;
    int status = sce_fast_try_counter(state, counter, &found);
    if (status < 0)
        __builtin_trap();
    if (status == 0) {
        state[646] = 1;
        return state;
    }
    state = l_LeanKey_Fast_wotsValues(state, layer, tree, leaf, 1);
    state = l_LeanKey_Fast_put32(state, 3236u, found);
    return l_LeanKey_Fast_copy(state, 3236u, dst, 652u);
}
