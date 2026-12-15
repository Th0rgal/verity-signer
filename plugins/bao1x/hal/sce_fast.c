#include "sce_fast_internal.h"

static unsigned session;
static int retention_ok;

int sce_idle(void)
{
    sce_fence_io();
    if (!(SCE_HCLKGR & 2u))
        return 0;
    if (!(SCE_GLOBAL[SCE_SUBEN] & (1u << 3)) || SCE_GLOBAL[SCE_BUS_OPTIONS] != 0)
        return 0;
    return SCE_GLOBAL[SCE_BUSY] == 0 && SCE_HASH[SCE_FSM] == 0 &&
           SCE_GLOBAL[SCE_ERRORS] == 0 && SCE_GLOBAL[SCE_ACCESS_ERRORS] == 0;
}

static void zero_msg(void)
{
    for (unsigned i = 0; i < 50u; ++i)
        SCE_MSG[i] = 0;
    sce_fence_io();
}

int sce_fail(void)
{
    session = SCE_SESSION_FAILED;
    retention_ok = 0;
    zero_msg();
    return 0;
}

int sce_enter_op(void)
{
    if (session != SCE_SESSION_READY || !sce_idle())
        return sce_fail();
    session = SCE_SESSION_BUSY;
    return 1;
}

int sce_leave_op(void)
{
    if (session != SCE_SESSION_BUSY || !sce_idle())
        return sce_fail();
    session = SCE_SESSION_READY;
    return 1;
}

int sce_pre_run(void)
{
    if (session != SCE_SESSION_BUSY || !sce_idle())
        return sce_fail();
    if (SCE_HASH[SCE_FUNC] != 6u || (SCE_HASH[SCE_FLAGS] & SCE_MFSM_DONE))
        return sce_fail();
    return 1;
}

int sce_trigger_and_wait(void)
{
    sce_fence_io();
    SCE_HASH[SCE_START] = 0x5au;
    sce_fence_io();
    for (unsigned poll = 0; poll < 100000u; ++poll) {
        if ((SCE_HASH[SCE_FLAGS] & SCE_MFSM_DONE) && sce_idle()) {
            SCE_HASH[SCE_FLAGS] = SCE_MFSM_DONE;
            sce_fence_io();
            return 1;
        }
    }
    return sce_fail();
}

int sce_is_ready(void)
{
    return session == SCE_SESSION_READY;
}

int sce_is_retention_ok(void)
{
    return retention_ok;
}

int sce_init(void)
{
    if (session != SCE_SESSION_CLOSED || !sce_idle())
        return sce_fail();
    SCE_HASH[SCE_FUNC] = 6u;
    SCE_HASH[SCE_COUNT] = 0u;
    SCE_HASH[SCE_OPTIONS] = 0u;
    SCE_HASH[SCE_SWAP] = 0u;
    SCE_HASH[SCE_MSG_PTR] = 0u;
    SCE_HASH[SCE_HOUT2_PTR] = 0u;
    SCE_HASH[SCE_FLAGS] = SCE_TRANSFER_FLAGS;
    sce_fence_io();
    if (SCE_HASH[SCE_FUNC] != 6u || SCE_HASH[SCE_COUNT] || SCE_HASH[SCE_OPTIONS] ||
        SCE_HASH[SCE_SWAP] || SCE_HASH[SCE_MSG_PTR] || SCE_HASH[SCE_HOUT2_PTR] ||
        (SCE_HASH[SCE_FLAGS] & SCE_MFSM_DONE))
        return sce_fail();
    session = SCE_SESSION_READY;
    return 1;
}

int sce_fast_retained(void)
{
    return session == SCE_SESSION_READY && retention_ok == 1;
}

void sce_fast_set_retained(int retained)
{
    retention_ok = (session != SCE_SESSION_FAILED && retained) ? 1 : 0;
}

void sce_fast_poison(void)
{
    session = SCE_SESSION_FAILED;
    retention_ok = 0;
    zero_msg();
}

int sce_clear(void)
{
    if (!sce_enter_op()) {
        zero_msg();
        return 0;
    }
    zero_msg();
    if (!sce_pre_run() || !sce_trigger_and_wait())
        return 0;
    zero_msg();
    session = SCE_SESSION_CLOSED;
    return 1;
}

int sce_fast_run_raw(const uint32_t *words50, unsigned lo, unsigned hi, uint32_t out5[5])
{
    uint32_t hbuf[5];
    if (!words50 || !out5 || lo > hi || hi > 50u)
        return sce_fail();
    if (!sce_enter_op() || !sce_pre_run())
        return 0;
    for (unsigned w = lo; w < hi; ++w)
        sce_write_msg(w, words50[w]);
    if (!sce_trigger_and_wait())
        return 0;
    for (unsigned w = 0; w < 5u; ++w)
        hbuf[w] = sce_read_hout(w);
    if (!sce_leave_op())
        return 0;
    for (unsigned w = 0; w < 5u; ++w)
        out5[w] = hbuf[w];
    return 1;
}

int sce_permute(uint8_t *state)
{
    uint32_t result[50];
    if (!state)
        return sce_fail();
    if (!sce_enter_op() || !sce_pre_run())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        sce_write_msg(w, sce_read_u32(state + 4u * w));
    if (!sce_trigger_and_wait())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        result[w] = sce_read_hout(w);
    if (!sce_leave_op())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        sce_write_u32(state + 4u * w, result[w]);
    return 1;
}

int sce_fast_sponge(uint8_t dom, uint32_t src_off, uint32_t src_len,
                    uint32_t dst_off, uint32_t dst_len, uint8_t *arena_ptr)
{
    uint32_t hstate[50];
    if (!arena_ptr ||
        src_off < 400u || src_off > 65536u || src_len > 65536u - src_off ||
        dst_off < 400u || dst_off > 65536u || dst_len > 65536u - dst_off)
        return sce_fail();
    if (!sce_enter_op()) {
        sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
        return 0;
    }
    const uint8_t *src = arena_ptr + src_off;
    uint32_t rem = src_len;
    unsigned first_block = 1u;

    while (rem >= 136u) {
        if (!sce_pre_run()) {
            sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
            return 0;
        }
        if (first_block) {
            for (unsigned w = 0; w < 34u; ++w)
                sce_write_msg(w, sce_read_u32(src + 4u * w));
            for (unsigned w = 34u; w < 50u; ++w)
                sce_write_msg(w, 0u);
        } else {
            for (unsigned w = 0; w < 34u; ++w)
                sce_write_msg(w, sce_read_hout(w) ^ sce_read_u32(src + 4u * w));
            for (unsigned w = 34u; w < 50u; ++w)
                sce_write_msg(w, sce_read_hout(w));
        }
        if (!sce_trigger_and_wait()) {
            sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
            return 0;
        }
        src += 136u;
        rem -= 136u;
        first_block = 0u;
    }

    if (!sce_pre_run()) {
        sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
        return 0;
    }
    unsigned full_words = rem >> 2;
    for (unsigned w = 0; w < full_words; ++w) {
        uint32_t word = sce_read_u32(src + 4u * w);
        sce_write_msg(w, first_block ? word : (sce_read_hout(w) ^ word));
    }
    uint32_t tail = 0u;
    unsigned left = rem & 3u;
    for (unsigned b = 0; b < left; ++b)
        tail |= (uint32_t)src[4u * full_words + b] << (8u * b);
    tail ^= (uint32_t)dom << (8u * left);
    if (full_words == 33u)
        tail ^= 0x80000000u;
    sce_write_msg(full_words, first_block ? tail : (sce_read_hout(full_words) ^ tail));
    for (unsigned w = full_words + 1u; w < 33u; ++w)
        sce_write_msg(w, first_block ? 0u : sce_read_hout(w));
    if (full_words < 33u)
        sce_write_msg(33u, first_block ? 0x80000000u : (sce_read_hout(33u) ^ 0x80000000u));
    for (unsigned w = 34u; w < 50u; ++w)
        sce_write_msg(w, first_block ? 0u : sce_read_hout(w));
    if (!sce_trigger_and_wait()) {
        sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
        return 0;
    }

    uint8_t *dst = arena_ptr + dst_off;
    uint32_t drem = dst_len;
    while (drem > 0u) {
        uint32_t chunk = drem < 136u ? drem : 136u;
        uint32_t dwords = chunk >> 2;
        unsigned dtail = chunk & 3u;
        unsigned need = dwords + (dtail ? 1u : 0u);
        unsigned total = (drem > chunk) ? 50u : need;
        for (unsigned w = 0; w < total; ++w)
            hstate[w] = sce_read_hout(w);
        if (!sce_idle()) {
            sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
            return sce_fail();
        }
        for (unsigned w = 0; w < dwords; ++w)
            sce_write_u32(dst + 4u * w, hstate[w]);
        if (dtail) {
            uint32_t last = hstate[dwords];
            for (unsigned b = 0; b < dtail; ++b)
                dst[4u * dwords + b] = (uint8_t)(last >> (8u * b));
        }
        dst += chunk;
        drem -= chunk;
        if (drem > 0u) {
            if (!sce_pre_run()) {
                sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
                return 0;
            }
            for (unsigned w = 0; w < 50u; ++w)
                sce_write_msg(w, hstate[w]);
            if (!sce_trigger_and_wait()) {
                sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
                return 0;
            }
        }
    }
    if (!sce_leave_op()) {
        sce_zeroize_bytes(arena_ptr + dst_off, dst_len);
        return 0;
    }
    return 1;
}
