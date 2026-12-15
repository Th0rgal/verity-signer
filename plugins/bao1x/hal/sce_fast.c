#include "sce_fast.h"

#define WORDS(addr) ((volatile uint32_t *)(uintptr_t)(addr))
#define HCLKGR (*WORDS(0x40040064u))
#define GLOBAL WORDS(0x40028000u)
#define HASH WORDS(0x4002b000u)
#define MSG WORDS(0x40020400u)
#define HOUT WORDS(0x40020600u)

enum { SUBEN = 1, BUS_OPTIONS = 2, BUSY = 4, ERRORS = 6, ACCESS_ERRORS = 24 };
enum { FUNC, START, FSM, FLAGS, COUNT, OPTIONS, SWAP, MSG_PTR = 12, HOUT2_PTR = 15 };
enum { MFSM_DONE = 1u, TRANSFER_FLAGS = 15u };
enum { SESSION_CLOSED, SESSION_READY, SESSION_BUSY, SESSION_FAILED };

static unsigned session;
static int retention_ok;

static inline void fence_io(void)
{
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
}

static inline uint32_t read_u32(const uint8_t *p)
{
    if (!((uintptr_t)p & 3u)) {
        uint32_t v;
        __builtin_memcpy(&v, __builtin_assume_aligned(p, 4), sizeof v);
        return v;
    }
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void write_u32(uint8_t *p, uint32_t v)
{
    if (!((uintptr_t)p & 3u)) {
        __builtin_memcpy(__builtin_assume_aligned(p, 4), &v, sizeof v);
        return;
    }
    p[0] = (uint8_t)v;
    p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16);
    p[3] = (uint8_t)(v >> 24);
}

static inline void write_msg(unsigned w, uint32_t v)
{
    MSG[w ^ 1u] = v;
}

static inline uint32_t read_hout(unsigned w)
{
    return HOUT[w ^ 1u];
}

static int idle(void)
{
    fence_io();
    if (!(HCLKGR & 2u))
        return 0;
    if (!(GLOBAL[SUBEN] & (1u << 3)) || GLOBAL[BUS_OPTIONS] != 0)
        return 0;
    return GLOBAL[BUSY] == 0 && HASH[FSM] == 0 &&
           GLOBAL[ERRORS] == 0 && GLOBAL[ACCESS_ERRORS] == 0;
}

static void zero_msg(void)
{
    for (unsigned i = 0; i < 50; ++i)
        MSG[i] = 0;
    fence_io();
}

static int fail(void)
{
    session = SESSION_FAILED;
    retention_ok = 0;
    zero_msg();
    return 0;
}

static int enter_op(void)
{
    if (session != SESSION_READY || !idle())
        return fail();
    session = SESSION_BUSY;
    return 1;
}

static int leave_op(void)
{
    if (session != SESSION_BUSY || !idle())
        return fail();
    session = SESSION_READY;
    return 1;
}

static int pre_run(void)
{
    if (session != SESSION_BUSY || !idle())
        return fail();
    if (HASH[FUNC] != 6u || (HASH[FLAGS] & MFSM_DONE))
        return fail();
    return 1;
}

static int trigger_and_wait(void)
{
    fence_io();
    HASH[START] = 0x5a;
    fence_io();
    for (unsigned poll = 0; poll < 100000u; ++poll) {
        if ((HASH[FLAGS] & MFSM_DONE) && idle()) {
            HASH[FLAGS] = MFSM_DONE;
            fence_io();
            return 1;
        }
    }
    return fail();
}

int sce_init(void)
{
    if (session != SESSION_CLOSED || !idle())
        return fail();
    HASH[FUNC] = 6;
    HASH[COUNT] = 0;
    HASH[OPTIONS] = 0;
    HASH[SWAP] = 0;
    HASH[MSG_PTR] = 0;
    HASH[HOUT2_PTR] = 0;
    HASH[FLAGS] = TRANSFER_FLAGS;
    fence_io();
    if (HASH[FUNC] != 6 || HASH[COUNT] || HASH[OPTIONS] || HASH[SWAP] ||
        HASH[MSG_PTR] || HASH[HOUT2_PTR] || (HASH[FLAGS] & MFSM_DONE))
        return fail();
    session = SESSION_READY;
    return 1;
}

int sce_fast_retained(void)
{
    return session == SESSION_READY && retention_ok == 1;
}

void sce_fast_set_retained(int retained)
{
    retention_ok = (session != SESSION_FAILED && retained) ? 1 : 0;
}

void sce_fast_poison(void)
{
    session = SESSION_FAILED;
    retention_ok = 0;
    zero_msg();
}

int sce_clear(void)
{
    if (!enter_op()) {
        zero_msg();
        return 0;
    }
    zero_msg();
    if (!pre_run() || !trigger_and_wait())
        return 0;
    zero_msg();
    session = SESSION_CLOSED;
    return 1;
}

int sce_fast_run_raw(const uint32_t *words50, unsigned lo, unsigned hi, uint32_t out5[5])
{
    if (!words50 || !out5 || lo > hi || hi > 50u || !enter_op() || !pre_run())
        return 0;
    for (unsigned w = lo; w < hi; ++w)
        write_msg(w, words50[w]);
    if (!trigger_and_wait())
        return 0;
    for (unsigned w = 0; w < 5u; ++w)
        out5[w] = read_hout(w);
    return leave_op();
}

int sce_permute(uint8_t *state)
{
    uint32_t result[50];
    if (!state || !enter_op() || !pre_run())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        write_msg(w, read_u32(state + 4u * w));
    if (!trigger_and_wait())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        result[w] = read_hout(w);
    if (!leave_op())
        return 0;
    for (unsigned w = 0; w < 50u; ++w)
        write_u32(state + 4u * w, result[w]);
    return 1;
}

int sce_fast_sponge(uint8_t dom, uint32_t src_off, uint32_t src_len,
                    uint32_t dst_off, uint32_t dst_len, uint8_t *arena_ptr)
{
    if (!arena_ptr ||
        src_off < 400u || src_off > 65536u || src_len > 65536u - src_off ||
        dst_off < 400u || dst_off > 65536u || dst_len > 65536u - dst_off ||
        !enter_op())
        return 0;
    const uint8_t *src = arena_ptr + src_off;
    uint32_t rem = src_len;
    unsigned first_block = 1u;

    while (rem >= 136u) {
        if (!pre_run())
            return 0;
        if (first_block) {
            for (unsigned w = 0; w < 34u; ++w)
                write_msg(w, read_u32(src + 4u * w));
            for (unsigned w = 34u; w < 50u; ++w)
                write_msg(w, 0u);
        } else {
            for (unsigned w = 0; w < 34u; ++w)
                write_msg(w, read_hout(w) ^ read_u32(src + 4u * w));
            for (unsigned w = 34u; w < 50u; ++w)
                write_msg(w, read_hout(w));
        }
        if (!trigger_and_wait())
            return 0;
        src += 136u;
        rem -= 136u;
        first_block = 0u;
    }

    if (!pre_run())
        return 0;
    unsigned full_words = rem >> 2;
    for (unsigned w = 0; w < full_words; ++w) {
        uint32_t word = read_u32(src + 4u * w);
        write_msg(w, first_block ? word : (read_hout(w) ^ word));
    }
    uint32_t tail = 0u;
    unsigned left = rem & 3u;
    for (unsigned b = 0; b < left; ++b)
        tail |= (uint32_t)src[4u * full_words + b] << (8u * b);
    tail ^= (uint32_t)dom << (8u * left);
    if (full_words == 33u)
        tail ^= 0x80000000u;
    write_msg(full_words, first_block ? tail : (read_hout(full_words) ^ tail));
    for (unsigned w = full_words + 1u; w < 33u; ++w)
        write_msg(w, first_block ? 0u : read_hout(w));
    if (full_words < 33u)
        write_msg(33u, first_block ? 0x80000000u : (read_hout(33u) ^ 0x80000000u));
    for (unsigned w = 34u; w < 50u; ++w)
        write_msg(w, first_block ? 0u : read_hout(w));
    if (!trigger_and_wait())
        return 0;

    uint8_t *dst = arena_ptr + dst_off;
    uint32_t drem = dst_len;
    while (drem > 0u) {
        uint32_t chunk = drem < 136u ? drem : 136u;
        uint32_t dwords = chunk >> 2;
        for (unsigned w = 0; w < dwords; ++w)
            write_u32(dst + 4u * w, read_hout(w));
        unsigned dtail = chunk & 3u;
        if (dtail) {
            uint32_t last = read_hout(dwords);
            for (unsigned b = 0; b < dtail; ++b)
                dst[4u * dwords + b] = (uint8_t)(last >> (8u * b));
        }
        dst += chunk;
        drem -= chunk;
        if (drem > 0u) {
            if (!pre_run())
                return 0;
            for (unsigned w = 0; w < 50u; ++w)
                write_msg(w, read_hout(w));
            if (!trigger_and_wait())
                return 0;
        }
    }
    return leave_op();
}

int sce_fast_chain(uint32_t off, uint8_t *arena_ptr, uint32_t j, uint32_t stop)
{
    if (!arena_ptr || off < 400u || off > 65536u - 58u)
        return fail();
    if (j >= stop)
        return session == SESSION_READY ? 1 : fail();
    if (!enter_op())
        return 0;
    uint8_t *reg = arena_ptr + off;
    int retained = retention_ok;
    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    for (uint32_t step = j; step < stop; ++step) {
        if (!pre_run())
            return 0;
        if (step == j || !retained) {
            for (unsigned w = 0; w < 9u; ++w)
                write_msg(w, read_u32(reg + 4u * w));
            write_msg(9u, __builtin_bswap32(step));
            if (step == j) {
                for (unsigned w = 10u; w < 14u; ++w)
                    write_msg(w, read_u32(reg + 4u * w));
                write_msg(14u, (uint32_t)reg[56] | ((uint32_t)reg[57] << 8) | 0x00010000u);
            } else {
                write_msg(10u, h0);
                write_msg(11u, h1);
                write_msg(12u, h2);
                write_msg(13u, h3);
                write_msg(14u, (h4 & 0xffffu) | 0x00010000u);
            }
            for (unsigned w = 15u; w < 33u; ++w)
                write_msg(w, 0u);
            write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                write_msg(w, 0u);
        } else {
            write_msg(9u, __builtin_bswap32(step));
            write_msg(10u, h0);
            write_msg(11u, h1);
            write_msg(12u, h2);
            write_msg(13u, h3);
            write_msg(14u, (h4 & 0xffffu) | 0x00010000u);
        }
        if (!trigger_and_wait())
            return 0;
        h0 = read_hout(0u);
        h1 = read_hout(1u);
        h2 = read_hout(2u);
        h3 = read_hout(3u);
        h4 = read_hout(4u);
    }
    if (!leave_op())
        return 0;
    write_u32(reg + 36u, __builtin_bswap32(stop - 1u));
    write_u32(reg + 40u, h0);
    write_u32(reg + 44u, h1);
    write_u32(reg + 48u, h2);
    write_u32(reg + 52u, h3);
    reg[56] = (uint8_t)h4;
    reg[57] = (uint8_t)(h4 >> 8);
    return 1;
}

int sce_fast_fors_level(uint8_t *arena_ptr, uint32_t base, uint32_t width,
                        uint32_t stride, uint32_t pos)
{
    if (!arena_ptr || (stride != 18u && stride != 36u) ||
        (uint64_t)width * stride > 65536u - 4096u ||
        (uint64_t)width * 18u > 65536u - 4096u)
        return fail();
    if (pos >= width)
        return session == SESSION_READY ? 1 : fail();
    if (!enter_op())
        return 0;
    int retained = retention_ok;
    const uint8_t *pfx = arena_ptr + 700u;

    for (uint32_t p = pos; p < width; ++p) {
        const uint8_t *in = arena_ptr + 4096u + stride * p;
        uint8_t *out = arena_ptr + 4096u + 18u * p;
        if (p == width - 1u) {
            write_u32(arena_ptr + 736u, __builtin_bswap32(base + p));
            for (unsigned i = 0; i < stride; ++i)
                arena_ptr[740u + i] = in[i];
        }
        if (!pre_run())
            return 0;
        if (p == pos || !retained) {
            for (unsigned w = 0; w < 9u; ++w)
                write_msg(w, read_u32(pfx + 4u * w));
            write_msg(9u, __builtin_bswap32(base + p));
            if (stride == 18u) {
                for (unsigned w = 0; w < 4u; ++w)
                    write_msg(10u + w, read_u32(in + 4u * w));
                write_msg(14u, (uint32_t)in[16] | ((uint32_t)in[17] << 8) | 0x00010000u);
                for (unsigned w = 15u; w < 33u; ++w)
                    write_msg(w, 0u);
            } else {
                for (unsigned w = 0; w < 9u; ++w)
                    write_msg(10u + w, read_u32(in + 4u * w));
                write_msg(19u, 0x00000001u);
                for (unsigned w = 20u; w < 33u; ++w)
                    write_msg(w, 0u);
            }
            write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                write_msg(w, 0u);
        } else {
            write_msg(9u, __builtin_bswap32(base + p));
            if (stride == 18u) {
                for (unsigned w = 0; w < 4u; ++w)
                    write_msg(10u + w, read_u32(in + 4u * w));
                write_msg(14u, (uint32_t)in[16] | ((uint32_t)in[17] << 8) | 0x00010000u);
            } else {
                for (unsigned w = 0; w < 9u; ++w)
                    write_msg(10u + w, read_u32(in + 4u * w));
            }
        }
        if (!trigger_and_wait())
            return 0;
        uint32_t h0 = read_hout(0u);
        uint32_t h1 = read_hout(1u);
        uint32_t h2 = read_hout(2u);
        uint32_t h3 = read_hout(3u);
        uint32_t h4 = read_hout(4u);
        write_u32(out, h0);
        write_u32(out + 4u, h1);
        write_u32(out + 8u, h2);
        write_u32(out + 12u, h3);
        out[16] = (uint8_t)h4;
        out[17] = (uint8_t)(h4 >> 8);
    }
    return leave_op();
}

static inline uint32_t nibble_sum4(uint32_t x)
{
    uint32_t s = (x & 0x0f0f0f0fu) + ((x >> 4) & 0x0f0f0f0fu);
    return (s * 0x01010101u) >> 24;
}

int sce_fast_try_counter(uint8_t *arena_ptr, uint32_t start_counter, uint32_t *out_counter)
{
    if (!arena_ptr || !out_counter || !enter_op())
        return -1;
    int retained = retention_ok;
    const uint8_t *pfx = arena_ptr + 700u;
    uint32_t w14_lo = (uint32_t)pfx[56] | ((uint32_t)pfx[57] << 8);

    for (uint32_t c = start_counter; ; ++c) {
        uint32_t be = __builtin_bswap32(c);
        uint32_t w14 = w14_lo | ((be & 0xffffu) << 16);
        uint32_t w15 = (be >> 16) | 0x00010000u;
        if (!pre_run())
            return -1;
        if (c == start_counter || !retained) {
            for (unsigned w = 0; w < 14u; ++w)
                write_msg(w, read_u32(pfx + 4u * w));
            write_msg(14u, w14);
            write_msg(15u, w15);
            for (unsigned w = 16u; w < 33u; ++w)
                write_msg(w, 0u);
            write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                write_msg(w, 0u);
        } else {
            write_msg(14u, w14);
            write_msg(15u, w15);
        }
        if (!trigger_and_wait())
            return -1;
        uint32_t h0 = read_hout(0u);
        uint32_t h1 = read_hout(1u);
        uint32_t h2 = read_hout(2u);
        uint32_t h3 = read_hout(3u);
        uint32_t h4 = read_hout(4u);
        uint32_t s4 = (h4 & 0x0f0fu) + ((h4 >> 4) & 0x0f0fu);
        uint32_t sum = nibble_sum4(h0) + nibble_sum4(h1) + nibble_sum4(h2) + nibble_sum4(h3) +
                       (s4 & 0xffu) + (s4 >> 8);
        if (sum == 340u || c == 0xffffffffu) {
            write_u32(arena_ptr + 758u, be);
            write_u32(arena_ptr + 3100u, h0);
            write_u32(arena_ptr + 3104u, h1);
            write_u32(arena_ptr + 3108u, h2);
            write_u32(arena_ptr + 3112u, h3);
            write_u32(arena_ptr + 3116u, h4);
            write_u32(arena_ptr + 3120u, read_hout(5u));
            write_u32(arena_ptr + 3124u, read_hout(6u));
            write_u32(arena_ptr + 3128u, read_hout(7u));
            if (!leave_op())
                return -1;
            if (sum == 340u) {
                *out_counter = c;
                return 1;
            }
            return 0;
        }
    }
}
