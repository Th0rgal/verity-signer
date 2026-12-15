#include "sce_fast_internal.h"

int sce_fast_chain(uint32_t off, uint8_t *arena_ptr, uint32_t j, uint32_t stop)
{
    if (!arena_ptr || off < 400u || off > 65536u - 58u)
        return sce_fail();
    if (j >= stop)
        return sce_is_ready() ? 1 : sce_fail();
    if (!sce_enter_op())
        return 0;
    uint8_t *reg = arena_ptr + off;
    int retained = sce_is_retention_ok();
    uint32_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    for (uint32_t step = j; step < stop; ++step) {
        if (!sce_pre_run())
            return 0;
        if (step == j || !retained) {
            for (unsigned w = 0; w < 9u; ++w)
                sce_write_msg(w, sce_read_u32(reg + 4u * w));
            sce_write_msg(9u, __builtin_bswap32(step));
            if (step == j) {
                for (unsigned w = 10u; w < 14u; ++w)
                    sce_write_msg(w, sce_read_u32(reg + 4u * w));
                sce_write_msg(14u, (uint32_t)reg[56] | ((uint32_t)reg[57] << 8) | 0x00010000u);
            } else {
                sce_write_msg(10u, h0);
                sce_write_msg(11u, h1);
                sce_write_msg(12u, h2);
                sce_write_msg(13u, h3);
                sce_write_msg(14u, (h4 & 0xffffu) | 0x00010000u);
            }
            for (unsigned w = 15u; w < 33u; ++w)
                sce_write_msg(w, 0u);
            sce_write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                sce_write_msg(w, 0u);
        } else {
            sce_write_msg(9u, __builtin_bswap32(step));
            sce_write_msg(10u, h0);
            sce_write_msg(11u, h1);
            sce_write_msg(12u, h2);
            sce_write_msg(13u, h3);
            sce_write_msg(14u, (h4 & 0xffffu) | 0x00010000u);
        }
        if (!sce_trigger_and_wait())
            return 0;
        h0 = sce_read_hout(0u);
        h1 = sce_read_hout(1u);
        h2 = sce_read_hout(2u);
        h3 = sce_read_hout(3u);
        h4 = sce_read_hout(4u);
    }
    if (!sce_leave_op())
        return 0;
    sce_write_u32(reg + 36u, __builtin_bswap32(stop - 1u));
    sce_write_u32(reg + 40u, h0);
    sce_write_u32(reg + 44u, h1);
    sce_write_u32(reg + 48u, h2);
    sce_write_u32(reg + 52u, h3);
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
        return sce_fail();
    if (pos >= width)
        return sce_is_ready() ? 1 : sce_fail();
    if (!sce_enter_op()) {
        sce_zeroize_bytes(arena_ptr + 4096u, 18u * width);
        return 0;
    }
    int retained = sce_is_retention_ok();
    const uint8_t *pfx = arena_ptr + 700u;

    for (uint32_t p = pos; p < width; ++p) {
        const uint8_t *in = arena_ptr + 4096u + stride * p;
        uint8_t *out = arena_ptr + 4096u + 18u * p;
        if (p == width - 1u) {
            sce_write_u32(arena_ptr + 736u, __builtin_bswap32(base + p));
            for (unsigned i = 0; i < stride; ++i)
                arena_ptr[740u + i] = in[i];
        }
        if (!sce_pre_run()) {
            sce_zeroize_bytes(arena_ptr + 4096u, 18u * width);
            return 0;
        }
        if (p == pos || !retained) {
            for (unsigned w = 0; w < 9u; ++w)
                sce_write_msg(w, sce_read_u32(pfx + 4u * w));
            sce_write_msg(9u, __builtin_bswap32(base + p));
            if (stride == 18u) {
                for (unsigned w = 0; w < 4u; ++w)
                    sce_write_msg(10u + w, sce_read_u32(in + 4u * w));
                sce_write_msg(14u, (uint32_t)in[16] | ((uint32_t)in[17] << 8) | 0x00010000u);
                for (unsigned w = 15u; w < 33u; ++w)
                    sce_write_msg(w, 0u);
            } else {
                for (unsigned w = 0; w < 9u; ++w)
                    sce_write_msg(10u + w, sce_read_u32(in + 4u * w));
                sce_write_msg(19u, 0x00000001u);
                for (unsigned w = 20u; w < 33u; ++w)
                    sce_write_msg(w, 0u);
            }
            sce_write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                sce_write_msg(w, 0u);
        } else {
            sce_write_msg(9u, __builtin_bswap32(base + p));
            if (stride == 18u) {
                for (unsigned w = 0; w < 4u; ++w)
                    sce_write_msg(10u + w, sce_read_u32(in + 4u * w));
                sce_write_msg(14u, (uint32_t)in[16] | ((uint32_t)in[17] << 8) | 0x00010000u);
            } else {
                for (unsigned w = 0; w < 9u; ++w)
                    sce_write_msg(10u + w, sce_read_u32(in + 4u * w));
            }
        }
        if (!sce_trigger_and_wait()) {
            sce_zeroize_bytes(arena_ptr + 4096u, 18u * width);
            return 0;
        }
        uint32_t hbuf[5];
        for (unsigned w = 0; w < 5u; ++w)
            hbuf[w] = sce_read_hout(w);
        if (!sce_idle()) {
            sce_zeroize_bytes(arena_ptr + 4096u, 18u * width);
            return sce_fail();
        }
        sce_write_u32(out, hbuf[0]);
        sce_write_u32(out + 4u, hbuf[1]);
        sce_write_u32(out + 8u, hbuf[2]);
        sce_write_u32(out + 12u, hbuf[3]);
        out[16] = (uint8_t)hbuf[4];
        out[17] = (uint8_t)(hbuf[4] >> 8);
    }
    if (!sce_leave_op()) {
        sce_zeroize_bytes(arena_ptr + 4096u, 18u * width);
        return 0;
    }
    return 1;
}

static inline uint32_t nibble_sum4(uint32_t x)
{
    uint32_t s = (x & 0x0f0f0f0fu) + ((x >> 4) & 0x0f0f0f0fu);
    return (s * 0x01010101u) >> 24;
}

int sce_fast_try_counter(uint8_t *arena_ptr, uint32_t start_counter, uint32_t *out_counter)
{
    if (!arena_ptr || !out_counter) {
        (void)sce_fail();
        return -1;
    }
    if (!sce_enter_op()) {
        sce_zeroize_bytes(arena_ptr + 3100u, 32u);
        return -1;
    }
    int retained = sce_is_retention_ok();
    const uint8_t *pfx = arena_ptr + 700u;
    uint32_t w14_lo = (uint32_t)pfx[56] | ((uint32_t)pfx[57] << 8);

    for (uint32_t c = start_counter; ; ++c) {
        uint32_t be = __builtin_bswap32(c);
        uint32_t w14 = w14_lo | ((be & 0xffffu) << 16);
        uint32_t w15 = (be >> 16) | 0x00010000u;
        if (!sce_pre_run()) {
            sce_zeroize_bytes(arena_ptr + 3100u, 32u);
            return -1;
        }
        if (c == start_counter || !retained) {
            for (unsigned w = 0; w < 14u; ++w)
                sce_write_msg(w, sce_read_u32(pfx + 4u * w));
            sce_write_msg(14u, w14);
            sce_write_msg(15u, w15);
            for (unsigned w = 16u; w < 33u; ++w)
                sce_write_msg(w, 0u);
            sce_write_msg(33u, 0x80000000u);
            for (unsigned w = 34u; w < 50u; ++w)
                sce_write_msg(w, 0u);
        } else {
            sce_write_msg(14u, w14);
            sce_write_msg(15u, w15);
        }
        if (!sce_trigger_and_wait()) {
            sce_zeroize_bytes(arena_ptr + 3100u, 32u);
            return -1;
        }
        uint32_t hbuf[8];
        for (unsigned w = 0; w < 5u; ++w)
            hbuf[w] = sce_read_hout(w);
        uint32_t s4 = (hbuf[4] & 0x0f0fu) + ((hbuf[4] >> 4) & 0x0f0fu);
        uint32_t sum = nibble_sum4(hbuf[0]) + nibble_sum4(hbuf[1]) +
                       nibble_sum4(hbuf[2]) + nibble_sum4(hbuf[3]) +
                       (s4 & 0xffu) + (s4 >> 8);
        if (sum == 340u || c == 0xffffffffu) {
            hbuf[5] = sce_read_hout(5u);
            hbuf[6] = sce_read_hout(6u);
            hbuf[7] = sce_read_hout(7u);
            if (!sce_leave_op()) {
                sce_zeroize_bytes(arena_ptr + 3100u, 32u);
                return -1;
            }
            sce_write_u32(arena_ptr + 758u, be);
            for (unsigned w = 0; w < 8u; ++w)
                sce_write_u32(arena_ptr + 3100u + 4u * w, hbuf[w]);
            if (sum == 340u) {
                *out_counter = c;
                return 1;
            }
            return 0;
        }
    }
}
