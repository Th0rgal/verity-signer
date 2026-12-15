#include "sce_fast.h"
#include "device.h"

extern uint8_t *l_LeanKey_Fast_permute(uint8_t *);

static uint32_t pack_le(const uint8_t *p)
{
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static int check_retention_range(uint8_t salt, unsigned lo, unsigned hi)
{
    static uint32_t base[50];
    static uint32_t patched[50];
    uint32_t out_partial[5];
    uint32_t out_full[5];

    for (unsigned i = 0; i < 50u; ++i) {
        uint8_t b0 = (uint8_t)(salt + 4u * i + 1u);
        uint8_t b1 = (uint8_t)(salt + 4u * i + 2u);
        uint8_t b2 = (uint8_t)(salt + 4u * i + 3u);
        uint8_t b3 = (uint8_t)(salt + 4u * i + 4u);
        base[i] = (uint32_t)b0 | ((uint32_t)b1 << 8) | ((uint32_t)b2 << 16) | ((uint32_t)b3 << 24);
        if (i >= lo && i < hi) {
            uint8_t p0 = (uint8_t)(4u * i + 97u);
            uint8_t p1 = (uint8_t)(4u * i + 98u);
            uint8_t p2 = (uint8_t)(4u * i + 99u);
            uint8_t p3 = (uint8_t)(4u * i + 100u);
            patched[i] = (uint32_t)p0 | ((uint32_t)p1 << 8) | ((uint32_t)p2 << 16) | ((uint32_t)p3 << 24);
        } else {
            patched[i] = base[i];
        }
    }

    if (!sce_fast_run_raw(base, 0u, 50u, out_full))
        return 0;
    if (!sce_fast_run_raw(patched, lo, hi, out_partial))
        return 0;
    if (!sce_fast_run_raw(patched, 0u, 50u, out_full))
        return 0;

    uint32_t diff = 0u;
    for (unsigned w = 0; w < 5u; ++w)
        diff |= out_partial[w] ^ out_full[w];
    return diff == 0u;
}

int sce_check(void)
{
    static uint8_t hardware[200] __attribute__((aligned(8)));
    if (!sce_init())
        return 0;
    unsigned difference = 0u;
    for (unsigned test = 0; test < 3u; ++test) {
        for (unsigned index = 0; index < 200u; ++index) {
            uint8_t byte = test == 0u ? 0u : test == 1u ? (uint8_t)index : (uint8_t)(index * 197u + 31u);
            hardware[index] = byte;
            arena[index] = byte;
        }
        if (l_LeanKey_Fast_permute(arena) != arena || !sce_permute(hardware)) {
            difference = 1u;
            break;
        }
        for (unsigned index = 0; index < 200u; ++index)
            difference |= hardware[index] ^ arena[index];
    }

    /* Hardware MSG-retention boot KAT: check 6-word (9..14) and 2-word (14..15) ranges
     * with two distinct non-zero canary patterns so zero/reset clobbers cannot mask faults. */
    int retained = (difference == 0u) &&
                   check_retention_range(0x00u, 9u, 15u) &&
                   check_retention_range(0x80u, 9u, 15u) &&
                   check_retention_range(0x00u, 14u, 16u) &&
                   check_retention_range(0x80u, 14u, 16u);
    if (retained) {
        /* Also cross-check software l_LeanKey_Fast_permute against one patched run. */
        uint32_t out_sw[5];
        uint32_t out_hw[5];
        static uint32_t ref[50];
        for (unsigned i = 0; i < 50u; ++i) {
            uint32_t w = (i >= 9u && i < 15u) ? (4u * i + 97u) : (4u * i + 1u);
            uint32_t val = (w & 0xffu) | (((w + 1u) & 0xffu) << 8) |
                           (((w + 2u) & 0xffu) << 16) | (((w + 3u) & 0xffu) << 24);
            ref[i] = val;
            arena[4u * i] = (uint8_t)val;
            arena[4u * i + 1u] = (uint8_t)(val >> 8);
            arena[4u * i + 2u] = (uint8_t)(val >> 16);
            arena[4u * i + 3u] = (uint8_t)(val >> 24);
        }
        if (l_LeanKey_Fast_permute(arena) != arena || !sce_fast_run_raw(ref, 0u, 50u, out_hw)) {
            retained = 0;
        } else {
            for (unsigned w = 0; w < 5u; ++w) {
                out_sw[w] = pack_le(arena + 4u * w);
                difference |= out_sw[w] ^ out_hw[w];
            }
        }
    }

    volatile uint8_t *wipe = arena;
    for (unsigned index = 0; index < 400u; ++index)
        wipe[index] = 0;

    if (!retained || difference != 0u) {
        sce_fast_set_retained(0);
        (void)sce_clear();
        sce_fast_poison();
        return 0;
    }
    sce_fast_set_retained(1);
    return sce_clear();
}
