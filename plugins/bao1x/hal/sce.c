#include "sce.h"

/* Xous 5397e1b488c081566cef2c0e597e05426f67c1c3:
 * boot0/src/platform/bao1x/bao1x.rs init_hash and SFR_HCLKGR;
 * boot1/src/secboot.rs:78-118 masks IRQs, seals keys and jumps;
 * utralib/src/generated/bao1x.rs supplies the physical map and CSR indices.
 * The signed jump does not grant an SCE lock or reset peripheral state.
 * Baochip 750f0e844bfd0a1bb238aa40c99ee1949e3f7ed5, crypto_top/rtl:
 * sce.sv (SUBCNT=5, clksub[1]), scedma_amba.sv (AHB transforms),
 * combohasha.sv (HF_SHA3 and HOUT2), hashcore.sv (64-bit packing). */
#define WORDS(addr) ((volatile uint32_t *)(uintptr_t)(addr))
#define HCLKGR (*WORDS(0x40040064u))
#define GLOBAL WORDS(0x40028000u)
#define HASH WORDS(0x4002b000u)
#define MSG WORDS(0x40020400u)
#define HOUT WORDS(0x40020600u)

enum { SUBEN = 1, BUS_OPTIONS = 2, BUSY = 4, ERRORS = 6, ACCESS_ERRORS = 24 };
enum { FUNC, START, FSM, FLAGS, COUNT, OPTIONS, SWAP, MSG_PTR = 12, HOUT2_PTR = 15 };
enum { MFSM_DONE = 1u, TRANSFER_FLAGS = 15u };
enum { CLOSED, READY, FAILED };
static unsigned session;

static void fence_io(void)
{
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
}

static int fail(void)
{
    session = FAILED;
    return 0;
}

static int idle(void)
{
    fence_io();
    if (!(HCLKGR & 2u))
        return 0;
    /* Five-bit [0:4] subenable vector: clksub[1] is CSR bit 3. */
    if (!(GLOBAL[SUBEN] & (1u << 3)) || GLOBAL[BUS_OPTIONS] != 0)
        return 0;
    return GLOBAL[BUSY] == 0 && HASH[FSM] == 0 &&
           GLOBAL[ERRORS] == 0 && GLOBAL[ACCESS_ERRORS] == 0;
}

int sce_init(void)
{
    if (session == FAILED || !idle())
        return fail();
    session = READY;
    return 1;
}

static uint32_t load_le(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 |
           (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

/* A null input here stages the public all-zero permutation for cleanup. */
static int run(const uint8_t *input)
{
    if (!idle())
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

    for (unsigned i = 0; i < 50; ++i)
        MSG[i] = input ? load_le(input + 4 * (i ^ 1u)) : 0;
    fence_io();
    HASH[START] = 0x5a;
    fence_io();
    /* Software iteration budget, not a clock calibration. */
    for (unsigned poll = 0; poll < 100000u; ++poll) {
        if ((HASH[FLAGS] & MFSM_DONE) && idle()) {
            HASH[FLAGS] = MFSM_DONE;
            fence_io();
            return 1;
        }
    }
    return fail();
}

int sce_permute(uint8_t *state)
{
    uint32_t result[50];
    if (!state || session != READY || !run(state))
        return 0;
    for (unsigned i = 0; i < 50; ++i)
        result[i ^ 1u] = HOUT[i];
    if (!idle())
        return fail();
    for (unsigned i = 0; i < 200; ++i)
        state[i] = (uint8_t)(result[i / 4] >> (8 * (i % 4)));
    return 1;
}

int sce_clear(void)
{
    if (session != READY || !run(0))
        return 0;
    session = CLOSED;
    return 1;
}
