#ifndef LEANKEY_BAO1X_SCE_FAST_INTERNAL_H
#define LEANKEY_BAO1X_SCE_FAST_INTERNAL_H

#include "sce_fast.h"
#include <stddef.h>

#define SCE_WORDS(addr) ((volatile uint32_t *)(uintptr_t)(addr))
#define SCE_HCLKGR (*SCE_WORDS(0x40040064u))
#define SCE_GLOBAL SCE_WORDS(0x40028000u)
#define SCE_HASH SCE_WORDS(0x4002b000u)
#define SCE_MSG SCE_WORDS(0x40020400u)
#define SCE_HOUT SCE_WORDS(0x40020600u)

enum { SCE_SUBEN = 1, SCE_BUS_OPTIONS = 2, SCE_BUSY = 4, SCE_ERRORS = 6, SCE_ACCESS_ERRORS = 24 };
enum { SCE_FUNC, SCE_START, SCE_FSM, SCE_FLAGS, SCE_COUNT, SCE_OPTIONS, SCE_SWAP,
       SCE_MSG_PTR = 12, SCE_HOUT2_PTR = 15 };
enum { SCE_MFSM_DONE = 1u, SCE_TRANSFER_FLAGS = 15u };
enum { SCE_SESSION_CLOSED, SCE_SESSION_READY, SCE_SESSION_BUSY, SCE_SESSION_FAILED };

static inline void sce_fence_io(void)
{
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
}

static inline uint32_t sce_read_u32(const uint8_t *p)
{
    if (!((uintptr_t)p & 3u)) {
        uint32_t v;
        __builtin_memcpy(&v, __builtin_assume_aligned(p, 4), sizeof v);
        return v;
    }
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static inline void sce_write_u32(uint8_t *p, uint32_t v)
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

static inline void sce_write_msg(unsigned w, uint32_t v)
{
    SCE_MSG[w ^ 1u] = v;
}

static inline uint32_t sce_read_hout(unsigned w)
{
    return SCE_HOUT[w ^ 1u];
}

static inline void sce_zeroize_bytes(uint8_t *p, uint32_t n)
{
    volatile uint8_t *vp = p;
    for (uint32_t i = 0; i < n; ++i)
        vp[i] = 0u;
}

int sce_idle(void);
int sce_fail(void);
int sce_enter_op(void);
int sce_leave_op(void);
int sce_pre_run(void);
int sce_trigger_and_wait(void);
int sce_is_ready(void);
int sce_is_retention_ok(void);

#endif
