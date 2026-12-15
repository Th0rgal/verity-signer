#ifndef LEANKEY_BAO1X_SCE_FAST_H
#define LEANKEY_BAO1X_SCE_FAST_H

#include <stdint.h>

/* Freestanding RV32IMAC fast-SCE driver for Baochip-1x combohasha.
 * Requires single exclusive machine-mode owner, initialized BSS, uncached MMIO.
 * Zero heap, fail-closed on any CSR/idle/error/retention fault. */
int sce_init(void);
int sce_permute(uint8_t *state);
int sce_clear(void);

int sce_fast_retained(void);
void sce_fast_set_retained(int retained);
void sce_fast_poison(void);

/* Boot retention test helper: runs full 50-word stage, then partial word patch [lo, hi),
 * reading HOUT[0..4] (20 bytes). Returns 1 on hardware success, 0 on failure. */
int sce_fast_run_raw(const uint32_t *words50, unsigned lo, unsigned hi, uint32_t out5[5]);

int sce_fast_sponge(uint8_t dom, uint32_t src_off, uint32_t src_len,
                    uint32_t dst_off, uint32_t dst_len, uint8_t *arena_ptr);
int sce_fast_chain(uint32_t off, uint8_t *arena_ptr, uint32_t j, uint32_t stop);
int sce_fast_fors_level(uint8_t *arena_ptr, uint32_t base, uint32_t width,
                        uint32_t stride, uint32_t pos);
/* Returns 1 if counter found (*out_counter set), 0 if exhausted, -1 on HW error. */
int sce_fast_try_counter(uint8_t *arena_ptr, uint32_t start_counter, uint32_t *out_counter);

#endif
