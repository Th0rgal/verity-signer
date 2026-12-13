#ifndef LEANKEY_BAO1X_SCE_H
#define LEANKEY_BAO1X_SCE_H

#include <stdint.h>

/* Public test data only. Single exclusive machine-mode owner, initialized BSS,
 * uncached device mappings and working MMIO required throughout. Return 1 on
 * success, 0 on failure. A hardware failure disables use until payload reset.
 * The caller owns the KAT and must stop on mismatch. */
int sce_init(void);
/* Exactly 200 writable bytes in ordinary RAM, little-endian Keccak lanes. */
int sce_permute(uint8_t *state);
/* Close the session. Overwrite MSG with zero and HOUT with f(0).
 * This is public scratch cleanup, not whole-engine zeroization. */
int sce_clear(void);

#endif
