#ifndef LEANKEY_BAO1X_CHARGED_H
#define LEANKEY_BAO1X_CHARGED_H

#include <stdint.h>

/* Serialize each complete call with all journal and user-counter access.
 * Return 1 on success. A failed commit may already have consumed its charge.
 * Read publishes both tickets only on success. */
int charged_read(uint32_t pair[2]);
int charged_commit(uint32_t slot, uint32_t ticket);
int charged_initialize(void);

/* Optional provisioning hook. Return 1 only with independent evidence that
 * this specific dedicated journal page is currently blank. A failed decode
 * or a uniform record read is insufficient. Without this hook initialization
 * accepts only an existing pair of valid zero records. */
int charged_page_confirmed_blank(uint32_t slot);

#endif
