#ifndef LEANKEY_BAO1X_PERSISTENCE_H
#define LEANKEY_BAO1X_PERSISTENCE_H

#include <stdint.h>

/* Bare-metal single-owner API. Serialize all RRC access, including interrupt
 * handlers. Supply live SRAM buffers (word-aligned for word APIs) of the indicated size.
 * Return 1 on success, 0 on invalid input or failed verification. After a
 * failed mutation, read the slot before deciding whether to retry. */

/* Logical journal blocks 0 and 1 occupy the first blocks of separate 1 KiB ReRAM pages. */
int storage_read_block(uint32_t slot, uint32_t words[8]);
int storage_commit_block(uint32_t slot, const uint32_t words[8]);
int charged_page_confirmed_blank(uint32_t slot);
int retained_pages_blank(void);

/* Serialized layout: key bytes followed immediately by the caller's digest.
 * Address by 1 KiB page and 32-byte block within that page. Transfer exactly
 * 32 bytes except for the final block, which transfers only its 2 live bytes.
 * Digest construction, validation and multi-block publication are caller-owned. */
#define BAO1X_RETAINED_KEY_BYTES 37090u
#define BAO1X_RETAINED_DIGEST_BYTES 32u
#define BAO1X_RETAINED_BYTES (BAO1X_RETAINED_KEY_BYTES + BAO1X_RETAINED_DIGEST_BYTES)
#define BAO1X_PAGE_BYTES 1024u
#define BAO1X_BLOCK_BYTES 32u
#define BAO1X_RETAINED_PAGES ((BAO1X_RETAINED_BYTES + BAO1X_PAGE_BYTES - 1u) / BAO1X_PAGE_BYTES)

int bao1x_retained_read_block(uint32_t page, uint32_t block, uint8_t *bytes, uint32_t length);
int bao1x_retained_commit_block(uint32_t page, uint32_t block, const uint8_t *bytes, uint32_t length);

/* Physical application counter indices 128..161. Increment only when the
 * observed value equals expected. Each invocation issues at most one write. */
int bao1x_counter_read(uint32_t slot, uint32_t *value);
int bao1x_counter_increment(uint32_t slot, uint32_t expected);

#endif
