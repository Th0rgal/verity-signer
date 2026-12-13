#include "persistence.h"

/* xous-core 19bdc467, utralib/src/generated/bao1x.rs: HW_RRC_BASE,
 * SFR_RRCCR (register 0). libs/bao1x-hal/src/rram.rs: SECURITY_MODE. */
#define RRCCR (*(volatile uint32_t *)0x40000000u)
#define SECURITY_MODE 0xfc00u

/* xous-core offsets/common.rs:8-13, signatures.rs:6. The signature
 * header starts at APP_BASE and the next partition begins at APP_END.
 * Local allocation, in 1 KiB hardware program pages (rram.md:19). */
#define APP_BASE 0x60060000u
#define APP_END (0x600a0000u - 768u)
#define JOURNAL_BASE 0x60095000u
#define RETAINED_BASE (JOURNAL_BASE + 2u * BAO1X_PAGE_BYTES)
#if JOURNAL_BASE % BAO1X_PAGE_BYTES || JOURNAL_BASE < APP_BASE + 768u || \
    RETAINED_BASE + BAO1X_RETAINED_PAGES * BAO1X_PAGE_BYTES > APP_END
#error Persistence pages exceed baremetal payload bounds
#endif

/* scripts/baosign_uf2.py build_sealed_fields: signed_len at offset 144
 * excludes the first 132 bytes. Leave room for the largest official
 * SignatureAppendixInFlash (3856 + 64 + 60 + 4 bytes) after signed code. */
static int image_fits(void) {
    uint32_t length = *(volatile const uint32_t *)(APP_BASE + 144u);
    return length >= 768u - 132u &&
           length <= JOURNAL_BASE - APP_BASE - 132u - 3984u;
}

/* libs/bao1x-hal/src/acram.rs:20-28 and
 * libs/bao1x-api/src/offsets/common.rs:117-119. */
#define COUNTER_BASE 0x603da000u
#define COUNTER_LIMIT 10000u

static void fence_io(void) {
    __asm__ volatile ("fence iorw, iorw" ::: "memory");
}

/* Bao1x HAL src/lib.rs:75-88, including the pipeline delay. */
static void flush_cache(void) {
    fence_io();
    __asm__ volatile ("fence.i\n.word 0x500f\nnop\nnop\nnop\nnop" ::: "memory");
}

static int sram_buffer(const void *buffer, uint32_t size) {
    uintptr_t address = (uintptr_t)buffer;
    /* plugin.json memoryMap.sram */
    return address >= 0x61000000u &&
           address <= 0x61200000u - size;
}

static int word_buffer(const uint32_t *words, uint32_t size) {
    return ((uintptr_t)words & 3u) == 0 && sram_buffer(words, size);
}

static void read_block(uintptr_t address, uint32_t words[8]) {
    volatile const uint32_t *block = (volatile const uint32_t *)address;
    flush_cache();
    for (unsigned i = 0; i < 8; ++i) words[i] = block[i];
}

static int blank_pages(uintptr_t start, uint32_t count) {
    if (!image_fits()) return 0;
    volatile const uint32_t *words = (volatile const uint32_t *)start;
    uint32_t combined = 0;
    flush_cache();
    for (unsigned index = 0; index < count * BAO1X_PAGE_BYTES / 4u; ++index)
        combined |= words[index];
    return combined == 0;
}

int charged_page_confirmed_blank(uint32_t slot) {
    return slot < 2 && blank_pages(JOURNAL_BASE + slot * BAO1X_PAGE_BYTES, 1);
}

int retained_pages_blank(void) {
    return blank_pages(RETAINED_BASE, BAO1X_RETAINED_PAGES);
}

static int commit_block(uintptr_t address, const uint32_t words[8]) {
    volatile uint32_t *block = (volatile uint32_t *)address;
    /* Preserve event enables and other unrelated fields, select normal
     * power and data mode. Sequence from rram.rs:193-229. */
    uint32_t normal = (RRCCR & ~3u) | SECURITY_MODE;
    RRCCR = normal;
    fence_io();
    for (unsigned i = 0; i < 8; ++i) block[i] = words[i];
    fence_io();
    RRCCR = normal | 2u;
    fence_io();
    block[0] = 0x5200u;
    fence_io();
    block[0] = 0x9528u;
    fence_io();
    RRCCR = normal;
    flush_cache();
    for (unsigned i = 0; i < 8; ++i)
        if (block[i] != words[i]) return 0;
    return 1;
}

int storage_read_block(uint32_t slot, uint32_t words[8]) {
    if (slot >= 2 || !word_buffer(words, 32) || !image_fits()) return 0;
    read_block(JOURNAL_BASE + slot * BAO1X_PAGE_BYTES, words);
    return 1;
}

int storage_commit_block(uint32_t slot, const uint32_t words[8]) {
    if (slot >= 2 || !word_buffer(words, 32) || !image_fits()) return 0;
    return commit_block(JOURNAL_BASE + slot * BAO1X_PAGE_BYTES, words);
}

static uintptr_t retained_address(uint32_t page, uint32_t block, uint32_t length) {
    if (page >= BAO1X_RETAINED_PAGES || block >= BAO1X_PAGE_BYTES / BAO1X_BLOCK_BYTES)
        return 0;
    uint32_t offset = page * BAO1X_PAGE_BYTES + block * BAO1X_BLOCK_BYTES;
    if (offset >= BAO1X_RETAINED_BYTES) return 0;
    uint32_t remaining = BAO1X_RETAINED_BYTES - offset;
    if (length != (remaining < BAO1X_BLOCK_BYTES ? remaining : BAO1X_BLOCK_BYTES))
        return 0;
    return RETAINED_BASE + offset;
}

int bao1x_retained_read_block(uint32_t page, uint32_t block, uint8_t *bytes, uint32_t length) {
    uintptr_t address = retained_address(page, block, length);
    if (!address || !sram_buffer(bytes, length) || !image_fits()) return 0;
    uint32_t words[8];
    read_block(address, words);
    const unsigned char *data = (const unsigned char *)words;
    for (unsigned i = 0; i < length; ++i) bytes[i] = data[i];
    return 1;
}

int bao1x_retained_commit_block(uint32_t page, uint32_t block, const uint8_t *bytes, uint32_t length) {
    uintptr_t address = retained_address(page, block, length);
    if (!address || !sram_buffer(bytes, length) || !image_fits()) return 0;
    uint32_t words[8];
    unsigned char *data = (unsigned char *)words;
    for (unsigned i = 0; i < length; ++i) data[i] = bytes[i];
    for (unsigned i = length; i < sizeof(words); ++i) data[i] = 0;
    return commit_block(address, words);
}

static volatile uint32_t *counter(uint32_t slot) {
    return (volatile uint32_t *)(uintptr_t)(COUNTER_BASE + slot * 32u);
}

int bao1x_counter_read(uint32_t slot, uint32_t *value) {
    if (slot < 128 || slot > 161 || !word_buffer(value, 4)) return 0;
    flush_cache();
    *value = *counter(slot);
    return 1;
}

int bao1x_counter_increment(uint32_t slot, uint32_t expected) {
    if (slot < 128 || slot > 161 || expected >= COUNTER_LIMIT) return 0;
    volatile uint32_t *word = counter(slot);
    flush_cache();
    if (*word != expected) return 0;
    fence_io();
    *word = 0; /* acram.rs:173-190: any single word write increments. */
    flush_cache();
    return *word == expected + 1u;
}
