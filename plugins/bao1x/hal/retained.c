#include "retained.h"
#include "device.h"
#include "charged.h"
#include "persistence.h"

extern uint8_t *l_LeanKey_Fast_provisionF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_provisionDigestF(uint8_t *);

static const uint8_t digest[32] = {
    0xea,0x72,0xcc,0xef,0xe6,0xc7,0xb8,0xdb,0x25,0x74,0x2f,0x77,0xef,0xf7,0xbc,0x1c,
    0x1e,0x3a,0x84,0xb6,0x57,0x7a,0x79,0xff,0xd5,0x8a,0x96,0xe5,0x5a,0x89,0x7a,0x9b
};

static unsigned position(unsigned index) {
    if (index < 100) return 400 + index;
    if (index < 244) return 3900 + index - 100;
    return 28648 + index - 244;
}

static int digest_matches(void) {
    unsigned difference = 0;
    for (unsigned index = 0; index < 32; ++index) difference |= arena[65494 + index] ^ digest[index];
    return difference == 0;
}

static int validate(void) {
    return l_LeanKey_Fast_provisionDigestF(arena) == arena && !arena[646] && digest_matches();
}

static int transfer(int write) {
    uint8_t bytes[BAO1X_BLOCK_BYTES];
    for (unsigned offset = 0; offset < BAO1X_RETAINED_BYTES; offset += BAO1X_BLOCK_BYTES) {
        unsigned page = offset / BAO1X_PAGE_BYTES;
        unsigned block = offset % BAO1X_PAGE_BYTES / BAO1X_BLOCK_BYTES;
        unsigned length = BAO1X_RETAINED_BYTES - offset;
        if (length > sizeof bytes) length = sizeof bytes;
        if (write) {
            for (unsigned index = 0; index < length; ++index) bytes[index] = arena[position(offset + index)];
            if (!bao1x_retained_commit_block(page, block, bytes, length)) return 0;
        } else {
            if (!bao1x_retained_read_block(page, block, bytes, length)) return 0;
            for (unsigned index = 0; index < length; ++index) arena[position(offset + index)] = bytes[index];
        }
    }
    return 1;
}

int restore_demo(void) {
    return transfer(0) && digest_matches() && validate();
}

int provision_demo(void) {
    if (!retained_pages_blank() || !charged_initialize()) return 0;
    for (unsigned index = 0; index < 32; ++index) arena[400 + index] = (uint8_t)(128 + index);
    if (l_LeanKey_Fast_provisionF(arena) != arena || arena[646] || !validate()) return 0;
    if (!retained_pages_blank() || !transfer(1)) return 0;
    volatile uint8_t *wipe = arena;
    for (unsigned index = 0; index < 65536; ++index) wipe[index] = 0;
    return restore_demo();
}
