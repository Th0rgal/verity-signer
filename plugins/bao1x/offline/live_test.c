#include "../hal/charged.h"
#include "../hal/device.h"
#include "../hal/persistence.h"
#include "../hal/sce.h"
#include "../hal/usb_cdc.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum scenario { OK, WRONG, CANCEL, HELD, BOUNCE, CUT, LOST, BAD_TREE, BAD_KAT, BAD_CLEAR };
static enum scenario trial;
static uint8_t retained[BAO1X_RETAINED_BYTES], signature[5646];
static uint32_t records[2][8], counter;
static unsigned phase, position, staged, isolated, replies, samples, cleaned;
extern uint32_t l_LeanKey_Fast_Journal_demoWord(uint32_t, uint32_t, uint32_t);

int retained_pages_blank(void) { return 0; }
int bao1x_retained_commit_block(uint32_t page, uint32_t block, const uint8_t *data, uint32_t length) {
    (void)page; (void)block; (void)data; (void)length;
    abort();
}
int bao1x_retained_read_block(uint32_t page, uint32_t block, uint8_t *data, uint32_t length) {
    size_t offset = page * BAO1X_PAGE_BYTES + block * BAO1X_BLOCK_BYTES;
    assert(offset + length <= sizeof retained);
    memcpy(data, retained + offset, length);
    if (trial == BAD_TREE && offset == 1024) data[0] ^= 1;
    return 1;
}
int charged_page_confirmed_blank(uint32_t slot) { return slot < 2 && !records[slot][0]; }
int storage_read_block(uint32_t slot, uint32_t words[8]) {
    assert(slot < 2);
    memcpy(words, records[slot], sizeof records[slot]);
    return 1;
}
int storage_commit_block(uint32_t slot, const uint32_t words[8]) {
    assert(slot < 2 && words[6] == counter);
    if (trial == CUT) return 0;
    memcpy(records[slot], words, sizeof records[slot]);
    return 1;
}
int bao1x_counter_read(uint32_t slot, uint32_t *value) {
    assert(slot >= 128 && slot <= 161);
    uint32_t start = (slot - 128) * 10000;
    *value = counter <= start ? 0 : counter - start > 10000 ? 10000 : counter - start;
    return 1;
}
int bao1x_counter_increment(uint32_t slot, uint32_t expected) {
    assert(counter < 340000 && slot == 128 + counter / 10000 && expected == counter % 10000);
    assert(isolated && phase == 1);
    ++counter;
    return 1;
}
int sce_check(void) { return trial != BAD_KAT; }
int sce_init(void) { return 1; }
int sce_clear(void) { cleaned = 1; return trial != BAD_CLEAR; }
void usb_cdc_init(void) {
    assert(!phase || (phase == 1 && isolated && cleaned));
    ++phase;
    position = 0;
}
void usb_cdc_poll(void) {}
int usb_cdc_is_configured(void) { return 1; }
int usb_cdc_getc(void) {
    if (phase == 2) {
        if (!position++) return trial == LOST ? 'X' : 'G';
        return replies ? 'X' : -1;
    }
    if (!position++) return 'D';
    if (position <= 37) return trial == WRONG ? 0 : (int)(158 + position);
    return staged && trial == CANCEL ? 'X' : -1;
}
int dabao_button_pressed(void) {
    if (!staged) return trial == HELD;
    return ++samples > 2 && !(trial == BOUNCE && samples == 20);
}
void dabao_hold_disconnect(void) {
    assert(staged && samples >= 65538 && !isolated);
    isolated = 1;
}
int usb_cdc_write(const uint8_t *data, size_t length) {
    if (phase == 1) {
        assert(!staged && length == 1 && *data == 'Y');
        staged = 1;
    } else {
        assert(trial == OK && !replies && length == sizeof signature);
        assert(!memcmp(data, signature, length));
        for (size_t index = 0; index < sizeof arena; ++index)
            if (index < 23000 || index >= 28646) assert(!arena[index]);
        ++replies;
    }
    return 1;
}
static void run(enum scenario mode, unsigned ack, unsigned total, unsigned sent) {
    trial = mode;
    phase = staged = isolated = replies = samples = cleaned = 0;
    memset(arena, 0, sizeof arena);
    leankey_hw_entry();
    assert(staged == ack && counter == total && replies == sent);
}
static void seed_odd_ticket(uint32_t ticket) {
    assert(ticket % 2 == 1 && ticket < 340000);
    counter = ticket;
    for (unsigned slot = 0; slot < 2; ++slot)
        for (unsigned index = 0; index < 8; ++index)
            records[slot][index] = l_LeanKey_Fast_Journal_demoWord(slot, ticket - slot, index);
}

int main(void) {
    assert(fread(retained, 1, sizeof retained, stdin) == sizeof retained);
    assert(fread(signature, 1, sizeof signature, stdin) == sizeof signature && getchar() == EOF);
    assert(charged_initialize());
    run(WRONG, 0, 0, 0);
    run(BAD_TREE, 0, 0, 0);
    run(BAD_KAT, 0, 0, 0);
    run(HELD, 0, 0, 0);
    run(CANCEL, 1, 0, 0);
    run(BOUNCE, 1, 0, 0);
    run(OK, 1, 1, 1);
    run(LOST, 1, 2, 0);
    run(BAD_CLEAR, 1, 3, 0);
    run(OK, 1, 4, 1);
    run(CUT, 1, 5, 0);
    run(OK, 0, 5, 0);
    assert(!charged_initialize());
    seed_odd_ticket(9999);
    run(OK, 1, 10000, 1);
    run(OK, 1, 10001, 1);
    seed_odd_ticket(339999);
    run(OK, 1, 340000, 1);
    run(OK, 1, 340000, 0);
    puts("PASS live entry: five exact signatures, interruption lockout, slot rollover, final ticket and exhaustion");
}
