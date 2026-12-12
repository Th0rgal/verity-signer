#include "device.h"
#include "usb_cdc.h"

uint8_t arena[65536];

extern uint32_t l_LeanKey_Fast_prepareDemo(uint8_t *, uint32_t, uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_Journal_target(uint32_t, uint32_t);
extern uint8_t *l_LeanKey_Fast_completeDemo(uint8_t *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_replySize(uint8_t *);

static int unchanged(void) {
    usb_cdc_poll();
    return usb_cdc_is_configured() && usb_cdc_getc() < 0;
}

static int confirm(void) {
    unsigned stable = 0;
    int released = 0;
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        if (!unchanged()) return 0;
        if (dabao_button_pressed() != released) {
            stable = 0;
        } else if (++stable == 1024u) {
            if (released) return 1;
            released = 1;
            stable = 0;
        }
    }
    return 0;
}

static void request(void) {
    uint32_t length = 0;
    uint32_t before[2], after[2];
    for (uint32_t polls = 0; polls < 100000000u && length < 36u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) return;
        int byte = usb_cdc_getc();
        if (byte >= 0) arena[500 + length++] = (uint8_t)byte;
    }
    if (length != 36u) return;
    uint32_t pressed = (uint32_t)confirm();
    if (!pressed || !journal_read(before)) return;
    uint32_t ticket = l_LeanKey_Fast_prepareDemo(arena, length, pressed, before[0], before[1]);
    if (!ticket || !unchanged()) return;
    uint32_t slot = l_LeanKey_Fast_Journal_target(before[0], before[1]);
    if (slot > 1 || !journal_commit(slot, ticket) || !journal_read(after) || !unchanged()) return;
    for (uint32_t index = 0; index < 32; ++index) arena[400 + index] = (uint8_t)(128 + index);
    if (l_LeanKey_Fast_completeDemo(arena, length, pressed, before[0], before[1], after[0], after[1]) != arena)
        return;
    if (l_LeanKey_Fast_replySize(arena) == 5646u && unchanged())
        (void)usb_cdc_write(arena + 23000, 5646);
}

void leankey_hw_entry(void) {
    usb_cdc_init();
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (usb_cdc_is_configured()) {
            request();
            break;
        }
    }
    volatile uint8_t *wipe = arena;
    for (uint32_t index = 0; index < sizeof arena; ++index) wipe[index] = 0;
    for (uint32_t polls = 0; polls < 100000000u && usb_cdc_is_configured(); ++polls)
        usb_cdc_poll();
}
