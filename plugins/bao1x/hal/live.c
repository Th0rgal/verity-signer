#include "charged.h"
#include "device.h"
#include "retained.h"
#include "sce.h"
#include "usb_cdc.h"

uint8_t arena[65536];
extern int sce_check(void);
extern uint8_t l_LeanKey_Fast_matchesDemo(uint8_t *, uint32_t);
extern uint32_t l_LeanKey_Fast_prepareDemo(uint8_t *, uint32_t, uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_Journal_target(uint32_t, uint32_t);
extern uint8_t *l_LeanKey_Fast_completeProvisionedDemo(uint8_t *, uint32_t, uint32_t, uint32_t,
                                                      uint32_t, uint32_t, uint32_t);
extern uint32_t l_LeanKey_Fast_replySize(uint8_t *);

static int next_byte(void) {
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) continue;
        int byte = usb_cdc_getc();
        if (byte >= 0) return byte;
    }
    return -1;
}

static int confirmed(void) {
    for (unsigned sample = 0; sample < 4096; ++sample) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured() || usb_cdc_getc() >= 0 || dabao_button_pressed()) return 0;
    }
    if (!usb_cdc_write((const uint8_t *)"Y", 1)) return 0;
    for (uint32_t polls = 0; polls < 1000000000u; ++polls) {
        if (dabao_button_pressed()) {
            for (unsigned sample = 0; sample < 65536; ++sample)
                if (!dabao_button_pressed()) return 0;
            dabao_hold_disconnect();
            return 1;
        }
        usb_cdc_poll();
        if (usb_cdc_getc() >= 0 || (!usb_cdc_is_configured() && !dabao_button_pressed())) return 0;
    }
    return 0;
}

static void sign_once(void) {
    uint32_t before[2], after[2];
    unsigned length = 0;
    for (uint32_t polls = 0; polls < 10000000u && length < 36; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) return;
        int byte = usb_cdc_getc();
        if (byte >= 0) arena[500 + length++] = (uint8_t)byte;
    }
    if (length != 36 || usb_cdc_getc() >= 0 || !charged_read(before)) return;
    if (!l_LeanKey_Fast_matchesDemo(arena, 0)) return;
    if (!sce_check() || !sce_init() || !restore_demo()) return;
    uint32_t pressed = (uint32_t)confirmed();
    if (!pressed) return;
    uint32_t ticket = l_LeanKey_Fast_prepareDemo(arena, length, pressed, before[0], before[1]);
    uint32_t slot = l_LeanKey_Fast_Journal_target(before[0], before[1]);
    if (!ticket || !charged_commit(slot, ticket) || !charged_read(after)) return;
    if (l_LeanKey_Fast_completeProvisionedDemo(arena, length, pressed, before[0], before[1], after[0], after[1]) != arena)
        return;
    if (!sce_clear() || l_LeanKey_Fast_replySize(arena) != 5646) return;
    usb_cdc_init();
    if (next_byte() != 'G' || usb_cdc_getc() >= 0) return;
    if (usb_cdc_write(arena + 23000, 5646)) (void)next_byte();
}

void leankey_hw_entry(void) {
    usb_cdc_init();
    int command = next_byte();
    if (command == 'D') {
        sign_once();
        return;
    }
    if ((command != 'P' && command != 'V') || usb_cdc_getc() >= 0) return;
    if (!sce_check() || !sce_init() || !usb_cdc_write((const uint8_t *)"A", 1)) return;
    uint32_t pair[2];
    int good = command == 'P' ? provision_demo() : restore_demo();
    if (!sce_clear() || !good || !charged_read(pair)) {
        (void)usb_cdc_write((const uint8_t *)"F", 1);
        return;
    }
    uint8_t reply[37];
    reply[0] = 'V';
    for (unsigned index = 0; index < 18; ++index) {
        reply[index + 1] = arena[432 + index];
        reply[index + 19] = arena[482 + index];
    }
    (void)usb_cdc_write(reply, sizeof reply);
}
