#include "charged.h"
#include "device.h"
#include "retained.h"
#include "sce.h"
#include "usb_cdc.h"

uint8_t arena[65536];
extern int sce_check(void);

static int next_byte(void) {
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) continue;
        int byte = usb_cdc_getc();
        if (byte >= 0) return byte;
    }
    return -1;
}

void leankey_hw_entry(void) {
    usb_cdc_init();
    int command = next_byte();
    if ((command != 'P' && command != 'V') || usb_cdc_getc() >= 0) return;
    if (!sce_check() || !sce_init() || !usb_cdc_write((const uint8_t *)"A", 1)) return;
    uint32_t pair[2];
    int good = command == 'P' ? provision_demo() : restore_demo();
    if (!sce_clear() || !good || !charged_read(pair)) {
        (void)usb_cdc_write((const uint8_t *)"F", 1);
        return;
    }
    uint8_t reply[37] = {'V'};
    for (unsigned index = 0; index < 18; ++index) {
        reply[index + 1] = arena[432 + index];
        reply[index + 19] = arena[482 + index];
    }
    (void)usb_cdc_write(reply, sizeof reply);
}
