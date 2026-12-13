#include "persistence.h"
#include "usb_cdc.h"

uint8_t arena[65536];

void leankey_hw_entry(void) {
    usb_cdc_init();
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) continue;
        int command = usb_cdc_getc();
        if (command < 0) continue;
        if (command != 0x52 || usb_cdc_getc() >= 0) return;
        uint8_t result[4] = {0, 0, 0, 1};
        result[0] = (uint8_t)charged_page_confirmed_blank(0);
        result[1] = (uint8_t)charged_page_confirmed_blank(1);
        result[2] = (uint8_t)retained_pages_blank();
        for (unsigned slot = 128; slot <= 161; ++slot) {
            uint32_t value;
            if (!bao1x_counter_read(slot, &value) || value) result[3] = 0;
        }
        (void)usb_cdc_write(result, sizeof result);
        return;
    }
}
