#include "usb_cdc.h"

uint8_t arena[65536];

extern uint8_t *l_LeanKey_Fast_chainF___redArg(uint64_t, uint8_t *, uint32_t, uint32_t);

void leankey_hw_entry(void) {
    usb_cdc_init();
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) continue;
        int command = usb_cdc_getc();
        if (command < 0) continue;
        if (command != 0x4b) return;
        if (l_LeanKey_Fast_chainF___redArg((UINT64_C(58) << 32) | 400, arena, 0, 15) != arena)
            return;
        (void)usb_cdc_write(arena + 440, 18);
        return;
    }
}
