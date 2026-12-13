#include "usb_cdc.h"
#ifdef LEANKEY_SCE
#include "sce.h"
extern int sce_check(void);
#endif

uint8_t arena[65536];
extern const uint8_t public_tree[37090];
extern uint8_t *l_LeanKey_Fast_signF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_sealReply(uint8_t *);

void leankey_hw_entry(void) {
    usb_cdc_init();
    for (uint32_t polls = 0; polls < 100000000u; ++polls) {
        usb_cdc_poll();
        if (!usb_cdc_is_configured()) continue;
        int command = usb_cdc_getc();
        if (command < 0) continue;
        if (command != 0x53 || usb_cdc_getc() >= 0) return;
#ifdef LEANKEY_SCE
        if (!sce_check() || !sce_init()) {
            (void)usb_cdc_write((const uint8_t *)"F", 1);
            return;
        }
#endif
        for (unsigned index = 0; index < 100; ++index) arena[400 + index] = public_tree[index];
        for (unsigned index = 0; index < 144; ++index) arena[3900 + index] = public_tree[100 + index];
        for (unsigned index = 0; index < 36846; ++index) arena[28648 + index] = public_tree[244 + index];
        for (unsigned index = 0; index < 36; ++index) arena[500 + index] = (uint8_t)(160 + index);
        if (!usb_cdc_write((const uint8_t *)"A", 1)) return;
        if (l_LeanKey_Fast_signF(arena) != arena || arena[646]) return;
#ifdef LEANKEY_SCE
        if (!sce_clear()) return;
#endif
        if (!usb_cdc_write((const uint8_t *)"B", 1)) return;
        if (l_LeanKey_Fast_sealReply(arena) != arena) return;
        (void)usb_cdc_write(arena + 23000, 5646);
        return;
    }
}
