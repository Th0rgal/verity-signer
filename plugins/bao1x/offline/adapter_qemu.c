#include "../hal/device.h"
#include "../hal/usb_cdc.h"

static unsigned consumed, samples, reads, committed, drained, sent;
uint8_t captured[5646];

void usb_cdc_init(void) {}
void usb_cdc_poll(void) { if (sent) drained = 1; }
int usb_cdc_is_configured(void) { return !drained; }
int usb_cdc_getc(void) { return consumed < 36 ? (int)(160 + consumed++) : -1; }
int dabao_button_pressed(void) { return ++samples > 1024; }

int journal_read(uint32_t result[2]) {
    if (++reads != committed + 1) __builtin_trap();
    result[0] = committed ? 340000 : 339998;
    result[1] = 339999;
    return 1;
}

int journal_commit(uint32_t slot, uint32_t ticket) {
    if (slot || ticket != 340000 || reads != 1 || samples != 2048 || committed) __builtin_trap();
    committed = 1;
    return 1;
}

int usb_cdc_write(const uint8_t *data, size_t count) {
    if (sent || !committed || reads != 2 || data != arena + 23000 || count != sizeof captured)
        __builtin_trap();
    for (unsigned index = 0; index < sizeof arena; ++index)
        if ((index < 23000 || index >= 28646) && arena[index]) __builtin_trap();
    for (unsigned index = 0; index < count; ++index) captured[index] = data[index];
    sent = 1;
    return 1;
}

void run_fixture(void) {
    leankey_hw_entry();
    if (!drained || !sent || consumed != 36) __builtin_trap();
    for (unsigned index = 0; index < sizeof arena; ++index) if (arena[index]) __builtin_trap();
}
