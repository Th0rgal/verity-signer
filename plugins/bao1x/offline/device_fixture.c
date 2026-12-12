#include "../hal/device.h"
#include "../hal/usb_cdc.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t slots[2] = {339998, 339999};
static unsigned reads, commits, writes, polls, samples, consumed, length, drained;
static uint8_t packet[37];
static const char *mode;

static int test(const char *name) { return !strcmp(mode, name); }

void usb_cdc_init(void) {}
void usb_cdc_poll(void) {
    ++polls;
    if (writes && !drained++) {
        for (unsigned index = 0; index < sizeof arena; ++index) if (arena[index]) abort();
        consumed = 0;
    }
}
int usb_cdc_is_configured(void) {
    return polls < 10000 && !(test("reset") && commits) && !(test("button-drop") && samples > 1024);
}
int usb_cdc_getc(void) { return consumed < length ? packet[consumed++] : -1; }
int dabao_button_pressed(void) {
    ++samples;
    if (test("held")) return 1;
    if (test("cancel")) return 0;
    return samples > 1024;
}

int journal_read(uint32_t result[2]) {
    ++reads;
    result[0] = slots[0];
    result[1] = slots[1];
    if (test("stale") && commits) result[0] = 339998;
    return !test("read-error");
}
int journal_commit(uint32_t slot, uint32_t ticket) {
    if (++commits != 1 || reads != 1 || slot != 0 || ticket != 340000 || samples != 2048) abort();
    if (test("before-write")) return 0;
    slots[slot] = ticket;
    return !test("after-write");
}
int usb_cdc_write(const uint8_t *data, size_t count) {
    if (++writes != 1 || reads != 2 || commits != 1 || slots[0] != 340000 || !test("ok") ||
        data != arena + 23000 || count != 5646) abort();
    for (unsigned index = 0; index < sizeof arena; ++index)
        if ((index < 23000 || index >= 28646) && arena[index]) abort();
    return fwrite(data, 1, count, stdout) == count;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    mode = argv[1];
    if (test("exhausted")) slots[0] = 340000;
    if (test("torn")) slots[0] = 0;
    length = (unsigned)fread(packet, 1, sizeof packet, stdin);
    leankey_hw_entry();
    for (unsigned index = 0; index < sizeof arena; ++index) if (arena[index]) abort();
    if (writes != (unsigned)test("ok")) abort();
    if (writes && (!drained || consumed || polls != 10000)) abort();
    if (commits != (unsigned)(test("ok") || test("reset") || test("stale") ||
        test("before-write") || test("after-write"))) abort();
    return 0;
}
