#ifndef LEANKEY_USB_CDC_H
#define LEANKEY_USB_CDC_H

#include <stdint.h>
#include <stddef.h>

/* Initialize Dabao PC13 SE0 hotplug + Corigine xUDC USB 2.0 HS CDC-ACM */
void usb_cdc_init(void);

/* Poll Corigine xUDC event ring (non-blocking, zero-IRQ) */
void usb_cdc_poll(void);

/* Returns 1 once host has completed SET_CONFIGURATION(1) */
int usb_cdc_is_configured(void);

/* Non-blocking pop of 1 byte from CDC RX queue; returns -1 if empty */
int usb_cdc_getc(void);

int usb_cdc_write_bounded(const uint8_t *buf, size_t len, uint32_t polls);
int usb_cdc_write(const uint8_t *buf, size_t len);
void usb_cdc_puts(const char *s);

/* Read Dabao physical confirmation button on PC13 (1 = pressed, 0 = released) */
int dabao_button_pressed(void);
void dabao_hold_disconnect(void);

/* Assert PC13 SE0 disconnect for ~250ms, halt UDC, and reset into boot1 */
void dabao_reboot_to_boot1(void) __attribute__((noreturn));

#endif
