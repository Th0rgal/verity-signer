#ifndef LEANKEY_DEVICE_H
#define LEANKEY_DEVICE_H

#include <stdint.h>

extern uint8_t arena[65536];
int journal_read(uint32_t slots[2]);
int journal_commit(uint32_t slot, uint32_t ticket);
void leankey_hw_entry(void);

#endif
