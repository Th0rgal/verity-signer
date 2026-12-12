#include "../hal/device.h"

uint32_t blocks[2][8];

int storage_read_block(uint32_t slot, uint32_t words[8]) {
    if (slot > 1) __builtin_trap();
    for (unsigned index = 0; index < 8; ++index) words[index] = blocks[slot][index];
    return 1;
}

int storage_commit_block(uint32_t slot, const uint32_t words[8]) {
    if (slot > 1) __builtin_trap();
    for (unsigned index = 0; index < 8; ++index) blocks[slot][index] = words[index];
    return 1;
}
