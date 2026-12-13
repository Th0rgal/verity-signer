#include "sce.h"
#include "device.h"

extern uint8_t *l_LeanKey_Fast_permute(uint8_t *);

int sce_check(void) {
    static uint8_t hardware[200] __attribute__((aligned(8)));
    if (!sce_init()) return 0;
    unsigned difference = 0;
    for (unsigned test = 0; test < 3; ++test) {
        for (unsigned index = 0; index < 200; ++index) {
            uint8_t byte = test == 0 ? 0 : test == 1 ? (uint8_t)index : (uint8_t)(index * 197 + 31);
            hardware[index] = byte;
            arena[index] = byte;
        }
        if (l_LeanKey_Fast_permute(arena) != arena || !sce_permute(hardware)) {
            difference = 1;
            break;
        }
        for (unsigned index = 0; index < 200; ++index) difference |= hardware[index] ^ arena[index];
    }
    volatile uint8_t *wipe = arena;
    for (unsigned index = 0; index < 400; ++index) wipe[index] = 0;
    return sce_clear() && difference == 0;
}
