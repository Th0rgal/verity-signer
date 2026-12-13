#include "device.h"
#include "sce.h"

uint8_t *leankey_sce_permute(uint8_t *state) {
    if (state != arena || !sce_permute(state)) __builtin_trap();
    return state;
}
