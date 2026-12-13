#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint8_t arena[65536];
static uint8_t retained[37090];
extern uint8_t *l_LeanKey_Fast_provisionF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_provisionDigestF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_completeProvisionedDemo(uint8_t *, uint32_t, uint32_t, uint32_t,
                                                      uint32_t, uint32_t, uint32_t);

static void restore(void) {
    memset(arena, 0, sizeof arena);
    memcpy(arena + 400, retained, 100);
    memcpy(arena + 3900, retained + 100, 144);
    memcpy(arena + 28648, retained + 244, 36846);
    for (unsigned index = 0; index < 36; ++index) arena[500 + index] = (uint8_t)(160 + index);
}

int main(void) {
    for (unsigned index = 0; index < 32; ++index) arena[400 + index] = (uint8_t)(128 + index);
    if (l_LeanKey_Fast_provisionF(arena) != arena || arena[646]) return 1;
    memcpy(retained, arena + 400, 100);
    memcpy(retained + 100, arena + 3900, 144);
    memcpy(retained + 244, arena + 28648, 36846);
    if (fwrite(retained, 1, sizeof retained, stdout) != sizeof retained) return 2;
    restore();
    if (l_LeanKey_Fast_provisionDigestF(arena) != arena || arena[646]) return 3;
    if (fwrite(arena + 65494, 1, 32, stdout) != 32) return 4;
    for (unsigned test = 0; test < 6; ++test) {
        restore();
        if (test == 1) arena[535] ^= 1;
        if (l_LeanKey_Fast_provisionDigestF(arena) != arena || arena[646]) return 5;
        if (l_LeanKey_Fast_completeProvisionedDemo(arena, test == 2 ? 35 : 36, test == 3 ? 0 : 1,
              test == 4 ? 340000 : 339998, 339999, test == 5 ? 339998 : 340000, 339999) != arena) return 6;
        for (unsigned pos = 0; pos < sizeof arena; ++pos) {
            if (!test && pos >= 23000 && pos < 28646) continue;
            if (arena[pos] != (test && pos == 646)) return 7;
        }
        if (!test && fwrite(arena + 23000, 1, 5646, stdout) != 5646) return 8;
    }
    return 0;
}
