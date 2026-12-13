#include <stdint.h>
#include <stdio.h>

uint8_t arena[65536];
extern uint8_t *l_LeanKey_Fast_keygenF(uint8_t *);

int main(void) {
    for (unsigned index = 0; index < 32; ++index) arena[400 + index] = (uint8_t)index;
    if (l_LeanKey_Fast_keygenF(arena) != arena || arena[646]) return 1;
    return fwrite(arena + 400, 1, 100, stdout) != 100 ||
           fwrite(arena + 3900, 1, 144, stdout) != 144 ||
           fwrite(arena + 28648, 1, 36846, stdout) != 36846;
}
