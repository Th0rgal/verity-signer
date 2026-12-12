#include <stdint.h>
#include <stdio.h>

uint8_t arena[65536];
extern uint8_t *l_LeanKey_Fast_keygenF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_signF(uint8_t *);

int main(void) {
    if (fread(arena + 400, 1, 32, stdin) != 32)
        return 1;
    if (l_LeanKey_Fast_keygenF(arena) != arena || arena[646])
        return 2;
    if (fwrite(arena + 432, 1, 18, stdout) != 18 || fwrite(arena + 482, 1, 18, stdout) != 18)
        return 3;
    for (;;) {
        size_t count = fread(arena + 500, 1, 36, stdin);
        if (!count && feof(stdin))
            return 0;
        if (count != 36)
            return 4;
        if (l_LeanKey_Fast_signF(arena) != arena || arena[646])
            return 5;
        if (fwrite(arena + 23000, 1, 5646, stdout) != 5646)
            return 6;
    }
}
