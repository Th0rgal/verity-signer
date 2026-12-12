#include <stdint.h>
#include <stdio.h>
#include <string.h>

uint8_t arena[65536];
extern uint8_t *l_LeanKey_Fast_keygenF(uint8_t *);
extern uint8_t *l_LeanKey_Fast_signF(uint8_t *);

extern uint32_t l_LeanKey_Fast_replySize(uint8_t *);
extern uint8_t *l_LeanKey_Fast_completeDemo(uint8_t *, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);

static int demo(void) {
    if (fread(arena + 500, 1, 36, stdin) != 36 || getchar() != EOF || ferror(stdin))
        return 7;
    if (l_LeanKey_Fast_completeDemo(arena, 36, 1, 339998, 339999, 340000, 339999) != arena)
        return 8;
    uint32_t size = l_LeanKey_Fast_replySize(arena);
    if (size != 0 && size != 5646)
        return 9;
    for (size_t index = 0; index < sizeof arena; ++index) {
        if (index >= 23000 && index < 23000 + size)
            continue;
        if (arena[index] != (index == 646 && size == 0))
            return 10;
    }
    return fwrite(arena + 23000, 1, size, stdout) == size ? 0 : 11;
}

int main(int argc, char **argv) {
    if (fread(arena + 400, 1, 32, stdin) != 32)
        return 1;
    if (argc == 2 && !strcmp(argv[1], "--demo"))
        return demo();
    if (argc != 1)
        return 12;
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
