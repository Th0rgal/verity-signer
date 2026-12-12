#include <stddef.h>
#include <stdint.h>

extern uint8_t arena[65536];

void *__wrap_memset(void *destination, int value, size_t count) {
    uintptr_t offset = (uintptr_t)destination - (uintptr_t)arena;
    if (offset > sizeof arena || count > sizeof arena - offset)
        __builtin_trap();
    volatile uint8_t *bytes = destination;
    for (size_t index = 0; index < count; ++index)
        bytes[index] = (uint8_t)value;
    return destination;
}
