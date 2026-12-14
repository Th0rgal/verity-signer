#include <stdint.h>

extern uint8_t arena[65536], snapshot[72];
extern uint8_t *l_LeanKey_Fast_completeCheckedF(uint8_t *, uint8_t *, uint32_t, uint32_t,
                                              uint32_t, uint32_t, uint32_t, uint32_t);

void lean_native_rt_dec(void *buffer) {
    if (buffer != snapshot)
        __builtin_trap();
}

uint8_t *checked_entry(uint8_t *request, uint8_t *scratch, uint32_t length, uint32_t pressed,
                       uint32_t left, uint32_t right, uint32_t read_left, uint32_t read_right) {
    if (request != arena || scratch != snapshot)
        __builtin_trap();
    return l_LeanKey_Fast_completeCheckedF(request, scratch, length, pressed,
                                          left, right, read_left, read_right);
}
