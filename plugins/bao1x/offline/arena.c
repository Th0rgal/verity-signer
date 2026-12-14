#include <stdint.h>

extern uint8_t arena[65536];

static void check(const uint8_t *buffer, uint64_t index) {
#ifdef BAO1X_FIXED_SNAPSHOT
    extern uint8_t snapshot[72];
    if (buffer == snapshot && index < sizeof snapshot)
        return;
#endif
    if (buffer != arena || index >= sizeof arena)
        __builtin_trap();
}

__attribute__((always_inline)) uint8_t lean_native_rt_byte_array_uget(const uint8_t *buffer, uint64_t index) {
    check(buffer, index);
    return buffer[index];
}

__attribute__((always_inline)) uint8_t *lean_native_rt_byte_array_uset(uint8_t *buffer, uint64_t index, uint8_t value) {
    check(buffer, index);
    buffer[index] = value;
    return buffer;
}

__attribute__((always_inline)) uint64_t lean_native_rt_uint32_to_usize(uint32_t value) {
    return value;
}

__attribute__((always_inline)) uint32_t lean_native_rt_uint8_to_uint32(uint8_t value) {
    return value;
}

void *lean_native_rt_box(uint64_t value) {
    if (value != 0)
        __builtin_trap();
    return (void *)(uintptr_t)1;
}
