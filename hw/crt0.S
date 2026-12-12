/*
 * LeanKey Zero-Rust RV32IMAC Startup & Trap Handler for Baochip-1x
 *
 * Linked at 0x60060300 (immediately past the 768-byte SignatureInFlash header).
 *
 * CRITICAL INVARIANT: `_trap_reset` MUST NOT touch any peripheral whose clock
 * may be gated (such as Corigine USB at 0x50202000), or it would double-fault
 * before resetting. `boot1` already asserted PC13 SE0 low before jumping here,
 * so writing 0x55AA directly to `SFR_RCURST0` (0x40040080) cleanly resets into
 * `boot1`, which re-enumerates USB automatically.
 */
    .section .text.init, "ax"
    .globl _start
    .type _start, @function
_start:
    .option push
    .option norelax
    lui     sp, %hi(_stack_top)
    addi    sp, sp, %lo(_stack_top)
    .option pop

    la      t0, _trap_reset
    csrw    mtvec, t0

    /* Copy .data from RRAM (_sidata) to SRAM (_sdata .. _edata) */
    la      t0, _sidata
    la      t1, _sdata
    la      t2, _edata
1:
    bgeu    t1, t2, 2f
    lw      t3, 0(t0)
    sw      t3, 0(t1)
    addi    t0, t0, 4
    addi    t1, t1, 4
    j       1b
2:
    /* Zero .bss (_sbss .. _ebss) */
    la      t1, _sbss
    la      t2, _ebss
3:
    bgeu    t1, t2, 4f
    sw      zero, 0(t1)
    addi    t1, t1, 4
    j       3b
4:
    call    leankey_hw_entry
    j       _trap_reset

    /* VexRiscv masks the low bits of `mtvec`; align trap entry to 64 bytes! */
    .p2align 6
    .globl _trap_reset
    .type _trap_reset, @function
_trap_reset:
#ifndef LEANKEY_LEGACY_SELFTEST
    .option push
    .option norelax
    la      t0, arena
    .option pop
    li      t1, 65536
    add     t1, t1, t0
6:
    sb      zero, 0(t0)
    addi    t0, t0, 1
    bne     t0, t1, 6b
    fence   iorw, iorw
#endif
    li      t0, 0x40040080      /* HW_SYSCTRL_BASE (0x40040000) + SFR_RCURST0 (32*4) */
    li      t1, 0x55AA
    sw      t1, 0(t0)
5:
    wfi
    j       5b
