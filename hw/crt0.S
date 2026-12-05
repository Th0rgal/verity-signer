/*
 * LeanKey Zero-Rust RV32IMAC Startup & Trap Handler for Baochip-1x
 *
 * Linked at 0x60060300 (immediately past the 768-byte SignatureInFlash header).
 * Any unexpected trap invokes `dabao_reboot_to_boot1` (asserts PC13 SE0 low
 * for ~300ms and writes 0x55AA to SFR_RCURST0), returning cleanly to boot1.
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

    .p2align 2
    .globl _trap_reset
    .type _trap_reset, @function
_trap_reset:
    /* Re-initialize SP safely before calling C reboot helper */
    .option push
    .option norelax
    lui     sp, %hi(_stack_top)
    addi    sp, sp, %lo(_stack_top)
    .option pop
    j       dabao_reboot_to_boot1
