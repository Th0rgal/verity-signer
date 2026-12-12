    .section .bss
    .balign 4096
bottom:
    .space 4096
top:
    .space 4
    .text
    .globl _start
_start:
    la sp, top
    la t0, bottom
    li t1, 165
1:
    sb t1, 0(t0)
    addi t0, t0, 1
    bne t0, sp, 1b
    call run_fixture
    la t0, top
    bne sp, t0, 4f
    la t0, bottom
    li t1, 165
2:
    beq t0, sp, 4f
    lbu t2, 0(t0)
    bne t2, t1, 3f
    addi t0, t0, 1
    j 2b
3:
    sub t0, sp, t0
    li t1, 4096
    bgeu t0, t1, 4f
    sw t0, 0(sp)
    li a0, 2
    mv a1, sp
    li a2, 4
    li a7, 64
    ecall
    li t0, 4
    bne a0, t0, 4f
    li a0, 1
    la a1, captured
    li a2, 5646
    li a7, 64
    ecall
    li t0, 5646
    bne a0, t0, 4f
    li a0, 0
    j 5f
4:
    li a0, 1
5:
    li a7, 93
    ecall
