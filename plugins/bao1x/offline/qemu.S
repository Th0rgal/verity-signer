    .section .image,"ax"
    .incbin "chain.bin"
    .section .bss
    .balign 16
arena:
    .space 65536
    .text
    .globl _start
_start:
    la s0, arena
    addi t0, s0, 400
    li t1, 128
    li t2, 160
1:
    sb t1, 0(t0)
    addi t0, t0, 1
    addi t1, t1, 1
    bne t1, t2, 1b
    addi t0, s0, 500
    li t2, 196
2:
    sb t1, 0(t0)
    addi t0, t0, 1
    addi t1, t1, 1
    bne t1, t2, 2b
    mv a0, s0
    li a1, 36
    li a2, 1
    li a3, 339998
    li a4, 339999
    li a5, 340000
    li a6, 339999
    li t0, FINISH
    jalr t0
    bne a0, s0, 4f
    li t0, SIZEFN
    jalr t0
    li a2, 5646
    bne a0, a2, 4f
    li t0, 23000
    add a1, s0, t0
    li a0, 1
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
