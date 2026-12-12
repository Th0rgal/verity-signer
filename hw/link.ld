/*
 * LeanKey Bare-Metal RV32IMAC Linker Script for Baochip-1x
 *
 * boot1 validates SignatureInFlash at 0x60060000 (768-byte SIGBLOCK_LEN)
 * and executes `_jal_instruction` (`jal x0, 768`), jumping to `_start` at 0x60060300.
 */
MEMORY
{
  RRAM (rx)  : ORIGIN = 0x60060300, LENGTH = 256K - 2 * 768
  SRAM (rwx) : ORIGIN = 0x61000000, LENGTH = 2048K
}

ENTRY(_start)

SECTIONS
{
  .text : ALIGN(4)
  {
    KEEP(*(.text.init))
    *(.text .text.*)
  } > RRAM

  .rodata : ALIGN(4)
  {
    *(.rodata .rodata.* .srodata .srodata.*)
    . = ALIGN(4);
    _etext = .;
  } > RRAM

  .data : ALIGN(4)
  {
    _sidata = LOADADDR(.data);
    _sdata = .;
    *(.data .data.* .sdata .sdata.*)
    . = ALIGN(4);
    _edata = .;
  } > SRAM AT > RRAM

  .bss (NOLOAD) : ALIGN(4)
  {
    _sbss = .;
    *(.bss .bss.* .sbss .sbss.* COMMON)
    . = ALIGN(4);
    _ebss = .;
  } > SRAM

  _stack_top = ORIGIN(SRAM) + LENGTH(SRAM) - 16;
  ASSERT(_start == ORIGIN(RRAM), "boot entry moved")
  ASSERT(_ebss + 4096 <= _stack_top, "insufficient stack headroom")

  /DISCARD/ :
  {
    *(.eh_frame*)
    *(.comment)
    *(.note*)
  }
}
