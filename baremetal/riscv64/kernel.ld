/* Linker script for QEMU RISC-V 64 `-machine virt` (OpenSBI jumps to S-mode at 0x80200000) */
OUTPUT_ARCH(riscv)
ENTRY(_start)

SECTIONS
{
    . = 0x80200000;

    .text : {
        KEEP(*(.text.boot))
        *(.text .text.*)
    }

    .rodata : ALIGN(16) {
        *(.rodata .rodata.*)
    }

    .data : ALIGN(16) {
        *(.data .data.*)
    }

    .bss : ALIGN(16) {
        __bss_start = .;
        *(.bss .bss.* COMMON)
        . = ALIGN(16);
        __bss_end = .;
    }

    /* 4KB-aligned identity/boot page table page + 16KB supervisor boot stack */
    . = ALIGN(4096);
    __root_page_table = .;
    . += 4096;

    . = ALIGN(16);
    __stack_bottom = .;
    . += 16384;
    __stack_top = .;
}
