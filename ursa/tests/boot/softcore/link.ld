ENTRY(_start)
PHDRS { all PT_LOAD; }
SECTIONS { . = 0; .text : { *(.text.start) *(.text*) } :all .data : { *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) *(.bss*) *(.sbss*) *(COMMON) } :all
/DISCARD/ : { *(.note*) *(.comment*) *(.riscv*) *(.eh_frame*) } }
