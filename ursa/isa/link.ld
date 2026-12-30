ENTRY(_start)
SECTIONS { . = 0x80000000; .text : { *(.text.start) *(.text*) } . = ALIGN(4096); .tohost : { *(.tohost) } .data : { *(.rodata*) *(.srodata*) *(.data*) *(.sdata*) *(.bss*) *(.sbss*) *(COMMON) }
  . = ALIGN(16); . += 0x10000; stack_top = .; }
