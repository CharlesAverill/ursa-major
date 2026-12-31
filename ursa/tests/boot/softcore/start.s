	.section .text.start
	.globl _start
_start:	li sp, 0x100000
	call main
	li t0, 0xF0000004
	sw a0, 0(t0)
1:	j 1b
