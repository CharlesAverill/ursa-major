	.section .text.start
	.globl _start
_start:	li t0, 0x2000
	csrs mstatus, t0
	la sp, stack_top
	call main
	slli a0, a0, 1
	ori a0, a0, 1
	la t0, tohost
	sd a0, 0(t0)
1:	j 1b
	.section .tohost,"aw"
	.align 6
	.globl tohost
tohost:	.dword 0
	.align 6
	.globl fromhost
fromhost: .dword 0
