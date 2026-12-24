/* Compiled by the system's C compiler.  The calling conventions of x86-64 and
   AArch64 (not of RISC-V: run-foreign.sh) say nothing
   of the upper bits of a register that holds a char, a short or a _Bool, so
   these definitions, which return a whole register, are as good as ones with
   the types that caller.c declares, and their upper bits are never clean. */
#define DIRT 0x5a5a5a5a00000000L

long dirty_sc(long x) { return x ^ DIRT; }
long dirty_uc(long x) { return x ^ DIRT; }
long dirty_ss(long x) { return x ^ DIRT; }
long dirty_us(long x) { return x ^ DIRT; }
long dirty_bool(long x) { return (x & 1) | 0x7bcdef00L | DIRT; }

/* With their own types: clean or not, as the compiler likes. */
signed char own_sc(int x) { return x; }
unsigned char own_uc(int x) { return x; }
short own_ss(int x) { return x; }
unsigned short own_us(int x) { return x; }
_Bool own_bool(int x) { return x & 1; }
