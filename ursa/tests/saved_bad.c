#include <stdio.h>
/* The control of saved.sh: a circuit that goes K numbers of 64 bits from the start of its caller's array.
   This is undefined for K < 0 and K > 3, and it is how a circuit could get to a saved register. */
#ifdef STORE
__attribute((hardware)) long long touch(long long *p, int k) { p[k] = p[k] ^ 0; return 1; }
#else
__attribute((hardware)) long long touch(long long *p, int k) { return p[k]; }
#endif
int user(int n) { long long a[4]; for (int i = 0; i < 4; i++) a[i] = n + i; return (int) (touch(a, K) != 0) + (int) a[n & 3]; }
int main(void) { int x = 1; for (int i = 0; i < 3; i++) x += user(i); printf("done %d\n", x > 0); return 0; }
