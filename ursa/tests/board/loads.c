/* Loads of all sizes, unaligned, and stores; a load in each arm of a
   condition; with SAME, a loaded value that is used twice and once more
   under a condition that depends on it.  cosim.py has the same function in
   Python. */
#include <stdio.h>
#include <string.h>
#include "ursa.h"
HARDWARE long f(char *p, long n) {
  long s = 0, t = 0;
  for (long i = 0; i < n; i++) {
    s += *(long *)(p + i) + *(short *)(p + 2 * i + 1) + *(int *)(p + 3 * i) + p[i];
    if (i & 1) t = *(int *)(p + 6 * i + 5); else t = *(short *)(p + 4 * i + 1);
    s ^= t;
#ifdef SAME
    long x = *(long *)(p + 8 * i + 3);
    s += x; t ^= x;
    if (x & 1) t += x;
    s += t;
#endif
    *(long *)(p + 40 + 9 * i) = s; *(short *)(p + 7 * i + 3) = i; *(int *)(p + 5 * i + 2) = s; p[i] = 3;
  }
  return s;
}
static union { long l[64]; char c[512]; } b;
int main(void) { for (int i = 0; i < 512; i++) b.c[i] = i * 7; printf("%ld\n", f(b.c, 20)); return 0; }
