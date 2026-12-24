/* Multiplication in GF(2^64) by shifts, with a branch on each bit of the
   secret b, which CompCert keeps.  Both sides fit in a cycle.  With
   -fhw-branches=1, -fhw-fast computes both and selects, and the cycle ends
   with the test of the loop: accepted.  With the default, 2, it goes on to the
   next bit of b, and ends with a branch on it: rejected. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint64_t gfmul(uint64_t a, uint64_t b, uint32_t bits)
{
  uint64_t r = 0, k = 0;
  do {
    bits--;
    r = (r << 1) ^ (0x1B & (0 - (r >> 63)));
    if ((b >> bits) & 1) { r = r ^ a; k = k + 1; }
  } while (bits != 0);
  return r + (k << 56);
}

int main(void)
{
  printf("%llu\n", (unsigned long long)gfmul(3, 0x123456789ABCDEFULL, 64));
  return 0;
}
