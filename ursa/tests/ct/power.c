/* Square and multiply, modulo 2^64: x^e, for a secret e, with a branch on a
   bit of e.  CompCert turns this branch into a conditional move. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint64_t power(uint64_t x, uint64_t e, uint32_t bits)
{
  uint64_t r = 1;
  while (bits != 0) {
    bits--;
    r = r * r;
    if ((e >> bits) & 1) r = r * x;
  }
  return r;
}

int main(void)
{
  printf("%llu\n", (unsigned long long)power(3, 0x123456789ABCDEFULL, 64));
  return 0;
}
