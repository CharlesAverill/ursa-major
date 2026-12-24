/* The same power, without a branch: a mask selects the factor. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint64_t power(uint64_t x, uint64_t e, uint32_t bits)
{
  uint64_t r = 1;
  while (bits != 0) {
    bits--;
    r = r * r;
    uint64_t m = 0 - ((e >> bits) & 1);
    r = r * ((x & m) | (1 & ~m));
  }
  return r;
}

int main(void)
{
  printf("%llu\n", (unsigned long long)power(3, 0x123456789ABCDEFULL, 64));
  return 0;
}
