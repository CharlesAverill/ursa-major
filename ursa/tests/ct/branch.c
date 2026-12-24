/* As power.c, but the branch is too long for a conditional move: CompCert keeps
   it.  (k counts the multiplications.) */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint64_t branch(uint64_t x, uint64_t e, uint32_t bits)
{
  uint64_t r = 1, k = 0;
  while (bits != 0) {
    bits--;
    r = r * r;
    if ((e >> bits) & 1) { r = r * x; k = k + 1; }
  }
  return r + (k << 56);
}

int main(void)
{
  printf("%llu\n", (unsigned long long)branch(3, 0x123456789ABCDEFULL, 64));
  return 0;
}
