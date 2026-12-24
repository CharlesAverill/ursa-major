/* Constant-time swap of two arrays of n words, if the secret c is 1. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
void cswap(uint64_t *a, uint64_t *b, uint32_t n, uint64_t c)
{
  uint64_t m = 0 - (c & 1);
  for (uint32_t i = 0; i < n; i++) {
    uint64_t t = (a[i] ^ b[i]) & m;
    a[i] ^= t;
    b[i] ^= t;
  }
}

int main(void)
{
  uint64_t a[4] = { 1, 2, 3, 4 }, b[4] = { 5, 6, 7, 8 };
  cswap(a, b, 4, 0); cswap(a, b, 4, 1);
  for (int i = 0; i < 4; i++) printf("%d %d\n", (int)a[i], (int)b[i]);
  return 0;
}
