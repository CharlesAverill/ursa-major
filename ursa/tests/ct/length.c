/* Conditional addition of two numbers, if the secret c is 1.  Word 0 of a
   number is its length, which is public: the check does not know that, but
   for the option mem=a. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint32_t cadd(uint32_t *a, const uint32_t *b, uint32_t c)
{
  uint32_t n = a[0], m = 0 - (c & 1);
  uint64_t t = 0;
  for (uint32_t i = 1; i <= n; i++) {
    t += (uint64_t)a[i] + (b[i] & m);
    a[i] = (uint32_t)t;
    t >>= 32;
  }
  return (uint32_t)t;
}

int main(void)
{
  uint32_t a[4] = { 3, 0xffffffff, 2, 3 }, b[4] = { 3, 1, 0, 0xffffffff };
  uint32_t r = cadd(a, b, 1);
  printf("%u %u %u %u\n", r, a[1], a[2], a[3]);
  return 0;
}
