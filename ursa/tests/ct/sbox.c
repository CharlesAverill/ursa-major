/* A table lookup with a secret index, as in AES with its S-box in memory. */
#include <stdint.h>
#include <stdio.h>

static const uint8_t box[16] = { 12, 5, 6, 11, 9, 0, 10, 13, 3, 14, 15, 8, 4, 7, 1, 2 };

__attribute((hardware))
uint64_t sub(uint64_t x)
{
  uint64_t r = 0;
  for (uint32_t i = 0; i < 16; i++) r |= (uint64_t)box[(x >> (4 * i)) & 15] << (4 * i);
  return r;
}

int main(void)
{
  printf("%llx\n", (unsigned long long)sub(0x0123456789ABCDEFULL));
  return 0;
}
