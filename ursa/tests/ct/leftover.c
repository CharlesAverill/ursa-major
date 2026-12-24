/* The bound of the loop is not initialized if n is 0 (undefined behavior, if
   it is then read).  The register holds what the last call has left. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
uint64_t leftover(uint32_t n)
{
  uint32_t bound;
  uint64_t s = 1;
  if (n != 0) bound = n;
  for (uint32_t i = 0; i < (bound & 255); i++) s = s * 3 + 1;
  return s;
}

int main(void)
{
  printf("%llu\n", (unsigned long long)leftover(5));
  return 0;
}
