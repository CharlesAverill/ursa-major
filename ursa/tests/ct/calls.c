/* Units that call the CPU.  The state s is secret, the number of rounds n and
   what the software gets are not.

   absorb: the result of the call is a word of input: a secret, or public by
   declaration; no branch depends on it.
   retry: a branch depends on it. */
#include <stdint.h>
#include <stdio.h>

__attribute((noinline)) static uint64_t input(uint32_t i) { return 0x9E3779B97F4A7C15ULL * (i + 1); }
__attribute((noinline)) static uint32_t more(uint32_t i) { return i < 5; }

__attribute((hardware))
uint64_t absorb(uint64_t s, uint32_t n)
{
  for (uint32_t i = 0; i < n; i++) s = (s ^ input(i)) * 0x100000001B3ULL;
  return s;
}

__attribute((hardware))
uint64_t retry(uint64_t s)
{
  uint32_t i = 0;
  do { s = s * 5 + i; i++; } while (more(i));
  return s;
}

/* It calls itself, for a public n.  The inner call uses the unit; the stub
   keeps s. */
__attribute((hardware))
uint32_t depth(uint64_t s, uint32_t n)
{
  uint32_t k = 0;
  if (n != 0) k = depth(n, n - 1);
  s = s * 3 + k;
  return (uint32_t)(s >> 32) & 1;
}

int main(void)
{
  printf("%llu %llu %u\n", (unsigned long long)absorb(1, 10), (unsigned long long)retry(1), depth(1, 4));
  return 0;
}
