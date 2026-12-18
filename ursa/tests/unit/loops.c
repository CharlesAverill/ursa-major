#include <stdio.h>
#include <stdint.h>
__attribute((hardware))
uint32_t collatz_steps(uint32_t n) {
  uint32_t s = 0;
  while (n != 1) { n = (n & 1) ? 3*n + 1 : n / 2; s++; }
  return s;
}
__attribute((hardware))
int64_t sum_sq(int32_t n) { int64_t s = 0; for (int i = -n; i <= n; i++) s += (int64_t)i * i; return s; }
int main(void) {
  for (uint32_t i = 1; i < 30; i++) printf("%u:%u ", i, collatz_steps(i));
  printf("\n%lld\n", (long long)sum_sq(1000));
  return 0;
}
