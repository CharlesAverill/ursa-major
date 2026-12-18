#include <stdio.h>
#include <stdint.h>
__attribute((hardware))
int32_t ops32(int32_t a, int32_t b) {
  int32_t r = 0;
  r ^= a + b; r ^= a - b; r ^= a * b; r ^= a & b; r ^= a | b; r ^= ~a;
  r ^= a << (b & 31); r ^= a >> (b & 31); r ^= (int32_t)((uint32_t)a >> (b & 31));
  if (b != 0 && !(a == INT32_MIN && b == -1)) { r ^= a / b; r ^= a % b; r ^= (int32_t)((uint32_t)a / (uint32_t)b); }
  r ^= (a < b) + 2*(a <= b) + 4*((uint32_t)a < (uint32_t)b) + 8*(a == b);
  r ^= (int8_t)a + (uint8_t)b + (int16_t)a + (uint16_t)b;
  r ^= a / 8 + a / -4;
  return r;
}
__attribute((hardware))
int64_t ops64(int64_t a, int64_t b) {
  int64_t r = 0;
  r ^= a + b; r ^= a - b; r ^= a * b; r ^= a & b; r ^= a | b; r ^= ~a;
  r ^= a << (b & 63); r ^= a >> (b & 63); r ^= (int64_t)((uint64_t)a >> (b & 63));
  if (b != 0 && !(a == INT64_MIN && b == -1)) { r ^= a / b; r ^= a % b; r ^= (int64_t)((uint64_t)a / (uint64_t)b); }
  r ^= (a < b) + 2*(a <= b) + 4*((uint64_t)a < (uint64_t)b);
  r ^= (int32_t)a; r ^= (uint32_t)b; r ^= a / 16;
  return r;
}
__attribute((hardware))
uint64_t mulhi(uint64_t a, uint64_t b) { return (uint64_t)(((unsigned long long)a >> 32) * (b >> 32)); }
__attribute((hardware))
double fp(double x, float y) { return x * 2.5 - y / 3.0f + (x > y ? 1.0 : -1.0) + (int)x + (double)(long long)y; }
__attribute((hardware))
uint32_t rotl(uint32_t x, int k) { return (x << k) | (x >> (32 - k)); }
int main(void) {
  int32_t v32[] = {0, 1, -1, 7, -7, 123456789, -987654321, INT32_MIN, INT32_MAX, 31, 32};
  int64_t v64[] = {0, 1, -1, 7, -7, 1234567890123LL, -987654321987LL, INT64_MIN, INT64_MAX, 63};
  for (unsigned i = 0; i < sizeof v32 / sizeof *v32; i++) for (unsigned j = 0; j < sizeof v32 / sizeof *v32; j++) printf("%d ", ops32(v32[i], v32[j]));
  printf("\n");
  for (unsigned i = 0; i < sizeof v64 / sizeof *v64; i++) for (unsigned j = 0; j < sizeof v64 / sizeof *v64; j++) printf("%lld ", (long long)ops64(v64[i], v64[j]));
  printf("\n%llu %.6f %.6f %u %u\n", (unsigned long long)mulhi(0xdeadbeefcafebabeULL, 0x123456789abcdefULL), fp(3.75, -2.5f), fp(-100.0, 7.0f), rotl(0x80000001u, 1), rotl(0x12345678u, 12));
  return 0;
}
