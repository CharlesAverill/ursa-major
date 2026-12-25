/* Products by constants, rotations, and operations on constants that appear
   in a cycle: what -fhw-simp rewrites (KIRsimp.v).  A product by -1 was once a
   shift by 64, which Koika's C++ simulator computed wrongly (shifts.cpp). */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware)) uint32_t mul32(uint32_t x)
{ uint32_t h = 0;
  h = h * 31 + (x * 0u ^ h);
  h = h * 31 + (x * 1u ^ h);
  h = h * 31 + (x * 2u ^ h);
  h = h * 31 + (x * 3u ^ h);
  h = h * 31 + (x * 5u ^ h);
  h = h * 31 + (x * 7u ^ h);
  h = h * 31 + (x * 8u ^ h);
  h = h * 31 + (x * 9u ^ h);
  h = h * 31 + (x * 10u ^ h);
  h = h * 31 + (x * 15u ^ h);
  h = h * 31 + (x * 17u ^ h);
  h = h * 31 + (x * 24u ^ h);
  h = h * 31 + (x * 60u ^ h);
  h = h * 31 + (x * 100u ^ h);
  h = h * 31 + (x * 120u ^ h);
  h = h * 31 + (x * 127u ^ h);
  h = h * 31 + (x * 255u ^ h);
  h = h * 31 + (x * 3329u ^ h);
  h = h * 31 + (x * 65535u ^ h);
  h = h * 31 + (x * 65536u ^ h);
  h = h * 31 + (x * 2147483647u ^ h);
  h = h * 31 + (x * 2147483648u ^ h);
  h = h * 31 + (x * 2147483649u ^ h);
  h = h * 31 + (x * 4294967292u ^ h);
  h = h * 31 + (x * 4294967294u ^ h);
  h = h * 31 + (x * 4294967295u ^ h);
  h = h * 31 + (x * 3435973837u ^ h);
  h = h * 31 + (x * 4294963967u ^ h);
  return h; }

__attribute((hardware)) uint64_t mul64(uint64_t x)
{ uint64_t h = 0;
  h = h * 31 + (x * 1ull ^ h);
  h = h * 31 + (x * 3ull ^ h);
  h = h * 31 + (x * 8ull ^ h);
  h = h * 31 + (x * 19ull ^ h);
  h = h * 31 + (x * 38ull ^ h);
  h = h * 31 + (x * 120ull ^ h);
  h = h * 31 + (x * 1000ull ^ h);
  h = h * 31 + (x * 2147483647ull ^ h);
  h = h * 31 + (x * 2147483648ull ^ h);
  h = h * 31 + (x * 4294967295ull ^ h);
  h = h * 31 + (x * 4294967296ull ^ h);
  h = h * 31 + (x * 4294967297ull ^ h);
  h = h * 31 + (x * 9223372036854775807ull ^ h);
  h = h * 31 + (x * 9223372036854775808ull ^ h);
  h = h * 31 + (x * 9223372036854775809ull ^ h);
  h = h * 31 + (x * 18446744073709551608ull ^ h);
  h = h * 31 + (x * 18446744073709551597ull ^ h);
  h = h * 31 + (x * 18446744073709551614ull ^ h);
  h = h * 31 + (x * 18446744073709551615ull ^ h);
  return h; }

/* signed indices: extended, then multiplied */
__attribute((hardware)) int64_t index(int i, int j)
{ return (int64_t) i * -1 + (int64_t) j * -120 + (int64_t) (i - j) * 4096 + (int64_t) -i * 3; }

#define ROL(x, n) (((x) << (n)) | ((x) >> (64 - (n))))
__attribute((hardware)) uint64_t rot(uint64_t x, uint64_t y)
{ return ROL(x, 1) ^ ROL(y, 3) ^ ROL(x + 0, 63) ^ ROL(x ^ y, 32) ^ (y | 0) ^ (x << 63) ^ (y >> 63); }

/* constants that reach the loop: folded in the first iteration */
__attribute((hardware)) uint32_t fold(uint32_t n)
{ uint32_t a = 0, b = 1, c = 0xffffffffu, i;
  for (i = 0; i < n; i++) { uint32_t t = a + b; a = b; b = t; c = (c ^ t) * 3 - (i & 0); if (a > 1000) c = ~c; }
  return a ^ (b << 7) ^ c; }

int main(void)
{
  static const uint64_t v[] = { 0, 1, 2, 3, 0x7f, 0x80, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
    0x123456789abcdef0ull, 0x7fffffffffffffffull, 0x8000000000000000ull, 0xfffffffffffffffeull, 0xffffffffffffffffull };
  int i, j, n = sizeof v / sizeof *v;
  for (i = 0; i < n; i++) {
    printf("%x %llx %x\n", mul32((uint32_t) v[i]), (unsigned long long) mul64(v[i]), fold(i * 5));
    for (j = 0; j < n; j += 3)
      printf(" %lld %llx\n", (long long) index((int) v[i], (int) v[j]), (unsigned long long) rot(v[i], v[j]));
  }
  return 0;
}
