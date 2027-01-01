#include <stdio.h>
#include <stdint.h>
/* Arithmetic on constants of 64 bits with their upper bits set, which the circuit generator does itself: a loop starts with
   j = 0 in the state before, so j - 2 is an operation on two constants there.  Until 2027-01-01 the Verilog had 1 for
   (0 - 2) & 15, and SHA-512 was wrong: Koika's optimizer computed with 63 bits. */
typedef uint64_t u64;
__attribute((hardware)) u64 back(const u64 *t, int rounds) {
  u64 s = 0;
  for (int i = 0; i < rounds; i++)
    for (size_t j = 0; j < 16; j++) { s = s * 3 + t[(j - 2) & 15]; s ^= t[(j - 15) & 15] + (j - 7); }
  return s;
}
__attribute((hardware)) u64 wrap(const u64 *t, int n) {
  u64 s = 1; for (u64 j = 0; j < (u64) n; j++) { u64 k = j - 1, m = j + 0x8000000000000001ull; s = s * 5 + (k > m) + 2 * (k >> 60) + t[k & 15] * (m ^ k); }
  return s;
}
__attribute((hardware)) long long neg(const long long *t, int n) {
  long long s = 0; for (long long j = 0; j < n; j++) s += t[j] * (j - 0x4000000000000000ll) + (j - 5 < 0) - (j * -3 > -7);
  return s;
}
int main(void) {
  u64 t[16]; for (int i = 0; i < 16; i++) t[i] = 0x9e3779b97f4a7c15ull * (i + 1);
  printf("%016llx %016llx\n", (unsigned long long) back(t, 3), (unsigned long long) back(t, 1));
  for (int n = 0; n < 5; n++) printf("%016llx %016llx\n", (unsigned long long) wrap(t, n), (unsigned long long) neg((long long *) t, n));
  return 0;
}
