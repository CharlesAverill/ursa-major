/* NCALLS blocks of SHA (TACLeBench's sha_transform), the digest chained. */
#include "../common.h"
typedef unsigned long LONG;   /* sha.h, whose size_t is not that of stdio.h */
struct SHA_INFO { LONG digest[5], count_lo, count_hi, data[16]; };
void sha_transform(struct SHA_INFO *);
static unsigned run(void) {
  static struct SHA_INFO s; unsigned r = 0;
  for (int i = 0; i < 5; i++) s.digest[i] = 0x67452301u * (i + 1);
  for (int k = 0; k < NCALLS; k++) {
    for (int i = 0; i < 16; i++) s.data[i] = (unsigned)(i * 0x9e3779b9u + k);
    sha_transform(&s);
  }
  for (int i = 0; i < 5; i++) r = r * 31u + (unsigned) s.digest[i];
  return r;
}
DRIVER_MAIN
