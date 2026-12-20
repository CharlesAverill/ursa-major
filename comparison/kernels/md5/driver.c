/* Calls md5_transform NCALLS times on varying blocks. */
#include "md5.h"
#include "../common.h"
void md5_transform(MD5_CTX *ctx, const BYTE data[]);
static unsigned run(void) {
  MD5_CTX ctx; BYTE data[64]; unsigned s = 0;
  md5_init(&ctx);
  for (int i = 0; i < 64; i++) data[i] = (BYTE)(i * 5 + 3);
  for (int k = 0; k < NCALLS; k++) { data[k & 63] ^= (BYTE)k; md5_transform(&ctx, data); }
  for (int i = 0; i < 4; i++) s = s * 31u + ctx.state[i];
  return s;
}
DRIVER_MAIN
