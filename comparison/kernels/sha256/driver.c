/* Calls sha256_transform NCALLS times on varying blocks. */
#include "sha256.h"
#include "../common.h"
void sha256_transform(SHA256_CTX *ctx, const BYTE data[]);
static unsigned run(void) {
  SHA256_CTX ctx; BYTE data[64]; unsigned s = 0;
  sha256_init(&ctx);
  for (int i = 0; i < 64; i++) data[i] = (BYTE)(i * 7 + 1);
  for (int k = 0; k < NCALLS; k++) { data[k & 63] ^= (BYTE)k; sha256_transform(&ctx, data); }
  for (int i = 0; i < 8; i++) s = s * 31u + ctx.state[i];
  return s;
}
DRIVER_MAIN
