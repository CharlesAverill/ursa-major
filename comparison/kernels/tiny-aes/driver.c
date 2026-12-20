/* Encrypts NCALLS blocks with AES_ECB_encrypt (AES-128), in place. */
#include <stdint.h>
#include "aes.h"
#include "../common.h"
static unsigned run(void) {
  struct AES_ctx ctx; uint8_t key[16], buf[16]; unsigned s = 0;
  for (int i = 0; i < 16; i++) { key[i] = (uint8_t)(i * 17 + 5); buf[i] = (uint8_t)i; }
  AES_init_ctx(&ctx, key);
  for (int k = 0; k < NCALLS; k++) AES_ECB_encrypt(&ctx, buf);
  for (int i = 0; i < 16; i++) s = s * 31u + buf[i];
  return s;
}
DRIVER_MAIN
