/* Encrypts NCALLS blocks with aes_encrypt (AES-128), chaining them. */
#include "aes.h"
#include "../common.h"
static unsigned run(void) {
  BYTE key[16], buf[16], out[16]; WORD w[60]; unsigned s = 0;
  for (int i = 0; i < 16; i++) { key[i] = (BYTE)(i * 17 + 5); buf[i] = (BYTE)i; }
  aes_key_setup(key, w, 128);
  for (int k = 0; k < NCALLS; k++) {
    aes_encrypt(buf, out, w, 128);
    for (int i = 0; i < 16; i++) buf[i] = out[i];
  }
  for (int i = 0; i < 16; i++) s = s * 31u + buf[i];
  return s;
}
DRIVER_MAIN
