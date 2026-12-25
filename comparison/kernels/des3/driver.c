/* Encrypts NCALLS blocks with three_des_crypt, chaining them. */
#include "des.h"
#include "../common.h"
static unsigned run(void) {
  BYTE key[24], buf[8], out[8], ks[3][16][6]; unsigned s = 0;
  for (int i = 0; i < 24; i++) key[i] = (BYTE)(i * 17 + 5);
  for (int i = 0; i < 8; i++) buf[i] = (BYTE)i;
  three_des_key_setup(key, ks, DES_ENCRYPT);
  for (int k = 0; k < NCALLS; k++) {
    three_des_crypt(buf, out, ks);
    for (int i = 0; i < 8; i++) buf[i] = out[i];
  }
  for (int i = 0; i < 8; i++) s = s * 31u + buf[i];
  return s;
}
DRIVER_MAIN
