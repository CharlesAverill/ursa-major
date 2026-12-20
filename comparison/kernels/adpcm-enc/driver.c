/* Encodes NCALLS sample pairs with adpcm_enc_encode. */
#include "../common.h"
extern int adpcm_enc_test_data[];
void adpcm_enc_init(void); int adpcm_enc_encode(int, int);
static unsigned run(void) {
  unsigned s = 0;
  adpcm_enc_init();
  for (int k = 0; k < NCALLS; k++)
    s = s * 31u + (unsigned)adpcm_enc_encode(adpcm_enc_test_data[2 * k], adpcm_enc_test_data[2 * k + 1]);
  return s;
}
DRIVER_MAIN
