/* Calls iir_main (biquad float filter) NCALLS times. */
#include "../common.h"
void iir_init(void); void iir_main(void); int iir_return(void);
static unsigned run(void) {
  unsigned s = 0;
  for (int k = 0; k < NCALLS; k++) { iir_init(); iir_main(); s = s * 31u + (unsigned)iir_return(); }
  return s;
}
DRIVER_MAIN
