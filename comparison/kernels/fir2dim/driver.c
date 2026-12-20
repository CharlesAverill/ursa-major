/* Calls fir2dim_main (3x3 float filter over a 4x4 image) NCALLS times. */
#include "../common.h"
void fir2dim_init(void); void fir2dim_main(void); int fir2dim_return(void);
static unsigned run(void) {
  unsigned s = 0;
  for (int k = 0; k < NCALLS; k++) { fir2dim_init(); fir2dim_main(); s = s * 31u + (unsigned)fir2dim_return(); }
  return s;
}
DRIVER_MAIN
