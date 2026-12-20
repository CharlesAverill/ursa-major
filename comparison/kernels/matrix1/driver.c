/* Calls matrix1_main (10x10 integer matrix product) NCALLS times. */
#include "../common.h"
extern int matrix1_A[], matrix1_C[];
void matrix1_init(void); void matrix1_main(void);
static unsigned run(void) {
  unsigned s = 0;
  for (int k = 0; k < NCALLS; k++) {
    matrix1_init();
    matrix1_A[k % 100] += k;
    matrix1_main();
    for (int i = 0; i < 100; i++) s = s * 31u + (unsigned)matrix1_C[i];
  }
  return s;
}
DRIVER_MAIN
