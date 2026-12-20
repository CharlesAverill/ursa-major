/* Shared by the drivers: NCALLS calls of the kernel's top function,
   then a checksum of the results.  With -DRETURN_CHECKSUM (for
   whole-program HLS tools such as Vericert, which have no printf) main
   returns the checksum instead of printing it. */
#ifndef NCALLS
#define NCALLS 8
#endif
#ifdef RETURN_CHECKSUM
#define DRIVER_MAIN int main(void) { return (int)run(); }
#else
#include <stdio.h>
#define DRIVER_MAIN int main(void) { printf("checksum %u\n", run()); return 0; }
#endif
