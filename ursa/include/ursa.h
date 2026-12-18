/* Ursa Major: marking functions for hardware compilation.

   Use HARDWARE (or the GCC-style __attribute((hardware))) in front of a
   function definition to compile it to a Koika hardware unit:

       HARDWARE uint32_t f(uint32_t x) { ... }

   Note: glibc's <sys/cdefs.h> defines __attribute__(x) to nothing when
   the compiler is not GCC (CompCert preprocesses with -U__GNUC__), so the
   spelling __attribute__((hardware)) is erased after including system
   headers.  __attribute((hardware)) and HARDWARE are not affected. */
#ifndef _URSA_H
#define _URSA_H
#define HARDWARE __attribute((hardware))
#endif
