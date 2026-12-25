/* TACLeBench's SHA.  It has its own size_t, of 32 bits.  Bambu includes sha.h
   in its test bench, where that clashes with the system's: it was given a file with
   sha_transform and its structure alone (docs/local-memory.md). */
#include <stddef.h>
#define size_t sha_size_t
#define main sha_program_main
#include "sha.c"
#include "memhelper.c"
#include "memcpy.c"
#include "memset.c"
#include "input_small.c"
