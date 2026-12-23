/* A chain of SHA3-256 hashes whose every k-th hash is recorded.

   Solana's "proof of history" is such a chain (of SHA-256): computing it
   takes one hash after the other, and with the recorded hashes others can
   check its parts at the same time.  The unit computes the chain and calls
   the CPU to record a hash; the CPU prints it. */
#define CHECKPOINTS
#include "sha3chain.c"
