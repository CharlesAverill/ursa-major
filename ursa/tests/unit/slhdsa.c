/* The hash chains of SLH-DSA (FIPS 205), with SHAKE-256 and n = 16: algorithm 5,
   chain, for all the chains of a one-time key (WOTS+), as wots_pkGen and
   the signatures' verification need them.  An SLH-DSA-SHAKE-128s key pair or signature computes
   little else: hundreds of such keys, of 35 chains of 15 hashes.

   The unit loads each chain's start from memory (two words) and
   stores its end in the same place.  A hash is one Keccak permutation of
   PK.seed || ADRS || M, where ADRS holds the numbers of the chain and of the
   hash.  The state of Keccak is in 25 variables and the round constants are
   computed, as in sha3chain.c.  ursa/perf/sha3log.py (KERNEL=slhdsa) checks it
   against Python's hashlib and measures it. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define ROL(x, n) (((x) << (n)) | ((x) >> (64 - (n))))
#define RCON(r) ((uint64_t)((0x50F4F1u >> r) & 1) << 0 | \
                 (uint64_t)((0x0DB916u >> r) & 1) << 1 | \
                 (uint64_t)((0x8C7F94u >> r) & 1) << 3 | \
                 (uint64_t)((0x327356u >> r) & 1) << 7 | \
                 (uint64_t)((0xB5D4DEu >> r) & 1) << 15 | \
                 (uint64_t)((0xD81C68u >> r) & 1) << 31 | \
                 (uint64_t)((0xBBE0CCu >> r) & 1) << 63)

/* hdr: PK.seed, and the first 24 bytes of ADRS.  x: the chains, two words each. */
__attribute((hardware))
void wots_chains(uint64_t *x, const uint64_t *hdr, uint32_t len, uint32_t steps)
{
  uint64_t s0 = hdr[0], s1 = hdr[1], ad0 = hdr[2], ad1 = hdr[3], ad2 = hdr[4];
  uint32_t i = 0;
  do {
    uint64_t m0 = x[0], m1 = x[1];
    uint32_t k = 0;
    do {
    uint64_t a0 = s0, a1 = s1, a2 = ad0, a3 = ad1, a4 = ad2;
    uint64_t a5 = (uint64_t)i << 24 | (uint64_t)k << 56;   /* both big-endian, less than 256 */
    uint64_t a6 = m0, a7 = m1, a8 = 0x1F;                  /* SHAKE's padding */
    uint64_t a9 = 0, a10 = 0, a11 = 0, a12 = 0, a13 = 0, a14 = 0, a15 = 0,
             a16 = 0x8000000000000000ULL, a17 = 0, a18 = 0, a19 = 0, a20 = 0, a21 = 0,
             a22 = 0, a23 = 0, a24 = 0;
    for (uint32_t r = 0; r < 24; r++) {
      uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
      uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
      uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
      uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
      uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
      uint64_t d0 = c4 ^ ROL(c1, 1);
      uint64_t d1 = c0 ^ ROL(c2, 1);
      uint64_t d2 = c1 ^ ROL(c3, 1);
      uint64_t d3 = c2 ^ ROL(c4, 1);
      uint64_t d4 = c3 ^ ROL(c0, 1);
      uint64_t b0 = a0 ^ d0;
      uint64_t b16 = ROL(a5 ^ d0, 36);
      uint64_t b7 = ROL(a10 ^ d0, 3);
      uint64_t b23 = ROL(a15 ^ d0, 41);
      uint64_t b14 = ROL(a20 ^ d0, 18);
      uint64_t b10 = ROL(a1 ^ d1, 1);
      uint64_t b1 = ROL(a6 ^ d1, 44);
      uint64_t b17 = ROL(a11 ^ d1, 10);
      uint64_t b8 = ROL(a16 ^ d1, 45);
      uint64_t b24 = ROL(a21 ^ d1, 2);
      uint64_t b20 = ROL(a2 ^ d2, 62);
      uint64_t b11 = ROL(a7 ^ d2, 6);
      uint64_t b2 = ROL(a12 ^ d2, 43);
      uint64_t b18 = ROL(a17 ^ d2, 15);
      uint64_t b9 = ROL(a22 ^ d2, 61);
      uint64_t b5 = ROL(a3 ^ d3, 28);
      uint64_t b21 = ROL(a8 ^ d3, 55);
      uint64_t b12 = ROL(a13 ^ d3, 25);
      uint64_t b3 = ROL(a18 ^ d3, 21);
      uint64_t b19 = ROL(a23 ^ d3, 56);
      uint64_t b15 = ROL(a4 ^ d4, 27);
      uint64_t b6 = ROL(a9 ^ d4, 20);
      uint64_t b22 = ROL(a14 ^ d4, 39);
      uint64_t b13 = ROL(a19 ^ d4, 8);
      uint64_t b4 = ROL(a24 ^ d4, 14);
      a0 = b0 ^ (~b1 & b2) ^ RCON(r);
      a1 = b1 ^ (~b2 & b3);
      a2 = b2 ^ (~b3 & b4);
      a3 = b3 ^ (~b4 & b0);
      a4 = b4 ^ (~b0 & b1);
      a5 = b5 ^ (~b6 & b7);
      a6 = b6 ^ (~b7 & b8);
      a7 = b7 ^ (~b8 & b9);
      a8 = b8 ^ (~b9 & b5);
      a9 = b9 ^ (~b5 & b6);
      a10 = b10 ^ (~b11 & b12);
      a11 = b11 ^ (~b12 & b13);
      a12 = b12 ^ (~b13 & b14);
      a13 = b13 ^ (~b14 & b10);
      a14 = b14 ^ (~b10 & b11);
      a15 = b15 ^ (~b16 & b17);
      a16 = b16 ^ (~b17 & b18);
      a17 = b17 ^ (~b18 & b19);
      a18 = b18 ^ (~b19 & b15);
      a19 = b19 ^ (~b15 & b16);
      a20 = b20 ^ (~b21 & b22);
      a21 = b21 ^ (~b22 & b23);
      a22 = b22 ^ (~b23 & b24);
      a23 = b23 ^ (~b24 & b20);
      a24 = b24 ^ (~b20 & b21);
    }
    m0 = a0; m1 = a1;
    k++;
    } while (k != steps);
    x[0] = m0; x[1] = m1;
    x += 2;
    i++;
  } while (i != len);
}

/* usage: slhdsa [chains] [hashes per chain] [keys] [quiet] */
int main(int argc, char **argv)
{
  uint32_t len = argc > 1 ? atoi(argv[1]) : 35, steps = argc > 2 ? atoi(argv[2]) : 15,
           keys = argc > 3 ? atoi(argv[3]) : 1;
  uint64_t *x = malloc(16 * (size_t)len), hdr[5];
  for (int i = 0; i < 5; i++) hdr[i] = (i + 1) * 0xD1B54A32D192ED03ULL;
  for (uint32_t j = 0; j < keys; j++) {
    hdr[4] = (uint64_t)j << 56;   /* type WOTS_HASH, key pair j < 256 */
    for (uint32_t i = 0; i < 2 * len; i++) x[i] = (2 * len * j + i + 1) * 0x9E3779B97F4A7C15ULL;
    wots_chains(x, hdr, len, steps);
    if (argc <= 4)
      for (uint32_t i = 0; i < 16 * len; i++)
        printf("%02x%s", (unsigned)(x[i / 8] >> (8 * (i % 8))) & 0xFF, i % 16 == 15 ? "\n" : "");
  }
  free(x);
  return 0;
}
