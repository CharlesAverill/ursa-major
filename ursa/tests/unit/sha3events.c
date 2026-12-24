/* A hash-chained log of 8-byte events with ticks: h = SHA3-256(h, event), and
   then h = SHA3-256(h), ticks - 1 times (see sha3log.c).

   After each event the unit calls the CPU once, for two things: the CPU
   publishes the hash, and returns the next event, which it can wait for or
   take from memory.  The unit has no loads.  Each hash needs the one before. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define ROL(x, n) (((x) << (n)) | ((x) >> (64 - (n))))

__attribute((noinline)) static uint64_t next(uint64_t h0, uint64_t h1, uint64_t h2, uint64_t h3);

#define RCON(r) ((uint64_t)((0x50F4F1u >> r) & 1) << 0 | \
                 (uint64_t)((0x0DB916u >> r) & 1) << 1 | \
                 (uint64_t)((0x8C7F94u >> r) & 1) << 3 | \
                 (uint64_t)((0x327356u >> r) & 1) << 7 | \
                 (uint64_t)((0xB5D4DEu >> r) & 1) << 15 | \
                 (uint64_t)((0xD81C68u >> r) & 1) << 31 | \
                 (uint64_t)((0xBBE0CCu >> r) & 1) << 63)

__attribute((hardware))
void sha3_log(uint64_t rec, uint32_t n, uint32_t ticks, uint64_t *h)
{
  uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;
  do {
    uint64_t a4 = rec, a5 = 0x06, a6 = 0, a7 = 0, a8 = 0;   /* padding */
    uint32_t k = ticks;
    do {
    uint64_t a0 = h0, a1 = h1, a2 = h2, a3 = h3;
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
    h0 = a0; h1 = a1; h2 = a2; h3 = a3;
    a4 = 0x06; a5 = 0; a6 = 0; a7 = 0; a8 = 0;
    } while (--k != 0);
    rec = next(h0, h1, h2, h3);
  } while (--n != 0);
  h[0] = h0; h[1] = h1; h[2] = h2; h[3] = h3;
}

static void print(const uint64_t *h)
{
  for (int i = 0; i < 32; i++) printf("%02x", (unsigned)(h[i / 8] >> (8 * (i % 8))) & 0xFF);
  printf("\n");
}

static int quiet;
static const uint64_t *events;

/* The hash of a record is known: publish it, and give the next record. */
static uint64_t next(uint64_t h0, uint64_t h1, uint64_t h2, uint64_t h3)
{
  uint64_t h[4] = { h0, h1, h2, h3 };
  if (!quiet) print(h);
  return *events++;
}

/* usage: sha3events [records] [ticks] [quiet] */
int main(int argc, char **argv)
{
  uint32_t n = argc > 1 ? atoi(argv[1]) : 12, ticks = argc > 2 ? atoi(argv[2]) : 4;
  uint64_t *ev = malloc(8 * (size_t)n + 8), h[4];
  quiet = argc > 3;
  for (uint32_t i = 0; i <= n; i++) ev[i] = (i + 1) * 0x9E3779B97F4A7C15ULL;
  events = ev + 1;
  sha3_log(ev[0], n, ticks, h);
  print(h);
  free(ev);
  return 0;
}
