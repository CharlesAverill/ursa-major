/* A boot loader stage: it checks the signature of the next stage, and starts it or refuses.
   The signature is LMS (RFC 8554, NIST SP 800-208) with SHAKE256/192, height 5 and w = 8
   (LMS_SHAKE_M24_H5, LMOTS_SHAKE_N24_W8, RFC 9858).

   Nearly all of the work is in the hash chains of the one-time signature: 26 chains of up to 255
   hashes, each hash of the one before.  They are in hardware.  The rest is software.

   The images and keys are those of the RFC's test case A.2, and copies with one bit changed: test.h, from vectors.py. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "test.h"

enum { N = 24, P = 26, H = 5, LMS_TYPE = 0x14, OTS_TYPE = 0x10 };
#define SIG_LEN (4 + 4 + N + P * N + 4 + H * N)

/* Keccak-f[1600], on 25 variables */
#define ROL(x, n) (((x) << (n)) | ((x) >> (64 - (n))))
#define RCON(r) ((uint64_t)((0x50F4F1u >> r) & 1) << 0 | (uint64_t)((0x0DB916u >> r) & 1) << 1 | \
                 (uint64_t)((0x8C7F94u >> r) & 1) << 3 | (uint64_t)((0x327356u >> r) & 1) << 7 | \
                 (uint64_t)((0xB5D4DEu >> r) & 1) << 15 | (uint64_t)((0xD81C68u >> r) & 1) << 31 | \
                 (uint64_t)((0xBBE0CCu >> r) & 1) << 63)
#define KECCAK_F \
  for (uint32_t r = 0; r < 24; r++) { \
    uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20, c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21, c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22; \
    uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23, c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24; \
    uint64_t d0 = c4 ^ ROL(c1, 1), d1 = c0 ^ ROL(c2, 1), d2 = c1 ^ ROL(c3, 1), d3 = c2 ^ ROL(c4, 1), d4 = c3 ^ ROL(c0, 1); \
    uint64_t b0 = a0 ^ d0, b16 = ROL(a5 ^ d0, 36), b7 = ROL(a10 ^ d0, 3), b23 = ROL(a15 ^ d0, 41), b14 = ROL(a20 ^ d0, 18); \
    uint64_t b10 = ROL(a1 ^ d1, 1), b1 = ROL(a6 ^ d1, 44), b17 = ROL(a11 ^ d1, 10), b8 = ROL(a16 ^ d1, 45), b24 = ROL(a21 ^ d1, 2); \
    uint64_t b20 = ROL(a2 ^ d2, 62), b11 = ROL(a7 ^ d2, 6), b2 = ROL(a12 ^ d2, 43), b18 = ROL(a17 ^ d2, 15), b9 = ROL(a22 ^ d2, 61); \
    uint64_t b5 = ROL(a3 ^ d3, 28), b21 = ROL(a8 ^ d3, 55), b12 = ROL(a13 ^ d3, 25), b3 = ROL(a18 ^ d3, 21), b19 = ROL(a23 ^ d3, 56); \
    uint64_t b15 = ROL(a4 ^ d4, 27), b6 = ROL(a9 ^ d4, 20), b22 = ROL(a14 ^ d4, 39), b13 = ROL(a19 ^ d4, 8), b4 = ROL(a24 ^ d4, 14); \
    a0 = b0 ^ (~b1 & b2) ^ RCON(r); a1 = b1 ^ (~b2 & b3); a2 = b2 ^ (~b3 & b4); a3 = b3 ^ (~b4 & b0); a4 = b4 ^ (~b0 & b1); \
    a5 = b5 ^ (~b6 & b7); a6 = b6 ^ (~b7 & b8); a7 = b7 ^ (~b8 & b9); a8 = b8 ^ (~b9 & b5); a9 = b9 ^ (~b5 & b6); \
    a10 = b10 ^ (~b11 & b12); a11 = b11 ^ (~b12 & b13); a12 = b12 ^ (~b13 & b14); a13 = b13 ^ (~b14 & b10); a14 = b14 ^ (~b10 & b11); \
    a15 = b15 ^ (~b16 & b17); a16 = b16 ^ (~b17 & b18); a17 = b17 ^ (~b18 & b19); a18 = b18 ^ (~b19 & b15); a19 = b19 ^ (~b15 & b16); \
    a20 = b20 ^ (~b21 & b22); a21 = b21 ^ (~b22 & b23); a22 = b22 ^ (~b23 & b24); a23 = b23 ^ (~b24 & b20); a24 = b24 ^ (~b20 & b21); \
  }

/* The rest of one chain (RFC 8554, algorithm 4b): y = H(id || q || i || j || y) for j = from .. 254.
   id has the key's 16 bytes, and qi the bytes of q and of the chain's number i, all as they are in memory.
   One hash is one permutation: the message has 47 bytes. */
__attribute((hardware))
void ots_chain(uint64_t *y, const uint64_t *id, uint64_t qi, uint32_t from)
{
  uint64_t i0 = id[0], i1 = id[1], y0 = y[0], y1 = y[1], y2 = y[2];
  uint32_t j = from;
  do {
    uint64_t a0 = i0, a1 = i1, a2 = qi | (uint64_t)j << 48 | y0 << 56, a3 = y0 >> 8 | y1 << 56, a4 = y1 >> 8 | y2 << 56;
    uint64_t a5 = y2 >> 8 | (uint64_t)0x1F << 56, a6 = 0, a7 = 0, a8 = 0, a9 = 0, a10 = 0, a11 = 0, a12 = 0;
    uint64_t a13 = 0, a14 = 0, a15 = 0, a16 = 0x8000000000000000ULL, a17 = 0, a18 = 0, a19 = 0, a20 = 0, a21 = 0;
    uint64_t a22 = 0, a23 = 0, a24 = 0;
    KECCAK_F
    y0 = a0; y1 = a1; y2 = a2;
  } while (++j < 255);
  y[0] = y0; y[1] = y1; y[2] = y2;
}

/* ---------- SHAKE256, software ---------- */

typedef struct { uint64_t a[25]; uint32_t pos; } shake;

static void permute(uint64_t *s)
{
  uint64_t a0 = s[0], a1 = s[1], a2 = s[2], a3 = s[3], a4 = s[4], a5 = s[5], a6 = s[6], a7 = s[7], a8 = s[8], a9 = s[9];
  uint64_t a10 = s[10], a11 = s[11], a12 = s[12], a13 = s[13], a14 = s[14], a15 = s[15], a16 = s[16], a17 = s[17];
  uint64_t a18 = s[18], a19 = s[19], a20 = s[20], a21 = s[21], a22 = s[22], a23 = s[23], a24 = s[24];
  KECCAK_F
  s[0] = a0; s[1] = a1; s[2] = a2; s[3] = a3; s[4] = a4; s[5] = a5; s[6] = a6; s[7] = a7; s[8] = a8; s[9] = a9;
  s[10] = a10; s[11] = a11; s[12] = a12; s[13] = a13; s[14] = a14; s[15] = a15; s[16] = a16; s[17] = a17;
  s[18] = a18; s[19] = a19; s[20] = a20; s[21] = a21; s[22] = a22; s[23] = a23; s[24] = a24;
}
static void init(shake *h) { memset(h, 0, sizeof *h); }
static void absorb(shake *h, const uint8_t *p, uint32_t len)
{
  for (uint32_t i = 0; i < len; i++) {
    h->a[h->pos >> 3] ^= (uint64_t)p[i] << (8 * (h->pos & 7));
    if (++h->pos == 136) { permute(h->a); h->pos = 0; }
  }
}
static void absorb_num(shake *h, uint32_t x, uint32_t bytes)     /* big-endian */
{
  while (bytes--) { uint8_t b = x >> (8 * bytes); absorb(h, &b, 1); }
}
static void finish(shake *h, uint8_t *out)                      /* 192 bits */
{
  h->a[h->pos >> 3] ^= (uint64_t)0x1F << (8 * (h->pos & 7));
  h->a[16] ^= 0x8000000000000000ULL;
  permute(h->a);
  for (uint32_t i = 0; i < N; i++) out[i] = h->a[i >> 3] >> (8 * (i & 7));
}

/* ---------- LMS ---------- */

static uint32_t get32(const uint8_t *p) { return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3]; }
static uint64_t load64(const uint8_t *p) { uint64_t x = 0; for (int i = 7; i >= 0; i--) x = x << 8 | p[i]; return x; }

/* RFC 8554, algorithms 4b, 6 and 6a.  key: types, I, and the root of the tree. */
static int verify(const uint8_t *key, const uint8_t *sig, uint32_t sig_len, const uint8_t *image, uint32_t len)
{
  const uint8_t *id = key + 8, *root = key + 24, *c = sig + 8, *y = c + N, *path = y + P * N + 4;
  uint8_t digest[N + 2], k[N]; uint64_t id_words[2], w[3]; shake h, kc; uint32_t q, node, sum = 0;
  if (sig_len != SIG_LEN || get32(key) != LMS_TYPE || get32(key + 4) != OTS_TYPE || get32(sig + 4) != OTS_TYPE || get32(path - 4) != LMS_TYPE) return 0;
  q = get32(sig);
  if (q >= 1u << H) return 0;
  init(&h); absorb(&h, id, 16); absorb_num(&h, q, 4); absorb_num(&h, 0x8181, 2); absorb(&h, c, N); absorb(&h, image, len); finish(&h, digest);
  for (int i = 0; i < N; i++) sum += 255 - digest[i];
  digest[N] = sum >> 8; digest[N + 1] = sum;
  id_words[0] = load64(id); id_words[1] = load64(id + 8);
  init(&kc); absorb(&kc, id, 16); absorb_num(&kc, q, 4); absorb_num(&kc, 0x8080, 2);
  for (uint32_t i = 0; i < P; i++) {
    uint64_t qi = (uint64_t)sig[0] | (uint64_t)sig[1] << 8 | (uint64_t)sig[2] << 16 | (uint64_t)sig[3] << 24 | (uint64_t)i << 40;
    for (int j = 0; j < 3; j++) w[j] = load64(y + N * i + 8 * j);
    if (digest[i] < 255) ots_chain(w, id_words, qi, digest[i]);
    for (int j = 0; j < N; j++) k[j] = w[j >> 3] >> (8 * (j & 7));
    absorb(&kc, k, N);
  }
  finish(&kc, k);
  node = (1u << H) + q;
  init(&h); absorb(&h, id, 16); absorb_num(&h, node, 4); absorb_num(&h, 0x8282, 2); absorb(&h, k, N); finish(&h, k);
  for (int i = 0; i < H; i++, node >>= 1) {
    init(&h); absorb(&h, id, 16); absorb_num(&h, node >> 1, 4); absorb_num(&h, 0x8383, 2);
    if (node & 1) { absorb(&h, path + N * i, N); absorb(&h, k, N); } else { absorb(&h, k, N); absorb(&h, path + N * i, N); }
    finish(&h, k);
  }
  sum = 0;
  for (int i = 0; i < N; i++) sum |= k[i] ^ root[i];
  return sum == 0;
}

int main(void)
{
  int wrong = 0;
  for (int t = 0; t < TESTS; t++) {
    int ok = verify(tests[t].key, tests[t].sig, tests[t].sig_len, tests[t].image, tests[t].len);
    printf("%s: %s\n", tests[t].name, ok ? "start" : "refuse");
    wrong |= ok != tests[t].good;
  }
  return wrong;
}
