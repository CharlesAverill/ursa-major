/* The hash chain of boot.c, with Stoffelen's Keccak-f in assembly */
extern void keccakf1600(uint32_t *);   /* Stoffelen's assembly, on halves of even and odd bits */
static inline uint32_t sq(uint32_t x) { x &= 0x55555555; x = (x | x >> 1) & 0x33333333; x = (x | x >> 2) & 0x0F0F0F0F; x = (x | x >> 4) & 0x00FF00FF; return (x | x >> 8) & 0xFFFF; }
static inline uint32_t sp(uint32_t x) { x &= 0xFFFF; x = (x | x << 8) & 0x00FF00FF; x = (x | x << 4) & 0x0F0F0F0F; x = (x | x << 2) & 0x33333333; return (x | x << 1) & 0x55555555; }
static inline void put(uint32_t *s, int i, uint64_t v) { uint32_t l = v, h = v >> 32; s[2 * i] = sq(l) | sq(h) << 16; s[2 * i + 1] = sq(l >> 1) | sq(h >> 1) << 16; }
static inline uint64_t get(uint32_t *s, int i) { uint32_t e = s[2 * i], o = s[2 * i + 1]; return (uint64_t)(sp(e >> 16) | sp(o >> 16) << 1) << 32 | (sp(e) | sp(o) << 1); }
__attribute__((noinline))
void ots_chain(uint64_t *y, const uint64_t *id, uint64_t qi, uint32_t from)
{
  uint64_t y0 = y[0], y1 = y[1], y2 = y[2]; uint32_t j = from, i0[2], i1[2], s[50]; put(i0, 0, id[0]); put(i1, 0, id[1]);
  do {
    s[0] = i0[0]; s[1] = i0[1]; s[2] = i1[0]; s[3] = i1[1];
    put(s, 2, qi | (uint64_t)j << 48 | y0 << 56); put(s, 3, y0 >> 8 | y1 << 56); put(s, 4, y1 >> 8 | y2 << 56); put(s, 5, y2 >> 8 | (uint64_t)0x1F << 56);
    for (int i = 12; i < 50; i++) s[i] = 0;
    s[33] = 0x80000000u;
    keccakf1600(s);
    y0 = get(s, 0); y1 = get(s, 1); y2 = get(s, 2);
  } while (++j < 255);
  y[0] = y0; y[1] = y1; y[2] = y2;
}

