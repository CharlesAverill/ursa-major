/* Small arrays of the frame and constant tables: every width, constant and
   variable indices, mixed widths, copies of structures, what must stay in
   memory (docs/local-memory.md; -fhw-frame-regs, -fhw-tables). */
#include <stdio.h>
#include <stdint.h>
#include <string.h>

typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;

static const u8 t8[13] = {3, 200, 7, 255, 0, 1, 128, 127, 99, 42, 17, 254, 77};
static const int8_t ts8[8] = {-1, 5, -128, 127, 0, -7, 9, 100};
static const u16 t16[9] = {1, 65535, 300, 4000, 50000, 6, 7, 32768, 9};
static const int16_t ts16[4] = {-1, -32768, 32767, 12};
static const u32 t32[16] = {1, 0xffffffff, 3, 0x80000000, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0xdeadbeef};
static const u64 t64[5] = {1, 0xffffffffffffffffull, 0x8000000000000000ull, 0x0123456789abcdefull, 42};
static const struct { u8 a; u32 b; u16 c; } ts[4] = {{1, 2, 3}, {4, 5, 6}, {7, 0xfffffff8, 9}, {10, 11, 12}};
static const u32 t2d[3][4] = {{1, 2, 3, 4}, {5, 6, 7, 8}, {9, 10, 11, 12}};

__attribute((hardware)) u64 lookups(u32 x) {
    u64 h = 0;
    for (int i = 0; i < 13; i++) h = h * 31 + t8[i] + t8[(x + i) % 13];
    h ^= (u64)(int64_t) ts8[x & 7] << 8;
    h += t16[x % 9]; h ^= ts16[x & 3];
    h += t32[(x >> 2) & 15]; h ^= t64[x % 5];
    h += ts[x & 3].b * 7 + ts[(x >> 1) & 3].a + ts[(x >> 3) & 3].c;
    h ^= t2d[x % 3][x & 3];
    return h;
}
/* a pointer that walks through a table */
__attribute((hardware)) u32 walk(u32 n) {
    u32 s = 0;
    for (const u32 *p = t32; p < t32 + (n & 15); p++) s = s * 3 + *p;
    return s;
}
__attribute((hardware)) u64 bytes(u32 x) {
    u8 a[16]; u64 h = 0;
    for (int i = 0; i < 16; i++) a[i] = (u8)(x * (i + 1) >> 3);
    for (int r = 0; r < 5; r++)
        for (int i = 0; i < 16; i++) { u8 t = a[i]; a[i] = a[(i * 5 + r) & 15] ^ t8[t % 13]; a[(i * 5 + r) & 15] = t; }
    for (int i = 0; i < 16; i++) h = h * 257 + a[i];
    return h;
}
__attribute((hardware)) u64 signs(int x) {
    int8_t a[8]; int16_t b[8]; int c[8]; int64_t d[4]; int64_t h = 0;
    for (int i = 0; i < 8; i++) { a[i] = x >> i; b[i] = x * i; c[i] = x - i * 1000; }
    for (int i = 0; i < 4; i++) d[i] = (int64_t) x << (8 * i);
    for (int i = 0; i < 8; i++) h = h * 5 + a[(i + x) & 7] + b[(i ^ x) & 7] - c[7 - i] + d[i & 3];
    return h;
}
__attribute((hardware)) u32 schedule(const u32 *in) {
    u32 w[64], a = 1, b = 2;
    for (int i = 0; i < 16; i++) w[i] = in[i];
    for (int i = 16; i < 64; i++) w[i] = w[i - 16] + (w[i - 15] >> 3 ^ w[i - 15] << 7) + w[i - 7] + (w[i - 2] >> 10);
    for (int i = 0; i < 64; i++) { u32 t = a + w[i] + t32[i & 15]; a = b ^ (t << 5 | t >> 27); b = t; }
    return a ^ b;
}
/* words and bytes of the same memory */
__attribute((hardware)) u64 mixed(u32 x) {
    union { u8 b[16]; u32 w[4]; u64 q[2]; u16 h[8]; } u; u64 r = 0;
    u.w[0] = x; u.w[1] = ~x; u.w[2] = x * 7; u.w[3] = x + 9;
    r = u.q[0] ^ u.q[1];
    u.b[3] = 0x5a; u.b[8] ^= u.b[1];
    r = r * 3 + u.w[0] + u.h[4];
    u.q[1] += r;
    for (int i = 0; i < 16; i++) r = r * 7 + u.b[i];
    return r;
}
__attribute((hardware)) u64 mixed_index(u32 x) {
    union { u8 b[32]; u32 w[8]; } u; u64 r = 0;
    for (int i = 0; i < 8; i++) u.w[i] = x * (i + 1);
    for (int i = 0; i < 32; i++) u.b[(i * 7 + x) & 31] += (u8) i;
    for (int i = 0; i < 8; i++) r = r * 11 + u.w[(i + x) & 7];
    return r;
}
struct s { u32 a, b; u8 c[4]; u64 d; };
__attribute((hardware)) u64 copies(u32 x) {
    struct s p, q, v[2];
    u8 k[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    p.a = x; p.b = x + 1; p.c[0] = 1; p.c[1] = x; p.c[2] = 3; p.c[3] = 4; p.d = (u64) x << 33 | 5;
    q = p; q.a++; v[0] = q; v[1] = p; v[1].c[x & 3] = 77;
    return v[0].a + v[1].b * 3 + v[1].c[2] * 5 + v[1].d + q.c[1] + k[x & 7];
}
__attribute((hardware)) u64 matrix(u32 x) {
    u32 a[4][4], b[4][4], c[4][4]; u64 h = 0;
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { a[i][j] = x + i * 4 + j; b[i][j] = x ^ (i + j * 3); }
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { u32 s = 0; for (int k = 0; k < 4; k++) s += a[i][k] * b[k][j]; c[i][j] = s; }
    for (int i = 0; i < 16; i++) h = h * 13 + c[i >> 2][i & 3];
    return h;
}
__attribute((hardware)) u32 pointers(u32 n) {
    u32 a[10], *p = a, *e = a + 10, s = 0;
    while (p != e) *p++ = n++ * 3;
    for (p = e; p > a;) s = s * 5 + *--p;
    return s;
}
/* not written before it is read: the source does not use the value */
__attribute((hardware)) u32 partly(u32 x) {
    u32 a[4]; a[x & 3] = x; return a[x & 3] + 1;
}
/* the address goes to the CPU: these stay in memory */
static void fill(u32 *p, int n) { while (n--) *p++ = n * 9; }
void (*volatile fillp)(u32 *, int) = fill;
__attribute((hardware)) u32 escapes(u32 x) {
    u32 a[6]; fillp(a, 6); a[x % 6] += x; return a[0] + a[3] * a[5];
}
__attribute((hardware)) u32 strings(u32 x) {
    char b[20]; memset(b, 'a' + x % 20, 19); b[19] = 0; b[x % 19] = '!'; return (u32) strlen(b) + (u32) b[x % 7];
}
__attribute((hardware)) double doubles(double x) {
    double a[4]; float f[3];
    for (int i = 0; i < 4; i++) a[i] = x * (i + 1);
    f[0] = (float) x; f[1] = f[0] + 1; f[2] = f[1] * f[0];
    return a[0] + a[3] - f[2] + a[1] * a[2];
}
__attribute((hardware)) u32 recursive(u32 n) {
    u32 a[3]; a[0] = n; a[1] = n * n; a[2] = 7;
    return n == 0 ? 1 : recursive(n - 1) + a[n % 3] + a[0];
}
int main(void) {
    u32 in[16];
    for (u32 i = 0; i < 40; i++) {
        u32 x = i * 2654435761u >> (i & 7);
        for (int j = 0; j < 16; j++) in[j] = x * (j + 1);
        printf("%llx %x %llx %llx %x\n", (unsigned long long) lookups(x), walk(x), (unsigned long long) bytes(x),
               (unsigned long long) signs((int) x), schedule(in));
        printf("%llx %llx %llx %llx %x\n", (unsigned long long) mixed(x), (unsigned long long) mixed_index(x),
               (unsigned long long) copies(x), (unsigned long long) matrix(x), pointers(x));
        printf("%x %x %x %g %x\n", partly(x), escapes(x), strings(x), doubles(i * 0.75), recursive(i % 7));
    }
    return 0;
}
