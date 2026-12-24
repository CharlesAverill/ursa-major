/* X25519 for a unit with one field multiplier.  After Monocypher 4
   (src/monocypher.c, which the file that includes this one has included):
   its limbs (10, of 26 and 25 bits, signed), its sums of products and their
   bounds, the order of its ladder.  What is different:
   - field elements are scalars (x20 ... x29) and not arrays, so they are in
     registers of the unit and not in memory;
   - there is one multiplication and one addition, and a counter (public)
     says what they work on; squarings and the product with 121666 use the
     multiplication too;
   - it is rolled ("we could roll the loop", fe_mul): one of the ten sums per
     turn, the ten products of a sum side by side,
     and their addition in the next turn.  g is turned by one limb
     per turn, times 19 where it wraps;
   - the carries are rolled too, in the order of the limbs, and once more 0;
   - the inverse is z^(p-2) by square and multiply (p is public), not invsqrt;
   - the scalar is shifted out of four words, not copied to an array. */

#define FE(x) i32 x##0, x##1, x##2, x##3, x##4, x##5, x##6, x##7, x##8, x##9
#define EACH(M) M(0) M(1) M(2) M(3) M(4) M(5) M(6) M(7) M(8) M(9)
#define F(a) { f0 = a##0; f1 = a##1; f2 = a##2; f3 = a##3; f4 = a##4; f5 = a##5; f6 = a##6; f7 = a##7; f8 = a##8; f9 = a##9; }
/* in reverse */
#define G(b) { g9 = b##0; g8 = b##1; g7 = b##2; g6 = b##3; g5 = b##4; g4 = b##5; g3 = b##6; g2 = b##7; g1 = b##8; g0 = b##9; }
#define G_SMALL(x) { g9 = x; g8 = g7 = g6 = g5 = g4 = g3 = g2 = g1 = g0 = 0; }
#define RES(a) { a##0 = t0; a##1 = t1; a##2 = t2; a##3 = t3; a##4 = t4; a##5 = t5; a##6 = t6; a##7 = t7; a##8 = t8; a##9 = t9; }
#define SHL(n) { e3 = (e3 << n) | (e2 >> (64 - n)); e2 = (e2 << n) | (e1 >> (64 - n)); e1 = (e1 << n) | (e0 >> (64 - n)); e0 <<= n; }
#define L26 0x3ffffff
#define L25 0x1ffffff
#define H26 ((i64)1 << 25)
#define H25 ((i64)1 << 24)

/* the program: 0 to 17 a step of the ladder; 18 to 20 the inverse; 21 the result */
#define IS_MUL(op) ((0x3b74f0 >> (op)) & 1)
#define IS_SUB(op) ((0x000a03 >> (op)) & 1)

void fit_x25519(u8 out[32], const u8 scalar[32], const u8 point[32])
{
	FE(x1_); FE(x2_); FE(z2_); FE(x3_); FE(z3_); FE(a); FE(b); FE(f); FE(g);
	i64 t0 = 0, t1 = 0, t2 = 0, t3 = 0, t4 = 0, t5 = 0, t6 = 0, t7 = 0, t8 = 0, t9 = 0, u, v, c = 0;
	i64 p0 = 0, p1 = 0, p2 = 0, p3 = 0, p4 = 0, p5 = 0, p6 = 0, p7 = 0, p8 = 0, p9 = 0;
	u64 e0 = 0, e1 = 0, e2 = 0, e3 = 0;
	int i, k, pos, op, swap;

	for (i = 31; i >= 0; i--) { u32 s = point[i]; SHL(8) e0 |= s; }
	x1_0 = e0 & L26;  x1_1 = (e0 >> 26) & L25;  x1_2 = ((e0 >> 51) | (e1 << 13)) & L26;
	x1_3 = (e1 >> 13) & L25;  x1_4 = (e1 >> 38);
	x1_5 = e2 & L25;  x1_6 = (e2 >> 25) & L26;  x1_7 = ((e2 >> 51) | (e3 << 13)) & L25;
	x1_8 = (e3 >> 12) & L26;  x1_9 = (e3 >> 38) & L25;
#define INIT(j) x3_##j = x1_##j; x2_##j = z3_##j = j == 0; z2_##j = 0;
	EACH(INIT)

	/* crypto_eddsa_trim_scalar; its first bit (254) on top */
	for (i = 31; i >= 0; i--) { u32 s = scalar[i]; SHL(8) e0 |= s; }
	e0 &= ~(u64)7; e3 = (e3 | (u64)1 << 62) << 1 | e2 >> 63; e2 = e2 << 1 | e1 >> 63; e1 = e1 << 1 | e0 >> 63; e0 <<= 1;

	swap = 0; pos = 254; op = 0;
	for (;;) {
		if (op == 0) {
			int bit = pos < 0 ? 0 : e3 >> 63;
			i32 mask = -(swap ^ bit);
			swap = bit;
			SHL(1)
#define SWAP(j) { i32 x = (x2_##j ^ x3_##j) & mask, z = (z2_##j ^ z3_##j) & mask; \
			x2_##j ^= x; x3_##j ^= x; z2_##j ^= z; z3_##j ^= z; }
			EACH(SWAP)
			if (pos < 0) { op = 18; pos = 254; }
		}
		switch (op) {
		case 0:  F(x3_) G(z3_) break;          /* a = x3 - z3 */
		case 1:  F(x2_) G(z2_) break;          /* b = x2 - z2 */
		case 2:  F(x2_) G(z2_) break;          /* x2 = x2 + z2 */
		case 3:  F(x3_) G(z3_) break;          /* z2 = x3 + z3 */
		case 4:  F(a) G(x2_) break;            /* z3 = a * x2 */
		case 5:  F(b) G(z2_) break;            /* z2 = z2 * b */
		case 6:  F(b) G(b) break;              /* a = b^2 */
		case 7:  F(x2_) G(x2_) break;          /* b = x2^2 */
		case 8:  F(z3_) G(z2_) break;          /* x3 = z3 + z2 */
		case 9:  F(z3_) G(z2_) break;          /* z2 = z3 - z2 */
		case 10: F(b) G(a) break;              /* x2 = b * a */
		case 11: F(b) G(a) break;              /* b = b - a */
		case 12: F(z2_) G(z2_) break;          /* z2 = z2^2 */
		case 13: F(b) G_SMALL(121666) break;   /* z3 = b * 121666 */
		case 14: F(x3_) G(x3_) break;          /* x3 = x3^2 */
		case 15: F(a) G(z3_) break;            /* a = a + z3 */
		case 16: F(x1_) G(z2_) break;          /* z3 = x1 * z2 */
		case 17: F(b) G(a) break;              /* z2 = b * a */
		case 18: F(z2_) G_SMALL(0) break;      /* a = z2 */
		case 19: F(a) G(a) break;              /* a = a^2 */
		case 20: F(a) G(z2_) break;            /* a = a * z2 */
		case 21: F(x2_) G(a) break;            /* x2 / z2 */
		}

		if (IS_MUL(op)) {
			for (k = 0; k <= 10; k++) {              /* fe_mul, t9 first; the products of a turn are added in the next */
				i64 even = (p0 + p2) + (p4 + p6) + p8, odd = (p1 + p3) + (p5 + p7) + p9;
				i32 w = (g0 << 4) + ((g0 << 1) + g0);  /* 19 g0 */
				t9 = t8; t8 = t7; t7 = t6; t6 = t5; t5 = t4; t4 = t3; t3 = t2; t2 = t1; t1 = t0;
				t0 = even + (odd << (~k & 1));   /* t8, t6, ...: twice the odd limbs of f */
				p0 = f0 * (i64)g0; p1 = f1 * (i64)g1; p2 = f2 * (i64)g2; p3 = f3 * (i64)g3; p4 = f4 * (i64)g4;
				p5 = f5 * (i64)g5; p6 = f6 * (i64)g6; p7 = f7 * (i64)g7; p8 = f8 * (i64)g8; p9 = f9 * (i64)g9;
				g0 = g1; g1 = g2; g2 = g3; g3 = g4; g4 = g5; g5 = g6; g6 = g7; g7 = g8; g8 = g9; g9 = w;
			}
			for (k = 0; k < 5; k++) {                /* FE_CARRY, two limbs per turn */
				u = t0 + H26; v = t1 + (u >> 26) + H25; c = v >> 25;
				t0 = t2 + c; t1 = t3; t2 = t4; t3 = t5; t4 = t6; t5 = t7; t6 = t8; t7 = t9;
				t8 = (u & L26) - H26; t9 = (v & L25) - H25;
			}
			u = t0 + ((c << 4) + (c << 1)) + H26;    /* from t9 to t0 it is 19 c */
			t0 = (u & L26) - H26; t1 += u >> 26;
		} else {
			i32 m = IS_SUB(op) ? -1 : 0;             /* fe_add, fe_sub */
			t0 = f0 + (g9 ^ m) - m; t1 = f1 + (g8 ^ m) - m; t2 = f2 + (g7 ^ m) - m; t3 = f3 + (g6 ^ m) - m; t4 = f4 + (g5 ^ m) - m;
			t5 = f5 + (g4 ^ m) - m; t6 = f6 + (g3 ^ m) - m; t7 = f7 + (g2 ^ m) - m; t8 = f8 + (g1 ^ m) - m; t9 = f9 + (g0 ^ m) - m;
		}
		if (op == 21) break;

		switch (op) {
		case 0: case 6: case 15: case 18: case 19: case 20: RES(a) break;
		case 1: case 7: case 11: RES(b) break;
		case 2: case 10: RES(x2_) break;
		case 3: case 5: case 9: case 12: case 17: RES(z2_) break;
		case 4: case 13: case 16: RES(z3_) break;
		case 8: case 14: RES(x3_) break;
		}
		if (op == 17) { pos--; op = 0; }
		else if (op == 18 || op == 20 || (op == 19 && (pos == 2 || pos == 4))) { pos--; op = pos < 0 ? 21 : 19; }
		else op++;
	}

	/* fe_tobytes: the first ten turns compute q, the others reduce and store */
	{
		i32 q = (19 * (i32)t9 + (((i32) 1) << 24)) >> 25;
		u64 bits = 0;
		int n = 0;                                       /* how many bits */
		for (k = 0; k < 20; k++) {
			int w = 26 - (k & 1);
			i32 x;
			if (k == 10) q *= 19;
			x = (i32)t0 + q;
			q = x >> w;
			{ i64 l = t0; t0 = t1; t1 = t2; t2 = t3; t3 = t4; t4 = t5; t5 = t6; t6 = t7; t7 = t8; t8 = t9; t9 = l; }
			if (k >= 10) {
				bits |= (u64)(u32)(x - (q << w)) << n;
				for (n += w; n >= 8; n -= 8) { *out++ = bits; bits >>= 8; }
			}
		}
		*out = bits;
	}
}
