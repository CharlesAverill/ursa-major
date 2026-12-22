/* Shifted, extended and combined operands, bit fields, multiply-add: the
   forms that a back end folds into one operation (AArch64 most of all).
   Written by a script; each function returns a hash of its results. */
#include <stdio.h>
#include <stdint.h>

__attribute((hardware))
uint64_t w32_0(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a + (b << 1));
  h = h * 31 + (uint64_t)(a - (b << 1));
  h = h * 31 + (uint64_t)(a & (b << 1));
  h = h * 31 + (uint64_t)(a | (b << 1));
  h = h * 31 + (uint64_t)(a ^ (b << 1));
  h = h * 31 + (uint64_t)(a & ~(b << 1));
  h = h * 31 + (uint64_t)(a | ~(b << 1));
  h = h * 31 + (uint64_t)(a ^ ~(b << 1));
  h = h * 31 + (uint64_t)(-(b << 1));
  h = h * 31 + (uint64_t)(~(b << 1));
  h = h * 31 + (uint64_t)((b << 1));
  h = h * 31 + (uint64_t)(a < (b << 1));
  h = h * 31 + (uint64_t)(a == (b << 1));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b << 1)));
  h = h * 31 + (uint64_t)(a + (b >> 1));
  h = h * 31 + (uint64_t)(a - (b >> 1));
  h = h * 31 + (uint64_t)(a & (b >> 1));
  h = h * 31 + (uint64_t)(a | (b >> 1));
  h = h * 31 + (uint64_t)(a ^ (b >> 1));
  h = h * 31 + (uint64_t)(a & ~(b >> 1));
  h = h * 31 + (uint64_t)(a | ~(b >> 1));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 1));
  h = h * 31 + (uint64_t)(-(b >> 1));
  h = h * 31 + (uint64_t)(~(b >> 1));
  h = h * 31 + (uint64_t)((b >> 1));
  h = h * 31 + (uint64_t)(a < (b >> 1));
  h = h * 31 + (uint64_t)(a == (b >> 1));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b >> 1)));
  h = h * 31 + (uint64_t)(a + (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a - (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a & (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a | (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a ^ (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a & ~(uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a | ~(uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a ^ ~(uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(-(uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(~(uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a < (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(a == (uint32_t)((int32_t)b >> 1));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(uint32_t)((int32_t)b >> 1)));
  h = h * 31 + (uint64_t)(a + ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a - ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a & ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a | ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a & ~((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a | ~((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(-((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(~((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a < ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(a == ((b >> 1) | (b << 31)));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)((b >> 1) | (b << 31))));
  h = h * 31 + (uint64_t)(a + (b << 7));
  h = h * 31 + (uint64_t)(a - (b << 7));
  h = h * 31 + (uint64_t)(a & (b << 7));
  h = h * 31 + (uint64_t)(a | (b << 7));
  return h;
}

__attribute((hardware))
uint64_t w32_1(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a ^ (b << 7));
  h = h * 31 + (uint64_t)(a & ~(b << 7));
  h = h * 31 + (uint64_t)(a | ~(b << 7));
  h = h * 31 + (uint64_t)(a ^ ~(b << 7));
  h = h * 31 + (uint64_t)(-(b << 7));
  h = h * 31 + (uint64_t)(~(b << 7));
  h = h * 31 + (uint64_t)((b << 7));
  h = h * 31 + (uint64_t)(a < (b << 7));
  h = h * 31 + (uint64_t)(a == (b << 7));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b << 7)));
  h = h * 31 + (uint64_t)(a + (b >> 7));
  h = h * 31 + (uint64_t)(a - (b >> 7));
  h = h * 31 + (uint64_t)(a & (b >> 7));
  h = h * 31 + (uint64_t)(a | (b >> 7));
  h = h * 31 + (uint64_t)(a ^ (b >> 7));
  h = h * 31 + (uint64_t)(a & ~(b >> 7));
  h = h * 31 + (uint64_t)(a | ~(b >> 7));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 7));
  h = h * 31 + (uint64_t)(-(b >> 7));
  h = h * 31 + (uint64_t)(~(b >> 7));
  h = h * 31 + (uint64_t)((b >> 7));
  h = h * 31 + (uint64_t)(a < (b >> 7));
  h = h * 31 + (uint64_t)(a == (b >> 7));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b >> 7)));
  h = h * 31 + (uint64_t)(a + (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a - (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a & (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a | (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a ^ (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a & ~(uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a | ~(uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a ^ ~(uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(-(uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(~(uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a < (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(a == (uint32_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(uint32_t)((int32_t)b >> 7)));
  h = h * 31 + (uint64_t)(a + ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a - ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a & ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a | ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a & ~((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a | ~((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(-((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(~((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a < ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(a == ((b >> 7) | (b << 25)));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)((b >> 7) | (b << 25))));
  h = h * 31 + (uint64_t)(a + (b << 31));
  h = h * 31 + (uint64_t)(a - (b << 31));
  h = h * 31 + (uint64_t)(a & (b << 31));
  h = h * 31 + (uint64_t)(a | (b << 31));
  h = h * 31 + (uint64_t)(a ^ (b << 31));
  h = h * 31 + (uint64_t)(a & ~(b << 31));
  h = h * 31 + (uint64_t)(a | ~(b << 31));
  h = h * 31 + (uint64_t)(a ^ ~(b << 31));
  return h;
}

__attribute((hardware))
uint64_t w32_2(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(-(b << 31));
  h = h * 31 + (uint64_t)(~(b << 31));
  h = h * 31 + (uint64_t)((b << 31));
  h = h * 31 + (uint64_t)(a < (b << 31));
  h = h * 31 + (uint64_t)(a == (b << 31));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b << 31)));
  h = h * 31 + (uint64_t)(a + (b >> 31));
  h = h * 31 + (uint64_t)(a - (b >> 31));
  h = h * 31 + (uint64_t)(a & (b >> 31));
  h = h * 31 + (uint64_t)(a | (b >> 31));
  h = h * 31 + (uint64_t)(a ^ (b >> 31));
  h = h * 31 + (uint64_t)(a & ~(b >> 31));
  h = h * 31 + (uint64_t)(a | ~(b >> 31));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 31));
  h = h * 31 + (uint64_t)(-(b >> 31));
  h = h * 31 + (uint64_t)(~(b >> 31));
  h = h * 31 + (uint64_t)((b >> 31));
  h = h * 31 + (uint64_t)(a < (b >> 31));
  h = h * 31 + (uint64_t)(a == (b >> 31));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(b >> 31)));
  h = h * 31 + (uint64_t)(a + (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a - (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a & (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a | (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a ^ (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a & ~(uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a | ~(uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a ^ ~(uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(-(uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(~(uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a < (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(a == (uint32_t)((int32_t)b >> 31));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)(uint32_t)((int32_t)b >> 31)));
  h = h * 31 + (uint64_t)(a + ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a - ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a & ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a | ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a & ~((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a | ~((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(-((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(~((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a < ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(a == ((b >> 31) | (b << 1)));
  h = h * 31 + (uint64_t)(((int32_t)a >= (int32_t)((b >> 31) | (b << 1))));
  h = h * 31 + (uint64_t)(a & ~b);
  h = h * 31 + (uint64_t)(a | ~b);
  h = h * 31 + (uint64_t)(a ^ ~b);
  h = h * 31 + (uint64_t)(a + b * c);
  h = h * 31 + (uint64_t)(a - b * c);
  h = h * 31 + (uint64_t)(a & 0xF0F0);
  h = h * 31 + (uint64_t)(a | 0x0FF0);
  h = h * 31 + (uint64_t)(a ^ 0xFF00FF);
  h = h * 31 + (uint64_t)((a & 0x70) == 0);
  h = h * 31 + (uint64_t)((b & 0x8100) != 0);
  h = h * 31 + (uint64_t)(-a);
  h = h * 31 + (uint64_t)(~b);
  return h;
}

__attribute((hardware))
uint64_t w32_3(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a * b);
  return h;
}

__attribute((hardware))
uint64_t w64_0(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a + (b << 1));
  h = h * 31 + (uint64_t)(a - (b << 1));
  h = h * 31 + (uint64_t)(a & (b << 1));
  h = h * 31 + (uint64_t)(a | (b << 1));
  h = h * 31 + (uint64_t)(a ^ (b << 1));
  h = h * 31 + (uint64_t)(a & ~(b << 1));
  h = h * 31 + (uint64_t)(a | ~(b << 1));
  h = h * 31 + (uint64_t)(a ^ ~(b << 1));
  h = h * 31 + (uint64_t)(-(b << 1));
  h = h * 31 + (uint64_t)(~(b << 1));
  h = h * 31 + (uint64_t)((b << 1));
  h = h * 31 + (uint64_t)(a < (b << 1));
  h = h * 31 + (uint64_t)(a == (b << 1));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b << 1)));
  h = h * 31 + (uint64_t)(a + (b >> 1));
  h = h * 31 + (uint64_t)(a - (b >> 1));
  h = h * 31 + (uint64_t)(a & (b >> 1));
  h = h * 31 + (uint64_t)(a | (b >> 1));
  h = h * 31 + (uint64_t)(a ^ (b >> 1));
  h = h * 31 + (uint64_t)(a & ~(b >> 1));
  h = h * 31 + (uint64_t)(a | ~(b >> 1));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 1));
  h = h * 31 + (uint64_t)(-(b >> 1));
  h = h * 31 + (uint64_t)(~(b >> 1));
  h = h * 31 + (uint64_t)((b >> 1));
  h = h * 31 + (uint64_t)(a < (b >> 1));
  h = h * 31 + (uint64_t)(a == (b >> 1));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b >> 1)));
  h = h * 31 + (uint64_t)(a + (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a - (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a & (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a | (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a ^ (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a & ~(uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a | ~(uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a ^ ~(uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(-(uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(~(uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a < (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(a == (uint64_t)((int64_t)b >> 1));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(uint64_t)((int64_t)b >> 1)));
  h = h * 31 + (uint64_t)(a + ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a - ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a & ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a | ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a & ~((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a | ~((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(-((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(~((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a < ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(a == ((b >> 1) | (b << 63)));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)((b >> 1) | (b << 63))));
  h = h * 31 + (uint64_t)(a + (b << 13));
  h = h * 31 + (uint64_t)(a - (b << 13));
  h = h * 31 + (uint64_t)(a & (b << 13));
  h = h * 31 + (uint64_t)(a | (b << 13));
  return h;
}

__attribute((hardware))
uint64_t w64_1(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a ^ (b << 13));
  h = h * 31 + (uint64_t)(a & ~(b << 13));
  h = h * 31 + (uint64_t)(a | ~(b << 13));
  h = h * 31 + (uint64_t)(a ^ ~(b << 13));
  h = h * 31 + (uint64_t)(-(b << 13));
  h = h * 31 + (uint64_t)(~(b << 13));
  h = h * 31 + (uint64_t)((b << 13));
  h = h * 31 + (uint64_t)(a < (b << 13));
  h = h * 31 + (uint64_t)(a == (b << 13));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b << 13)));
  h = h * 31 + (uint64_t)(a + (b >> 13));
  h = h * 31 + (uint64_t)(a - (b >> 13));
  h = h * 31 + (uint64_t)(a & (b >> 13));
  h = h * 31 + (uint64_t)(a | (b >> 13));
  h = h * 31 + (uint64_t)(a ^ (b >> 13));
  h = h * 31 + (uint64_t)(a & ~(b >> 13));
  h = h * 31 + (uint64_t)(a | ~(b >> 13));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 13));
  h = h * 31 + (uint64_t)(-(b >> 13));
  h = h * 31 + (uint64_t)(~(b >> 13));
  h = h * 31 + (uint64_t)((b >> 13));
  h = h * 31 + (uint64_t)(a < (b >> 13));
  h = h * 31 + (uint64_t)(a == (b >> 13));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b >> 13)));
  h = h * 31 + (uint64_t)(a + (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a - (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a & (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a | (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a ^ (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a & ~(uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a | ~(uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a ^ ~(uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(-(uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(~(uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a < (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(a == (uint64_t)((int64_t)b >> 13));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(uint64_t)((int64_t)b >> 13)));
  h = h * 31 + (uint64_t)(a + ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a - ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a & ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a | ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a & ~((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a | ~((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(-((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(~((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a < ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(a == ((b >> 13) | (b << 51)));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)((b >> 13) | (b << 51))));
  h = h * 31 + (uint64_t)(a + (b << 63));
  h = h * 31 + (uint64_t)(a - (b << 63));
  h = h * 31 + (uint64_t)(a & (b << 63));
  h = h * 31 + (uint64_t)(a | (b << 63));
  h = h * 31 + (uint64_t)(a ^ (b << 63));
  h = h * 31 + (uint64_t)(a & ~(b << 63));
  h = h * 31 + (uint64_t)(a | ~(b << 63));
  h = h * 31 + (uint64_t)(a ^ ~(b << 63));
  return h;
}

__attribute((hardware))
uint64_t w64_2(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(-(b << 63));
  h = h * 31 + (uint64_t)(~(b << 63));
  h = h * 31 + (uint64_t)((b << 63));
  h = h * 31 + (uint64_t)(a < (b << 63));
  h = h * 31 + (uint64_t)(a == (b << 63));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b << 63)));
  h = h * 31 + (uint64_t)(a + (b >> 63));
  h = h * 31 + (uint64_t)(a - (b >> 63));
  h = h * 31 + (uint64_t)(a & (b >> 63));
  h = h * 31 + (uint64_t)(a | (b >> 63));
  h = h * 31 + (uint64_t)(a ^ (b >> 63));
  h = h * 31 + (uint64_t)(a & ~(b >> 63));
  h = h * 31 + (uint64_t)(a | ~(b >> 63));
  h = h * 31 + (uint64_t)(a ^ ~(b >> 63));
  h = h * 31 + (uint64_t)(-(b >> 63));
  h = h * 31 + (uint64_t)(~(b >> 63));
  h = h * 31 + (uint64_t)((b >> 63));
  h = h * 31 + (uint64_t)(a < (b >> 63));
  h = h * 31 + (uint64_t)(a == (b >> 63));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(b >> 63)));
  h = h * 31 + (uint64_t)(a + (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a - (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a & (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a | (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a ^ (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a & ~(uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a | ~(uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a ^ ~(uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(-(uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(~(uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a < (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(a == (uint64_t)((int64_t)b >> 63));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)(uint64_t)((int64_t)b >> 63)));
  h = h * 31 + (uint64_t)(a + ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a - ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a & ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a | ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a ^ ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a & ~((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a | ~((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a ^ ~((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(-((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(~((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a < ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(a == ((b >> 63) | (b << 1)));
  h = h * 31 + (uint64_t)(((int64_t)a >= (int64_t)((b >> 63) | (b << 1))));
  h = h * 31 + (uint64_t)(a & ~b);
  h = h * 31 + (uint64_t)(a | ~b);
  h = h * 31 + (uint64_t)(a ^ ~b);
  h = h * 31 + (uint64_t)(a + b * c);
  h = h * 31 + (uint64_t)(a - b * c);
  h = h * 31 + (uint64_t)(a & 0xF0F0);
  h = h * 31 + (uint64_t)(a | 0x0FF0);
  h = h * 31 + (uint64_t)(a ^ 0xFF00FF);
  h = h * 31 + (uint64_t)((a & 0x70) == 0);
  h = h * 31 + (uint64_t)((b & 0x8100) != 0);
  h = h * 31 + (uint64_t)(-a);
  h = h * 31 + (uint64_t)(~b);
  return h;
}

__attribute((hardware))
uint64_t w64_3(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a * b);
  return h;
}

__attribute((hardware))
uint64_t ext_0(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)(a + ((uint64_t)(int64_t)(int32_t)b << 0));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(uint32_t)b << 0));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(int64_t)(int32_t)b << 0));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(uint32_t)b << 0));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(int64_t)(int32_t)b << 1));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(uint32_t)b << 1));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(int64_t)(int32_t)b << 1));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(uint32_t)b << 1));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(int64_t)(int32_t)b << 2));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(uint32_t)b << 2));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(int64_t)(int32_t)b << 2));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(uint32_t)b << 2));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(int64_t)(int32_t)b << 3));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(uint32_t)b << 3));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(int64_t)(int32_t)b << 3));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(uint32_t)b << 3));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(int64_t)(int32_t)b << 4));
  h = h * 31 + (uint64_t)(a + ((uint64_t)(uint32_t)b << 4));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(int64_t)(int32_t)b << 4));
  h = h * 31 + (uint64_t)(a - ((uint64_t)(uint32_t)b << 4));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int8_t)a << 0));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int8_t)b << 0));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int8_t)(a >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((uint32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((int32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int8_t)a << 3));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int8_t)b << 3));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int8_t)(a >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((uint32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((int32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int8_t)a << 7));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int8_t)b << 7));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int8_t)(a >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((uint32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int8_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint8_t)a << 0));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint8_t)b << 0));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint8_t)(a >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((uint32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((int32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint8_t)a << 3));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint8_t)b << 3));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint8_t)(a >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((uint32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((int32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint8_t)a << 7));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint8_t)b << 7));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint8_t)(a >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((uint32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint8_t)((int32_t)b >> 7));
  return h;
}

__attribute((hardware))
uint64_t ext_1(uint64_t a, uint64_t b, uint64_t c) {
  uint64_t h = 7;
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int16_t)a << 0));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int16_t)b << 0));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int16_t)(a >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((uint32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((int32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int16_t)a << 3));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int16_t)b << 3));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int16_t)(a >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((uint32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((int32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(int16_t)a << 7));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(int16_t)b << 7));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(int16_t)(a >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((uint32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(int16_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint16_t)a << 0));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint16_t)b << 0));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint16_t)(a >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((uint32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((int32_t)b >> 0));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint16_t)a << 3));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint16_t)b << 3));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint16_t)(a >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((uint32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((int32_t)b >> 3));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(uint16_t)a << 7));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)(uint16_t)b << 7));
  h = h * 31 + (uint64_t)((uint64_t)(int64_t)(uint16_t)(a >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((uint32_t)b >> 7));
  h = h * 31 + (uint64_t)((uint32_t)(int32_t)(uint16_t)((int32_t)b >> 7));
  h = h * 31 + (uint64_t)((a >> 5) & 0x7FF);
  h = h * 31 + (uint64_t)(((uint32_t)a >> 9) & 0x3F);
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)(a << 20) >> 40));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)((uint32_t)a << 11) >> 20));
  h = h * 31 + (uint64_t)((uint64_t)((int64_t)a / 16));
  h = h * 31 + (uint64_t)((uint32_t)((int32_t)b / 64));
  return h;
}

__attribute((hardware))
uint64_t addr(uint8_t *p, uint64_t *q, uint32_t *r, int32_t i, uint32_t u, int64_t l) {
  uint64_t h = q[i] + r[u] + p[l] + q[l] + r[i] + p[u];
  q[u] = h; r[l] = (uint32_t)h; p[i] = (uint8_t)h;
  return h + q[2] + r[1] + p[3];
}

static uint64_t rng = 88172645463325252ULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(void) {
  static const uint64_t edge[] = { 0, 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x7FFFFFFFFFFFFFFFULL,
                                   0x8000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL, 0x80, 0x8000 };
  uint8_t p[8]; uint64_t q[8]; uint32_t r[8];
  for (int t = 0; t < 40; t++) {
    uint64_t a = t < 10 ? edge[t] : next(), b = t < 20 ? edge[(t * 7) % 10] : next(), c = next();
    printf("%d", t);
    printf(" %llx", (unsigned long long)w32_0((uint32_t)a, (uint32_t)b, (uint32_t)c));
    printf(" %llx", (unsigned long long)w32_1((uint32_t)a, (uint32_t)b, (uint32_t)c));
    printf(" %llx", (unsigned long long)w32_2((uint32_t)a, (uint32_t)b, (uint32_t)c));
    printf(" %llx", (unsigned long long)w32_3((uint32_t)a, (uint32_t)b, (uint32_t)c));
    printf(" %llx", (unsigned long long)w64_0(a, b, c));
    printf(" %llx", (unsigned long long)w64_1(a, b, c));
    printf(" %llx", (unsigned long long)w64_2(a, b, c));
    printf(" %llx", (unsigned long long)w64_3(a, b, c));
    printf(" %llx", (unsigned long long)ext_0(a, b, c));
    printf(" %llx", (unsigned long long)ext_1(a, b, c));
    for (int k = 0; k < 8; k++) { p[k] = next(); q[k] = next(); r[k] = next(); }
    printf(" %llx\n", (unsigned long long)addr(p + 4, q + 4, r + 4, -(t % 4), t % 4, t % 7 - 3));
  }
  return 0;
}
