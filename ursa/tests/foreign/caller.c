/* Results of functions that another compiler compiled (callee.c), called
   from software and from hardware functions. */
#include <stdio.h>
#ifndef HW
#define HW __attribute((hardware))
#endif

extern signed char dirty_sc(long); extern unsigned char dirty_uc(long);
extern short dirty_ss(long); extern unsigned short dirty_us(long);
extern _Bool dirty_bool(long);
extern signed char own_sc(int); extern unsigned char own_uc(int);
extern short own_ss(int); extern unsigned short own_us(int);
extern _Bool own_bool(int);

static int errors = 0;

static void check(const char *what, long x, long got, long want) {
  if (got == want) return;
  printf("%s(%ld): got %ld, expected %ld\n", what, x, got, want);
  errors++;
}

/* The five results as one number each, so that no upper bit is lost. */
#define CALLS(name, attr, p) \
  attr long name##_sc(long x) { long r = p##_sc(x); return r + 1; } \
  attr long name##_uc(long x) { long r = p##_uc(x); return r + 1; } \
  attr long name##_ss(long x) { long r = p##_ss(x); return r + 1; } \
  attr long name##_us(long x) { long r = p##_us(x); return r + 1; } \
  attr long name##_bool(long x) { return p##_bool(x) ? 1 : p##_bool(x) == 0 ? 2 : 3; } \
  attr int name##_test(long x) { return (p##_sc(x) == 44) + 2 * (p##_us(x) < 300); } \
  attr signed char name##_tail(long x) { return p##_sc(x); }

CALLS(sw_dirty, , dirty)
CALLS(sw_own, , own)
CALLS(hw_dirty, HW, dirty)
CALLS(hw_own, HW, own)

#define CHECK(name, x) \
  check(#name "_sc", x, name##_sc(x), (long)(((x) & 255) ^ 128) - 128 + 1); \
  check(#name "_uc", x, name##_uc(x), ((x) & 255) + 1); \
  check(#name "_ss", x, name##_ss(x), (long)(((x) & 65535) ^ 32768) - 32768 + 1); \
  check(#name "_us", x, name##_us(x), ((x) & 65535) + 1); \
  check(#name "_bool", x, name##_bool(x), ((x) & 1) ? 1 : 2); \
  check(#name "_test", x, name##_test(x), (((x) & 255) == 44) + 2 * (((x) & 65535) < 300)); \
  check(#name "_tail", x, name##_tail(x), (long)(((x) & 255) ^ 128) - 128)

int main(void) {
  static const long xs[] = { 0, 1, 44, 127, 128, 255, 256, 299, 300, 32767, 32768, 65535, 65536,
                             65836, 0x12345678, 0x7fffffff, -1, -128, -129, -32769 };
  signed char (*fp)(long) = dirty_sc;
  for (int i = 0; i < sizeof xs / sizeof xs[0]; i++) {
    long x = xs[i];
    CHECK(sw_own, x); CHECK(hw_own, x);
#ifndef CALLEE_EXTENDS
    CHECK(sw_dirty, x); CHECK(hw_dirty, x);
    check("pointer", x, fp(x), (long)((x & 255) ^ 128) - 128);
#endif
    dirty_sc(x);   /* a result that is not used */
  }
  printf("%d error(s)\n", errors);
  return errors != 0;
}
