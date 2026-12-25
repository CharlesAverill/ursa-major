/* One program in two files, for -fwhole-program: static functions, variables
   and structures with the same name, shared and incomplete structures,
   and hardware functions that call into the other file. */
#include <stdio.h>
#include "shared.h"
struct local { uint32_t x, y; };           /* another one is in b.c */
uint32_t shared;
static uint32_t count = 5;
static uint32_t step(uint32_t x) { count++; return rot(x, 7) + count; }

__attribute((hardware)) static uint32_t twist(uint32_t x)
{ return rot(x, 3) ^ 0x5bd1e995u; }

__attribute((hardware)) uint32_t apply(uint32_t (*f)(uint32_t), uint32_t x)
{ return f(x) + twist(x); }

uint32_t a_local(void) { struct local l = {1, 2}; return l.x + 10 * l.y + sizeof l; }
uint32_t b_local(void), b_count(void);

int main(void)
{
  struct node n3 = {0, 30}, n2 = {&n3, 20}, n1 = {&n2, 10};
  box b = {{1, 2, 3, 4}, {&n1, 5}};
  union word w; w.w = 0x01020304;
  printf("%u\n", sum_list(&n1));
  uint32_t m = mix(&b, &w);
  printf("%u %u\n", m, b.a[2]);
  printf("%u\n", hidden_get(hidden_make(77)));
  shared = 9;
  printf("%u %u\n", apply(step, 3), apply(hidden_get ? twist : step, 4));
  printf("%u %u %u %u %u\n", a_local(), b_local(), b_count(), count, table[3]);
  return m & 63;
}
