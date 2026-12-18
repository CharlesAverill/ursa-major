/* Multi-file test: a.c and b.c both define a static hardware function
   named [helper]; each file gets its own unit, and both buses link. */
#include <stdio.h>
#include "../../include/ursa.h"
int b_entry(int x);
static HARDWARE int helper(int x) { return x * 3 + 1; }
HARDWARE int a_entry(int x) { printf("a_entry(%d)\n", x); return helper(x) + b_entry(x); }
int main(void) {
  int s = 0;
  for (int i = 0; i < 5; i++) s += a_entry(i);
  printf("sum = %d\n", s);
  return s & 0xff;
}
