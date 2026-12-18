#include <stdio.h>
static int sw_helper(int x) { printf("  sw_helper(%d)\n", x); return x + 100; }
__attribute((hardware)) int hw_leaf(int x) { return x * x; }
__attribute((hardware))
int hw_caller(int n) {
  int acc = 0;
  for (int i = 0; i < n; i++) { acc += hw_leaf(i); if (i % 2) acc += sw_helper(i); printf("  i=%d acc=%d\n", i, acc); }
  return acc;
}
int apply(int (*f)(int), int x) { return f(x); }
__attribute((hardware)) int hw_indirect(int (*f)(int), int x) { return f(x) + f(x + 1); }
int main(void) {
  printf("%d\n", hw_caller(5));
  printf("%d\n", hw_indirect(hw_leaf, 7));
  printf("%d\n", apply(hw_leaf, 9));
  return 0;
}
