#include <stdio.h>
/* Tail calls from hardware functions: the stub makes the tail call itself. */
static int sw_helper(int x) { printf("  sw_helper(%d)\n", x); return x * 7 + 1; }
__attribute((hardware)) int hw_tail_sw(int x) { int y = x + 3; return sw_helper(y); }
__attribute((hardware)) int hw_sum(int n, int acc) { if (n == 0) return acc; return hw_sum(n - 1, acc + n); }
__attribute((hardware)) int hw_even(int n);
__attribute((hardware)) int hw_odd(int n) { if (n == 0) return 0; return hw_even(n - 1); }
__attribute((hardware)) int hw_even(int n) { if (n == 0) return 1; return hw_odd(n - 1); }
int main(void) {
  printf("%d\n", hw_tail_sw(5));
  printf("%d\n", hw_sum(100, 0));
  printf("%d %d\n", hw_even(10), hw_odd(7));
  return 0;
}
