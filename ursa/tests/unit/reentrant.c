/* Re-entrant hardware functions: direct recursion, mutual recursion
   between hardware and software, and a hardware comparator called back
   by qsort from inside a hardware function. */
#include <stdio.h>
#include <stdlib.h>

__attribute((hardware)) int fib(int n) { return n < 2 ? 1 : fib(n - 1) + fib(n - 2); }

int is_odd(unsigned n);
__attribute((hardware)) int is_even(unsigned n) { return n == 0 ? 1 : is_odd(n - 1); }
int is_odd(unsigned n) { return n == 0 ? 0 : is_even(n - 1); }

__attribute((hardware)) int cmp(const void* a, const void* b) {
  int x = *(const int*)a, y = *(const int*)b;
  return (x > y) - (x < y);
}
__attribute((hardware)) long sort_and_sum(int* v, int n) {
  long s = 0;
  qsort(v, n, sizeof(int), cmp);
  for (int i = 0; i < n; i++) s = s * 3 + v[i];
  return s;
}

int main(void) {
  int v[] = {5, -3, 17, 0, 2, 99, -42, 8};
  printf("fib(15) = %d\n", fib(15));
  printf("is_even(17) = %d, is_even(10) = %d\n", is_even(17), is_even(10));
  printf("sort_and_sum = %ld\n", sort_and_sum(v, 8));
  for (int i = 0; i < 8; i++) printf("%d ", v[i]);
  printf("\n");
  return 0;
}
