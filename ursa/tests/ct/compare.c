/* Comparison of two arrays of n bytes: it stops at the first difference. */
#include <stdint.h>
#include <stdio.h>

__attribute((hardware))
int compare(const uint8_t *a, const uint8_t *b, uint32_t n)
{
  for (uint32_t i = 0; i < n; i++)
    if (a[i] != b[i]) return 0;
  return 1;
}

int main(void)
{
  uint8_t a[4] = { 1, 2, 3, 4 }, b[4] = { 1, 2, 3, 5 };
  printf("%d %d\n", compare(a, b, 4), compare(a, b, 3));
  return 0;
}
