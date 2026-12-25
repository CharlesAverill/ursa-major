#include <stdio.h>
void top(double *b);
int main(void)
{
  static double b[2] = {0.5, 0.25};
  top(b);
  printf("%a %a\n", b[0], b[1]);
  return 0;
}
