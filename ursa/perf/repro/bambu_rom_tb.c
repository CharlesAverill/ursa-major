#include <stdio.h>
void top(unsigned *w, int k);
int main(void)
{
  static unsigned w[60] = {0x01020304, 5, 6, 0x0c0d0e0f};
  top(w, 128);
  for (int i = 4; i < 8; i++) printf("%x ", w[i]);
  printf("\n");
  return 0;
}
