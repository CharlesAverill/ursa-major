#include <stdio.h>
#include <string.h>
int table[16];
struct point { int x, y; long long z; };
__attribute((hardware))
void fill(int *a, int n, int k) { for (int i = 0; i < n; i++) a[i] = i * k - 3; }
__attribute((hardware))
long long dot(const int *a, const int *b, int n) { long long s = 0; for (int i = 0; i < n; i++) s += (long long)a[i] * b[i]; return s; }
__attribute((hardware))
int local_array(int n) { int buf[8]; for (int i = 0; i < 8; i++) buf[i] = i * n; int s = 0; for (int i = 7; i >= 0; i--) s = s * 3 + buf[i]; return s; }
__attribute((hardware))
void move(struct point *p, int dx) { p->x += dx; p->y -= dx; p->z = (long long)p->x * p->y; }
__attribute((hardware))
unsigned char checksum(const char *s) { unsigned char c = 0; while (*s) c = (unsigned char)(c * 31 + *s++); return c; }
int main(void) {
  int other[16];
  fill(table, 16, 7); fill(other, 16, -2);
  printf("%lld\n", dot(table, other, 16));
  printf("%d\n", local_array(5));
  struct point p = {1, 2, 0}; move(&p, 10); printf("%d %d %lld\n", p.x, p.y, p.z);
  printf("%u\n", checksum("hello, hardware"));
  return 0;
}
