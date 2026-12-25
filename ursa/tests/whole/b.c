#include <stdlib.h>
#include "shared.h"
struct local { double d; char c[24]; };
struct hidden { uint32_t v; struct node n; };
uint32_t table[4] = {2, 3, 5, 7};
static uint32_t count = 100;

__attribute((hardware)) static uint32_t twist(uint32_t x) { return x * 3 + shared; }

__attribute((hardware)) uint32_t sum_list(const struct node *l)
{ uint32_t s = 0; for (; l; l = l->next) s += twist(l->v); return s; }

__attribute((hardware)) uint32_t mix(box *b, const union word *w)
{ for (int i = 0; i < 4; i++) b->a[i] = rot(b->a[i] + w->b[i], i + 1) + table[i];
  return sum_list(b->n.next) + b->n.v; }

struct hidden *hidden_make(uint32_t x)
{ struct hidden *h = malloc(sizeof *h); h->v = x; h->n.next = 0; h->n.v = 1; return h; }
uint32_t hidden_get(const struct hidden *h) { return h->v + h->n.v; }
uint32_t b_local(void) { struct local l; l.d = 2.5; l.c[3] = 4; return sizeof l + l.c[3] + (int)l.d; }
uint32_t b_count(void) { return ++count; }
