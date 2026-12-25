#include <stdint.h>
struct node { struct node *next; uint32_t v; };        /* recursive */
typedef struct { uint32_t a[4]; struct node n; } box;    /* no tag */
union word { uint32_t w; uint8_t b[4]; };
struct hidden;                                         /* complete in b.c only */
struct hidden *hidden_make(uint32_t x);
uint32_t hidden_get(const struct hidden *h);
uint32_t sum_list(const struct node *l);
uint32_t mix(box *b, const union word *w);
uint32_t apply(uint32_t (*f)(uint32_t), uint32_t x);
extern uint32_t shared, table[4];
static inline uint32_t rot(uint32_t x, int n) { return x << n | x >> (32 - n); }
