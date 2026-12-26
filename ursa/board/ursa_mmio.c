/* Ursa Major: the MMIO functions of a program on a board (HWStub.v), for a CPU
   that sees the registers of its units (hwgen/board.ml) at an address.  It
   takes the place of the simulator's ursa_sim.cpp.  Compile it with gcc or clang.

   The program says where each unit is:

     struct ursa_unit ursa_units[] = { { ID, base }, ..., { 0, 0 } };

   ID is the unit's number (ursa-hwgen prints it).  Under Linux the base
   is what mmap of the UIO device gives, set before the first call.

   With -DURSA_POLL, for the wrappers of ursa-hwgen -poll: the read of the
   status is a loop, until the unit has stopped or stored.  The program sees
   one call; the CPU makes short reads, and can take interrupts between them
   (docs/polling.md).

   Trusted, and not run on a board yet. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "ursa_barriers.h"

struct ursa_unit { int id; volatile uint64_t *base; };
extern struct ursa_unit ursa_units[];

enum { CMD = 0, STATUS = 1 };   /* KIR.kreg_index */
enum { BUSY = 1 };              /* KIR.st_busy */

static volatile uint64_t *reg(int unit, int idx)
{
  for (struct ursa_unit *u = ursa_units; u->base; u++)
    if (u->id == unit) return u->base + idx;
  abort();
}

static uint64_t get(int unit, int idx)
{
  volatile uint64_t *r = reg(unit, idx);
  __asm__ volatile(URSA_BEFORE_READ ::: "memory");
  uint64_t v = *r;
#ifdef URSA_POLL
  if (idx == STATUS) while (v == BUSY) v = *r;
#endif
  if (idx == STATUS) __asm__ volatile(URSA_AFTER_STATUS ::: "memory");
  return v;
}

static void put(int unit, int idx, uint64_t v)
{
  volatile uint64_t *r = reg(unit, idx);
  __asm__ volatile(URSA_BEFORE_COMMAND ::: "memory");
  *r = v;
}

int __ursa_mmio_read_i32(int u, int i) { return (int) (uint32_t) get(u, i); }
long long __ursa_mmio_read_i64(int u, int i) { return (long long) get(u, i); }
float __ursa_mmio_read_f32(int u, int i) { uint32_t b = (uint32_t) get(u, i); float f; memcpy(&f, &b, 4); return f; }
double __ursa_mmio_read_f64(int u, int i) { uint64_t b = get(u, i); double f; memcpy(&f, &b, 8); return f; }
void __ursa_mmio_write_i32(int u, int i, int v) { put(u, i, (uint32_t) v); }
void __ursa_mmio_write_i64(int u, int i, long long v) { put(u, i, (uint64_t) v); }
void __ursa_mmio_write_f32(int u, int i, float v) { uint32_t b; memcpy(&b, &v, 4); put(u, i, b); }
void __ursa_mmio_write_f64(int u, int i, double v) { uint64_t b; memcpy(&b, &v, 8); put(u, i, b); }
