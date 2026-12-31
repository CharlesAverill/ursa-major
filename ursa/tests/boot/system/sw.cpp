// The memory of sw.v.   Vsw IMAGE L
#include "Vsw.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <vector>
static std::vector<uint64_t> mem(1 << 17);
static uint64_t &at(uint64_t word) { return mem[word & 0x1FFFF]; }
int main(int, char **v) {
  FILE *f = fopen(v[1], "rb"); if (!f || !fread(mem.data(), 1, mem.size() * 8, f)) return 1;
  int L = atoi(v[2]); Vsw t; t.clk = 0; t.reset = 1; t.eval(); unsigned long cy = 0, r = 0, w = 0, n = 0; int ic = 0, dc = 0;
  for (; cy < 4000000000ul; cy++) {
    if (cy == 20) t.reset = 0;
    t.eval(); if (t.fin && !t.reset) { printf("result %lu, %lu cycles; words read %lu, written %lu, fetched %lu\n", (unsigned long)t.fin_val, cy - 20, r, w, n); return 0; }
    bool ia = false, da = false;
    if (t.i_req) { if (ic >= L) { ia = true; t.i_dat = at(t.i_adr); } else ic++; }
    if (t.d_req) { if (dc >= L) { da = true; t.d_rdat = at(t.d_adr); } else dc++; }
    t.i_ack = ia; t.d_ack = da; t.eval();
    if (ia) { n++; if (t.i_cti != 2) ic = 0; }
    if (da) { if (t.d_we) { w++; for (int i = 0; i < 8; i++) if (t.d_sel >> i & 1) { uint64_t m = 0xFFull << 8 * i; at(t.d_adr) = (at(t.d_adr) & ~m) | (t.d_wdat & m); } } else r++; if (t.d_cti != 2) dc = 0; }
    t.clk = 1; t.eval(); t.clk = 0; t.eval(); }
  puts("no end"); return 1; }
