// The memory of sys.v, for the CPU's code and data and for the unit: L cycles to an answer, then one word a cycle in a burst.
//   Vsys IMAGE L TOHOST(hex) [FILE]     FILE: gets all of the memory at the end
#include "Vsys.h"
#include "verilated.h"
#include <cstdio>
#include <cstdlib>
#include <vector>
static std::vector<uint64_t> mem(1 << 17);   // 1 MB at 0x80000000
static uint64_t &at(uint64_t word) { return mem[word & 0x1FFFF]; }
static void put(uint64_t word, uint64_t d, unsigned s) { for (int i = 0; i < 8; i++) if (s >> i & 1) { uint64_t m = 0xFFull << 8 * i; at(word) = (at(word) & ~m) | (d & m); } }
int main(int argc, char **v) {
  FILE *f = fopen(v[1], "rb"); if (!f || !fread(mem.data(), 1, mem.size() * 8, f)) return 1;
  int L = atoi(v[2]); uint64_t tohost = strtoull(v[3], 0, 16) >> 3 & 0x1FFFF;
  Vsys t; t.clk = 0; t.reset = 1; t.eval(); unsigned long cy = 0, rd = 0, wr = 0, ur = 0, uw = 0, dr = 0, dw = 0, ifw = 0; int ic = 0, dc = 0, rc = 0, bc = 0; bool rp = false, aw = false, w = false, bp = false; uint64_t ra = 0, wa = 0, wdt = 0; unsigned ws = 0;
  for (; cy < 4000000000ul; cy++) {
    if (cy == 20) t.reset = 0;
    t.eval();
    bool ia = false, da = false; // the CPU's buses
    if (t.i_req) { if (ic >= L) { ia = true; t.i_dat = at(t.i_adr); } else ic++; }
    if (t.d_req) { if (dc >= L) { da = true; t.d_rdat = at(t.d_adr); } else dc++; }
    t.i_ack = ia; t.d_ack = da;
    // the unit's: one read and one write at a time
    t.m_arready = !rp; t.m_rvalid = rp && rc >= L; if (t.m_rvalid) t.m_rdata = at(ra); t.m_awready = !aw; t.m_wready = !w; t.m_bvalid = bp && bc >= L; t.eval();
    if (t.io_rd) rd++; if (t.io_wr) wr++;
    if (ia) { ifw++; if (t.i_cti != 2) ic = 0; }
    if (da) { if (t.d_we) { dw++; put(t.d_adr, t.d_wdat, t.d_sel); if ((t.d_adr & 0x1FFFF) == tohost && t.d_wdat) {
        printf("result %lu, %lu cycles; the driver's reads %lu, writes %lu; the unit's loads %lu, stores %lu; the CPU's loads %lu, stores %lu, words fetched %lu\n", (unsigned long)(t.d_wdat >> 1), cy - 20, rd, wr, ur, uw, dr, dw, ifw);
        if (argc > 4) { FILE *o = fopen(v[4], "wb"); fwrite(mem.data(), 8, mem.size(), o); fclose(o); } return 0; } } else dr++;
      if (t.d_cti != 2) dc = 0; }
    if (rp) { if (t.m_rvalid && t.m_rready) rp = false; else rc++; } else if (t.m_arvalid) { rp = true; ra = t.m_araddr >> 3; rc = 1; ur++; }
    if (bp) { if (t.m_bvalid && t.m_bready) { bp = aw = w = false; } else bc++; }
    else { if (!aw && t.m_awvalid) { aw = true; wa = t.m_awaddr >> 3; } if (!w && t.m_wvalid) { w = true; wdt = t.m_wdata; ws = t.m_wstrb; } if (aw && w) { put(wa, wdt, ws); bp = true; bc = 1; uw++; } }
    t.clk = 1; t.eval(); t.clk = 0; t.eval();
  }
  puts("no end"); return 1; }
