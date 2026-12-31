// The core's own buses; the memory answers in the next cycle, always
#include "VVexRiscv.h"
#include "verilated.h"
#include <cstdio>
#include <vector>
static std::vector<uint32_t> mem(1 << 18);
int main(int c, char **v) {
  FILE *f = fopen(v[1], "rb"); if (!f || !fread(mem.data(), 1, mem.size() * 4, f)) return 1;
  VVexRiscv t; t.reset = 1; t.clk = 0; t.iBus_cmd_ready = 1; t.dBus_cmd_ready = 1; t.eval();
  unsigned long cy = 0, mark = 0, chains = 0, calls = 0;
  for (; cy < 1000000000ul; cy++) {
    if (cy == 10) t.reset = 0;
    t.eval();
    bool i = t.iBus_cmd_valid && !t.reset, d = t.dBus_cmd_valid && !t.reset; uint32_t pc = t.iBus_cmd_payload_pc, a = t.dBus_cmd_payload_address, w = t.dBus_cmd_payload_data, m = t.dBus_cmd_payload_mask; bool wr = t.dBus_cmd_payload_wr;
    uint32_t ins = mem[pc >> 2 & 0x3FFFF], dat = mem[a >> 2 & 0x3FFFF];
    if (d && wr) {
      if (a >> 28 == 0xF) { if (a & 4) { printf("result %u, %lu cycles, of these %lu in %lu chains (%lu a hash); the rest %lu\n", w, cy - 10, chains, calls, chains / 3060, cy - 10 - chains); return 0; }
        if (w == 1) { mark = cy; calls++; } else chains += cy - mark; }
      else for (int k = 0; k < 4; k++) if (m >> k & 1) { uint32_t q = 0xFFu << 8 * k; uint32_t &x = mem[a >> 2 & 0x3FFFF]; x = (x & ~q) | (w & q); } }
    t.clk = 1; t.eval();
    t.iBus_rsp_valid = i; t.iBus_rsp_payload_inst = ins; t.dBus_rsp_ready = d && !wr; t.dBus_rsp_data = dat; t.clk = 0; t.eval();
  }
  puts("no end"); return 1; }
