#!/usr/bin/env python3
"""Runs of a unit's Cuttlesim model with random secrets and leftovers.

usage: sample.py PROG FUNC VALUE... [-n RUNS] [-result G]

PROG.kir and PROG.ursa are what ccomp -S writes.  There is a VALUE for each
parameter: a number (public), "s" (secret: random in each run), or "p" (the
address of a buffer of 64 words, random in each run).  All other registers are
random too.  Prints the number of different traces (status, state, address of a
posted store, in each cycle, up to 20000), and the least and the greatest
number of cycles.  A test of ursa-hwgen -constant-time, not a part of it; the
addresses of loads are not compared.

At an upcall, the operands are a part of the trace, and the results are random;
those of operations, and of calls of G, are a function of the operands, and so
is the successor.  After a call, all registers that the stub does not keep are
random, and the status is DONE, as if the call had used the unit.
"""
import os, re, subprocess, sys, tempfile

args = sys.argv[1:]
runs = 2000
if "-n" in args:
    i = args.index("-n"); runs = int(args[i + 1]); del args[i:i + 2]
public = []
if "-result" in args:
    i = args.index("-result"); public = [args[i + 1]]; del args[i:i + 2]
prog, fn, vals = args[0], args[1], args[2:]
prog = os.path.abspath(prog)
kir = open(prog + ".kir").read()
kir = next(d for d in kir.split("(design\n") if d.startswith(" (name %s)" % fn))
def field(f):
    m = re.search(r"^ \(%s([ \d]*)\)" % f, kir, re.M)
    return [int(x) for x in m.group(1).split()] if m else []
regs, params, bases = field("regs"), field("params"), field("bases")
assert len(vals) == len(params), "one value for each parameter"
sim = open(prog + ".ursa/ursa_sim.cpp").read()
ns = next(m for m in re.findall(r"namespace (ursa_\w+_ns) \{", sim) if m.startswith("ursa_" + "_".join(filter(None, fn.split("_"))) + "_"))
body = "\n".join("    u.set(%d, r());" % (16 + x) for x in regs)
bufs = 0
for x, v in zip(params, vals):
    if x not in regs or v == "s": continue
    if v == "p":
        body += "\n    for (auto& w : buf[%d]) w = r(); u.set(%d, (std::uint64_t) buf[%d]);" % (bufs, 16 + x, bufs); bufs += 1
    else: body += "\n    u.set(%d, %sull);" % (16 + x, v)
for b in bases:   # addresses of the frame or of globals: a table
    if b in regs:
        body += "\n    for (auto& w : buf[%d]) w = r(); u.set(%d, (std::uint64_t) buf[%d]);" % (bufs, 16 + b, bufs); bufs += 1
serve = ""
for n, kind, lists, g in re.findall(r'^ \(service (\d+) (\w+)((?: \([ \d]*\))+)(?: "([^"]*)")?\)$', kir, re.M):
    ops, data, saves, defs, succs = [[int(x) for x in l.split()] for l in re.findall(r"\(([ \d]*)\)", lists)]
    serve += "    case %s: {\n      std::uint64_t h = %s;\n" % (n, n)
    for r in ops: serve += "      h = (h ^ u.get(%d)) * 0x100000001B3ull; t.push_back(u.get(%d));\n" % (16 + r, 16 + r)
    if kind == "call":
        for r in regs:
            if r not in saves: serve += "      u.set(%d, r());\n" % (16 + r)
        serve += "      u.set(3, r()); u.set(1, 3);\n"
    for r in defs: serve += "      u.set(%d, %s);\n" % (16 + r, "h >> 60" if kind == "op" or g in public else "r() % 2 ? r() : 0")
    if succs: serve += "      { int s[] = {%s}; u.set(2, s[(h >> 40) %% %d]); u.set(0, 2); }\n      return true;\n" % (", ".join(map(str, succs)), len(succs))
    else: serve += "      return false;\n"
    serve += "    }\n"
src = """#include "ursa_sim.cpp"
#include <random>
#include <set>
#include <vector>
static std::uint64_t buf[%d][64];
static std::mt19937_64 r(1);
template <typename U> static bool serve(U& u, std::vector<std::uint64_t>& t) {
  switch (u.get(2)) {
%s    default: return false;
  }
}
int main() {
  std::set<std::vector<std::uint64_t>> traces;
  std::size_t lo = ~0ull, hi = 0;
  for (int k = 0; k < %d; k++) {
    static ursa_unit_stats st;
    %s::ext_st = &st;
    %s::unit_t u;
%s
    u.set(3, r()); u.set(2, 1); u.set(1, 3); u.set(0, 1);
    std::vector<std::uint64_t> t;
    std::size_t c = 0;
    for (int n = 0; n < 20000; n++) {
      c = n; bool store = u.get(1) == 0 && u.get(0) == 0;
      t.push_back(u.get(1) | u.get(2) << 2); if (store) t.push_back(u.get(3));
      if (n > 0 && u.get(0) == 0 && u.get(1) == 3) break;
      if (u.get(0) == 0 && u.get(1) == 2) { if (serve(u, t)) continue; else break; }
      if (!u.service_store()) u.step();
    }
    lo = std::min(lo, c); hi = std::max(hi, c); traces.insert(t);
  }
  std::printf("%%d runs, %%zu trace(s), %%zu to %%zu cycles\\n", %d, traces.size(), lo, hi);
}
""" % (max(bufs, 1), serve, runs, ns, ns, body, runs)
if "bool service_store" not in sim[sim.index("namespace " + ns):].split("static const char*")[0]:
    src = src.replace("if (!u.service_store()) u.step();", "u.step();")
with tempfile.TemporaryDirectory() as d:
    open(d + "/t.cpp", "w").write(src)
    subprocess.run(["g++", "-std=c++17", "-O1", "-w", "-DNEEDS_BOOST_MULTIPRECISION", "-I", prog + ".ursa", d + "/t.cpp", "-o", d + "/t"], check=True)
    subprocess.run([d + "/t"], check=True)
