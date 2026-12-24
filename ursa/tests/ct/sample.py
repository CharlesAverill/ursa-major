#!/usr/bin/env python3
"""Runs of a unit's Cuttlesim model with random secrets and leftovers.

usage: sample.py PROG FUNC VALUE... [-n RUNS]

PROG.kir and PROG.ursa are what ccomp -S writes.  There is a VALUE for each
parameter: a number (public), "s" (secret: random in each run), or "p" (the
address of a buffer of 64 words, random in each run).  All other registers are
random too.  Prints the number of different traces (status, state, address of a
posted store, in each cycle, up to 20000), and the least and the greatest
number of cycles.  A test of ursa-hwgen -constant-time, not a part of it; the
addresses of loads are not compared.
"""
import os, re, subprocess, sys, tempfile

args = sys.argv[1:]
runs = 2000
if "-n" in args:
    i = args.index("-n"); runs = int(args[i + 1]); del args[i:i + 2]
prog, fn, vals = args[0], args[1], args[2:]
prog = os.path.abspath(prog)
kir = open(prog + ".kir").read()
kir = next(d for d in kir.split("(design\n") if d.startswith(" (name %s)" % fn))
field = lambda f: [int(x) for x in re.search(r"^ \(%s([ \d]*)\)" % f, kir, re.M).group(1).split()]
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
src = """#include "ursa_sim.cpp"
#include <random>
#include <set>
#include <vector>
static std::uint64_t buf[%d][64];
int main() {
  std::mt19937_64 r(1);
  std::set<std::vector<std::uint64_t>> traces;
  std::size_t lo = ~0ull, hi = 0;
  for (int k = 0; k < %d; k++) {
    static ursa_unit_stats st;
    %s::ext_st = &st;
    %s::unit_t u;
%s
    u.set(3, r()); u.set(2, 1); u.set(1, 3); u.set(0, 1);
    std::vector<std::uint64_t> t;
    for (int n = 0; n < 20000; n++) {
      bool store = u.get(1) == 0 && u.get(0) == 0;
      t.push_back(u.get(1) | u.get(2) << 2); if (store) t.push_back(u.get(3));
      if (n > 0 && (u.get(1) == 3 || u.get(1) == 2)) break;
      if (!u.service_store()) u.step();
    }
    lo = std::min(lo, t.size()); hi = std::max(hi, t.size()); traces.insert(t);
  }
  std::printf("%%d runs, %%zu trace(s), %%zu to %%zu cycles\\n", %d, traces.size(), lo - 1, hi - 1);
}
""" % (max(bufs, 1), runs, ns, ns, body, runs)
if "bool service_store" not in sim[sim.index("namespace " + ns):].split("static const char*")[0]:
    src = src.replace("if (!u.service_store()) u.step();", "u.step();")
with tempfile.TemporaryDirectory() as d:
    open(d + "/t.cpp", "w").write(src)
    subprocess.run(["g++", "-std=c++17", "-O1", "-w", "-DNEEDS_BOOST_MULTIPRECISION", "-I", prog + ".ursa", d + "/t.cpp", "-o", d + "/t"], check=True)
    subprocess.run([d + "/t"], check=True)
