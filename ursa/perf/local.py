#!/usr/bin/env python3
"""Small data inside the unit: does unchanged code pay then?
(docs/local-memory.md, "Measured before proving")

  local.py select [-j N]    setting A on every function of §10 with 1,000
                            instructions per call: which fit the rule
  local.py run    [-j N]    the six settings on the selected functions
  local.py luts   [-j N]    LUTs of the best unit before and after
  local.py pnr              place and route what comes within a factor of 2
  local.py extra  [-j N]    what needs a change of the source, or more than flags
  local.py report           the tables, as Markdown

It uses share.py's measurement (§10.1) and its estimate.  Environment: as for
share.py; OSS_CAD for luts and pnr.  Results: --out; what is computed is kept
in --work, so a killed run continues.
"""

import argparse
import collections
import concurrent.futures as cf
import glob
import json
import os
import re
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fallback as fb                                                # noqa: E402
import share as sh                                                   # noqa: E402
import unchanged as un                                               # noqa: E402

ALL = fb.SETTINGS["inline"] + ["-fhw-inline-size=5000", "-fhw-load-ports=1", "-fhw-sched", "-fhw-simp", "-fhw-cut-loops"]
NEW = ["-fhw-tables=4096", "-fhw-frame-regs=128"]
BASE = {"A": ["-fhw-chain=12"], "B": ["-fhw-chain=12", "-fhw-unroll=1000"], "C": ["-fhw-chain=24", "-fhw-unroll=4000"]}
SETTINGS = {k: ALL + v for k, v in BASE.items()}
SETTINGS.update({k + "+": ALL + v + NEW for k, v in BASE.items()})
sh.SETTINGS.update(SETTINGS)
_must = sh.must


def must(cmd, cwd, env=None, timeout=1200):
    """share.must; the C++ model of a large unit is compiled without
    optimization when that takes too long (its cycles are the same)."""
    if cmd[0] == "g++" and "-O1" in cmd:
        try:
            return _must(cmd, cwd, env, 150)
        except RuntimeError as e:
            if "timeout" not in str(e)[:40]:
                raise
            cmd = ["-O0" if x == "-O1" else x for x in cmd]
    return _must(cmd, cwd, env, timeout)


sh.must = must
OLD = os.path.join(HERE, "results", "share-2026-12-24.json")
FLOW = re.search(r'^FLOW = """(.*?)"""', open(os.path.join(HERE, "..", "..", "comparison", "polybench.py")).read(), re.M | re.S).group(1).replace("\\\n", "")
SEEDS, PNR_LIMIT = (1, 9, 5), 1500


def key(f):
    return "|".join((f["program"], f["file"], f["function"]))


def measured():
    """The functions of §10 that are called and have 1,000 instructions per call."""
    fs = json.load(open(OLD))["functions"]
    out = []
    for f in fs:
        x = next((f[s] for s in ("inline", "fast", "default") if f.get(s, {}).get("status") == "ok"), None)
        if x and x["W"] / x["calls"] >= 1000:
            out.append(f)
    return out


def compile_unit(f, flags, w, verilog=False, env=None):
    """ccomp -S on the function's file; the .kir, and what it says on stderr."""
    p = un.program(f)
    src = next(s for s in fb.fuzz.sources(p) if os.path.relpath(s, fb.corpus.CORPORA) == f["file"])
    shutil.rmtree(w, ignore_errors=True)
    os.makedirs(w)
    cmd = fb.fuzz.ccomp_cmd(p, ["-fhardware-functions=" + f["function"]] + ([] if verilog else ["-fno-hardware-verilog"]) + flags) + ["-S", src, "-o", "f.s"]
    rc, o, e = fb.sh(cmd, w, 1200, dict(os.environ, **(env or {})))
    return rc, o + e


def shape(f, work):
    """After inlining, before unrolling: has the unit a loop, or a table?"""
    w = os.path.join(work, "tmp", "shape-" + re.sub(r"\W", "_", key(f)))
    rc, e = compile_unit(f, SETTINGS["A+"], w, env={"URSA_HWGEN": "/bin/true", "URSA_LOCAL_DEBUG": "1", "URSA_DUMP_RTL": "1"})
    r = {"rc": rc, "why": sorted(set(x[len("hw-local: "):] for x in e.splitlines() if x.startswith("hw-local: " + f["function"] + ":")))}
    rtl = glob.glob(os.path.join(w, "*.rtl"))
    if rtl:
        # PrintRTL: nodes in decreasing order, "n: ... goto m"
        t = open(rtl[0]).read()
        r["loop"] = has_loop(t)
        r["table"] = any("lookups" in x and not x.split(": ")[1].startswith("0 ") for x in r["why"])
    shutil.rmtree(w, ignore_errors=True)
    return r


def has_loop(t):
    succ = {}
    order = [int(m.group(1)) for m in re.finditer(r"^\s*(\d+):", t, re.M)]
    for i, m in enumerate(re.finditer(r"^\s*(\d+):(.*?)(?=^\s*\d+:|\Z)", t, re.M | re.S)):
        s = [int(x) for x in re.findall(r"goto (\d+)", m.group(2))]
        nxt = order[i + 1] if i + 1 < len(order) else None
        if ("if (" in m.group(2) and len(s) < 2 or not s) and nxt is not None and "return" not in m.group(2):
            s.append(nxt)
        s += [int(x) for x in re.findall(r"case \d+: goto (\d+)", m.group(2))]
        succ[int(m.group(1))] = s
    state = {}
    for root in succ:
        stack = [(root, iter(succ[root]))] if root not in state else []
        if stack:
            state[root] = 1
        while stack:
            n, it = stack[-1]
            for x in it:
                if state.get(x) == 1:
                    return True
                if x in succ and x not in state:
                    state[x] = 1
                    stack.append((x, iter(succ[x])))
                    break
            else:
                state[n] = 2
                stack.pop()
    return False


def pool(j, fn, jobs):
    t0, n = time.time(), [0]

    def one(x):
        try:
            r = fn(x)
        except Exception as e:                                       # noqa: BLE001 - counted as a failure
            r = {"status": "failed", "why": repr(e)[:300]}
        n[0] += 1
        if n[0] % 20 == 0:
            print(f"  {n[0]}/{len(jobs)} {time.time() - t0:.0f} s", flush=True)
        return r
    with cf.ThreadPoolExecutor(j) as p:
        return list(p.map(one, jobs))


def load(path):
    return json.load(open(path)) if os.path.exists(path) else {"format": "ursa-local-1", "settings": SETTINGS, "functions": []}


def save(path, d):
    fs = d.pop("functions")
    text = json.dumps({**d, "functions": ["@"]}).replace('["@"]', "[\n" + ",\n".join(json.dumps(x) for x in fs) + "\n]")
    open(path, "w").write(re.sub(r"/(?:home|tmp)/[^\s\"\\\\:]*/", "", text) + "\n")
    d["functions"] = fs


def only(args, fs):
    return [f for f in fs if not args.only or any(o in key(f) for o in args.only.split(","))]


def calls_left(f, flags, w):
    """What the unit still asks the CPU for: the callees, other kinds of work."""
    rc, e = compile_unit(f, flags, w, env={"URSA_HWGEN": "/bin/true"})
    kir = glob.glob(os.path.join(w, "*.kir"))
    if rc != 0 or not kir:
        return None
    t = open(kir[0]).read()
    r = {m.group(2) or m.group(1) for m in re.finditer(r'^ \(service \d+ (\w+)[^"\n]*(?:"([^"]*)")?', t, re.M)}
    shutil.rmtree(w, ignore_errors=True)
    return sorted(r)


def cmd_select(args):
    b, d = sh.Bench(args.work), load(args.out)
    fs = only(args, measured())
    print(len(fs), "functions with 1,000 instructions per call", flush=True)

    # Setting A inlines more than `inline` did.  Where that leaves the same
    # callees to the CPU, the share is that of 10.2: such functions below 90%
    # are not run again.
    def one(f):
        old = f.get("inline", {})
        if old.get("status") == "ok" and sh.share(old) < .9:
            w = os.path.join(args.work, "tmp", "left-" + re.sub(r"\W", "_", key(f)))
            x, y = calls_left(f, fb.SETTINGS["inline"], w), calls_left(f, SETTINGS["A"], w)
            if x is not None and x == y:
                return {"status": "as in 10.2", "share": round(sh.share(old), 4)}
        return b.one(f, "A")
    xs = pool(args.j, one, fs)
    rows = []
    for f, x in zip(fs, xs):
        rows.append({k: f[k] for k in ("program", "domain", "file", "function")} | {"a53": f.get("a53"), "A": x,
                    "old": max((sh.share(f[s]), s) for s in ("inline", "tuned") if f.get(s, {}).get("status") == "ok") if any(
                        f.get(s, {}).get("status") == "ok" for s in ("inline", "tuned")) else None})
    good = [r for r in rows if r["A"]["status"] == "ok" and sh.share(r["A"]) >= .9]
    for r, s in zip(good, pool(args.j, lambda r: shape(r, args.work), good)):
        r["shape"] = s
        r["selected"] = bool(s.get("loop") or s.get("table"))
    d["functions"] = rows
    save(args.out, d)
    print("A:", collections.Counter(r["A"]["status"] for r in rows), "share >= 90%:", len(good), "selected:",
          collections.Counter(r["domain"] for r in good if r["selected"]))


def cmd_run(args):
    b, d = sh.Bench(args.work), load(args.out)
    fs = only(args, [r for r in d["functions"] if r.get("selected")])
    jobs = [(r, s) for s in args.settings.split(",") for r in fs]
    for (r, s), x in zip(jobs, pool(args.j, lambda j: b.one(*j), jobs)):
        r[s] = x
    save(args.out, d)
    for s in args.settings.split(","):
        print(s, collections.Counter(r[s]["status"] for r in fs))


def speed(r, s, lat, mhz=sh.MHZ):
    """Software's time over the unit's; None if it was not measured."""
    if r.get(s, {}).get("status") != "ok" or (r.get("a53") or {}).get("status") != "ok":
        return None
    a, h = sh.times(r, s, lat, mhz)
    return a / h


def best(r, new, lat=2):
    """The best setting without or with the new flags: speedup, setting."""
    q = [(speed(r, s, lat), s) for s in SETTINGS if s.endswith("+") == new and speed(r, s, lat) is not None]
    return max(q) if q else None


def synth(f, flags, w, limit):
    """Verilog, Yosys (the flow of comparison/polybench.py) and nextpnr's packer."""
    oss = os.path.join(os.environ["OSS_CAD"], "bin")
    rc, e = compile_unit(f, flags, w, verilog=True)
    top = glob.glob(os.path.join(w, "*.ursa", "*_top.v"))
    if rc != 0 or not top:
        return {"status": "no Verilog", "why": "timeout" if rc == "timeout" else e[-200:]}
    mod = os.path.basename(top[0])[:-2]
    js = os.path.join(w, "syn.json")
    open(os.path.join(w, "syn.ys"), "w").write(FLOW.format(v=top[0], top=mod, js=js))
    t = time.time()
    rc, o, e = fb.sh([os.path.join(oss, "yosys"), "-q", "syn.ys"], w, limit, mem_gb=8)
    if rc != 0:
        return {"status": "synthesis " + ("timeout" if rc == "timeout" else "failed"), "why": (o + e)[-200:]}
    rc, o, e = fb.sh([os.path.join(oss, "nextpnr-ecp5"), "--85k", "--package", "CABGA381", "--out-of-context", "--json", js, "--pack-only"], w, 600)

    def num(k):
        m = re.search(k + r":\s+(\d+)", o + e)
        return int(m.group(1)) if m else None
    return {"status": "ok", "luts": num("Total LUT4s"), "ffs": num("Total DFFs"), "dsps": num("MULT18X18D"), "seconds": round(time.time() - t)}


def cmd_luts(args):
    d = load(args.out)
    fs = [r for r in only(args, d["functions"]) if r.get("selected") and best(r, True)]
    fs.sort(key=lambda r: -best(r, True)[0])
    jobs = [(r, new) for r in fs[:args.top] for new in (True, False) if best(r, new)]
    c = fb.Cache(os.path.join(args.work, "luts.jsonl"))

    def one(j):
        r, new = j
        s = best(r, new)[1]
        w = os.path.join(args.work, "tmp", "syn-" + re.sub(r"\W", "_", key(r)) + s.replace("+", "p"))

        def go():
            x = synth(r, SETTINGS[s], w, 1200)
            shutil.rmtree(w, ignore_errors=True)
            return {"setting": s, **x}
        return c.get(key(r) + "|" + s, go)
    for (r, new), x in zip(jobs, pool(args.j, one, jobs)):
        r["luts_after" if new else "luts_before"] = x
    save(args.out, d)


def cmd_pnr(args):
    """What is within a factor of 2 at L = 2: every seed, its clock."""
    d = load(args.out)
    oss = os.path.join(os.environ["OSS_CAD"], "bin")
    fs = [r for r in only(args, d["functions"]) if r.get("selected") and best(r, True) and best(r, True)[0] >= args.near]
    c = fb.Cache(os.path.join(args.work, "pnr.jsonl"))
    for r in sorted(fs, key=lambda r: -best(r, True)[0]):
        r["pnr"] = {}
        for s in [s for s in SETTINGS if s.endswith("+") and (speed(r, s, 2) or 0) >= args.near]:
            w = os.path.join(args.work, "tmp", "pnr-" + re.sub(r"\W", "_", key(r)) + s.replace("+", "p"))

            def go():
                x = synth(r, SETTINGS[s], w, 3600)
                x["seeds"] = {}
                for seed in SEEDS if x["status"] == "ok" else ():
                    rc, o, e = fb.sh([os.path.join(oss, "nextpnr-ecp5"), "--85k", "--package", "CABGA381", "--out-of-context", "--json",
                                      "syn.json", "--router", "router2", "--freq", "100", "--timing-allow-fail", "--router2-alt-weights",
                                      "--seed", str(seed)], w, PNR_LIMIT)
                    m = re.findall(r"Max frequency for clock '[^']*': ([\d.]+) MHz", o + e)
                    x["seeds"][seed] = float(m[-1]) if rc == 0 and m else f"no route ({'limit' if rc == 'timeout' else rc})"
                shutil.rmtree(w, ignore_errors=True)
                return x
            r["pnr"][s] = c.get(key(r) + "|" + s, go)
            print(key(r), s, json.dumps(r["pnr"][s]), flush=True)
    save(args.out, d)


# What needs more than flags, reported apart: the file that is put before the
# source, or a patch; and other settings.
EXTRA = [("libc.h", None, [("crypto/aes", "aes_encrypt_cbc"), ("crypto/aes", "aes_encrypt_cbc_mac"), ("crypto/tiny-aes", "AES_CTR_xcrypt_buffer"),
                           ("crypto/tiny-aes", "AES_CBC_decrypt_buffer"), ("compcert/sha3", "keccak"), ("crypto/blowfish", "blowfish_key_setup")], []),
         (None, "aes-bench.patch", [("compcert/aes", "do_bench")], []),
         (None, "monocypher-volatile.patch", [("crypto/monocypher", "crypto_x25519")], ["-fhw-inline-size=20000", "-fhw-frame-regs=512"])]


def cmd_extra(args):
    b, d = sh.Bench(args.work), load(args.out)
    old = {(f["program"], f["function"]): f for f in json.load(open(OLD))["functions"]}
    c, jobs = fb.Cache(os.path.join(args.work, "extra.jsonl")), []
    for head, patch, fs, more in EXTRA:
        for k in fs:
            f = old[k]
            if not only(args, [f]):
                continue
            p, srcs, o, ref = b.software(f)
            if f["file"] + "|" + f["function"] not in ref["functions"]:
                ref = b.software(f, False)[3]
            src = next(s for s in srcs if os.path.relpath(s, fb.corpus.CORPORA) == f["file"])
            w = os.path.join(args.work, "extra", re.sub(r"\W", "_", key(f)))
            os.makedirs(w, exist_ok=True)
            new = os.path.join(w, os.path.basename(src))
            if head:
                open(new, "w").write(f'#include "{os.path.join(HERE, "local", head)}"\n#include "{src}"\n')
            else:
                shutil.copy(src, new)
                sh.must(["patch", "-s", new, os.path.join(HERE, "local", patch)], w)
            jobs += [(f, s, head or patch, new, more, (p, srcs, o, ref)) for s in args.settings.split(",")]

    def one(j):
        f, s, what, new, more, soft = j
        return c.get("|".join((key(f), what, s)), lambda: b.hardware(f, what + s, *soft, (new, SETTINGS[s] + more)))
    for (f, s, what, *_), x in zip(jobs, pool(args.j, one, jobs)):
        d.setdefault("extra", {}).setdefault(key(f) + "|" + what, {})[s] = x
        if x["status"] == "ok":
            r = {**f, s: x}
            print(key(f), what, s, "share %.2f" % sh.share(x), *(f"{k} {x[k] / x['calls']:,.0f}" for k in ("cycles", "loads", "stores", "bus")),
                  "speedup", *(f"{speed(r, s, lat) or 0:.3f}" for lat in (2, 10, 20)), flush=True)
        else:
            print(key(f), what, s, x["status"], x.get("why", "")[:200], flush=True)
    save(args.out, d)


def per_call(x, k):
    return x[k] / x["calls"]


def cmd_report(args):
    import statistics
    d = load(args.out)
    fs = [r for r in d["functions"] if r.get("selected")]
    print(len(d["functions"]), "functions with 1,000 instructions per call; setting A:", dict(collections.Counter(r["A"]["status"] for r in d["functions"])))
    print("share >= 90%:", sum(r["A"]["status"] == "ok" and sh.share(r["A"]) >= .9 for r in d["functions"]), "selected:", len(fs))
    fb.table(["setting", "status"], [[s, dict(collections.Counter(r.get(s, {}).get("status") for r in fs))] for s in SETTINGS])
    ok = [r for r in fs if best(r, True) and best(r, False)]
    for name, g in (("crypto", [r for r in ok if r["domain"] == "crypto"]), ("all", ok)):
        rows = []
        for new in (False, True):
            for lat in (2, 10, 20):
                q = [best(r, new, lat)[0] for r in g]
                rows.append(["after" if new else "before", lat, len(q), sum(x > 1 for x in q), sum(x > .5 for x in q), sum(x > .1 for x in q),
                             f"{max(q):.3f}", f"{statistics.median(q):.4f}"])
        print("##", name)
        fb.table(["", "L", "functions", "faster than software", "> 0.5", "> 0.1", "best", "median"], rows)
        acc = [(sum(per_call(r[best(r, new)[1]], k) for k in ("loads", "stores")) for new in (False, True)) for r in g]
        acc = [(a, b) for a, b in acc]
        print("loads and stores: fewer in", sum(b < .99 * a for a, b in acc), "of", len(acc), "; none left:", sum(b == 0 < a for a, b in acc),
              "; at most half left:", sum(b <= .5 * a and a > 0 for a, b in acc), "; geometric mean of cycles after/before:",
              f"{statistics.geometric_mean([per_call(r[best(r, True)[1]], 'cycles') / per_call(r[best(r, False)[1]], 'cycles') for r in g]):.3f}")
        # an ideal platform: a free bus, memory and stub
        q = sorted(((r["a53"]["work"] / r["a53"]["calls"] / 2 / sh.CPU / ((x["cycles"] / sh.MHZ + x["callees"] / 2 / sh.CPU) / x["calls"]), key(r), s)
                    for r in g for s in SETTINGS if s.endswith("+") and r[s]["status"] == "ok" for x in [r[s]]), reverse=True)
        print("free bus, memory and stub:", len({k for v, k, _ in q if v > 1}), "faster; best", [(round(v, 2), k.split("|")[-1], s) for v, k, s in q[:4]], "\n")
    rows = []
    for r in sorted(ok, key=lambda r: -best(r, True)[0])[:args.top if args.top < 1000 else 10]:
        (v0, s0), (v1, s1) = best(r, False), best(r, True)
        a, b = r[s0], r[s1]
        sw, hw = sh.times(r, s1, 2)
        l0, l1 = r.get("luts_before", {}), r.get("luts_after", {})
        rows.append([r["program"], "`" + r["function"] + "`", f"{s0} → {s1}"]
                    + [f"{per_call(a, k):,.0f} → {per_call(b, k):,.0f}" for k in ("cycles", "loads", "stores")]
                    + [f"{l0.get('luts') or l0.get('status')} → {l1.get('luts') or l1.get('status')}", f"{sw:.2f}", f"{hw:.2f}",
                       f"{v0:.3f} → {v1:.3f}", f"{best(r, True, 10)[0]:.3f}", f"{best(r, True, 20)[0]:.3f}"])
    fb.table(["program", "function", "setting", "cycles", "loads", "stores", "LUTs", "software, µs", "unit, µs", "speedup, L=2", "L=10", "L=20"], rows)
    # what stops them, one cost at a time, in the best setting after
    def parts(r):
        x = r[best(r, True)[1]]
        n = x["calls"]
        return {"logic": x["cycles"] / sh.MHZ / n, "memory": (x["loads"] + x["stores"]) * 8 / sh.MHZ / n, "bus": sh.BUS_US * (x["bus"] + x["stores"]) / n,
                "CPU": (x["callees"] + x["stub"]) / 2 / sh.CPU / n}
    stop = collections.Counter()
    for r in ok:
        sw, q = sh.times(r, best(r, True)[1], 2)[0], parts(r)
        for k, v in q.items():
            stop[k] += v >= sw
        stop["memory and bus"] += q["memory"] + q["bus"] >= sw
    print("one cost alone takes longer than software:", dict(stop), "of", len(ok))
    print("of the ten best, in µs:")
    fb.table(["function", "software", "logic", "memory", "bus", "CPU"], [["`" + r["function"] + "`", f"{sh.times(r, best(r, True)[1], 2)[0]:.2f}"]
             + [f"{v:.2f}" for v in parts(r).values()] for r in sorted(ok, key=lambda r: -best(r, True)[0])[:10]])
    why = collections.Counter()
    for r in fs:
        t = " ".join(r["shape"]["why"])
        m = re.search(r"the frame \(\d+ bytes\) stays in memory: (.*?)(?: hw-local|$| " + re.escape(r["function"]) + ":)", t)
        why["no frame" if not m and "registers of" not in t and "stay in memory" not in t else re.sub(r" at \d+", "", m.group(1)) if m
            else "all of it in registers" if "stay in memory" not in t else "a part stays: too large, or mixed"] += 1
    print("the frame:", why.most_common())
    g = [(r["luts_before"]["luts"], r["luts_after"]["luts"]) for r in ok if all(r.get(k, {}).get("luts") for k in ("luts_before", "luts_after"))]
    if g:
        print(f"LUTs after/before: {len(g)} pairs, geometric mean {statistics.geometric_mean([b / a for a, b in g]):.2f}, "
              f"worst {max(b / a for a, b in g):.2f}; no figure after: {collections.Counter(r['luts_after']['status'] for r in ok if 'luts_after' in r)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["select", "run", "luts", "pnr", "report", "extra", "try"])
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--work", default="/tmp/ursa-local")
    ap.add_argument("--settings", default=",".join(SETTINGS))
    ap.add_argument("--top", type=int, default=1000)
    ap.add_argument("--near", type=float, default=0.5, help="pnr: the speedup at 71 MHz from which on a unit is routed")
    ap.add_argument("--only", default="", help="substrings of program|file|function")
    ap.add_argument("--out", default=os.path.join(HERE, "results", "local-2026-12-25.json"))
    args = ap.parse_args()
    args.work = os.path.abspath(args.work)
    os.makedirs(os.path.join(args.work, "tmp"), exist_ok=True)
    if args.cmd == "try":
        b = sh.Bench(args.work)
        fs = only(args, json.load(open(OLD))["functions"])
        jobs = [(f, s) for f in fs for s in args.settings.split(",")]
        for (f, s), x in zip(jobs, pool(args.j, lambda j: b.one(*j), jobs)):
            if x["status"] != "ok":
                print(key(f), s, x)
                continue
            n = x["calls"]
            sp = [a / h for a, h in (sh.times({**f, s: x}, s, lat) for lat in (2, 20))] if f.get("a53", {}).get("status") == "ok" else []
            print(f"{key(f):60} {s:3} share {sh.share(x):.2f} cycles {x['cycles'] / n:.0f} loads {x['loads'] / n:.1f} stores {x['stores'] / n:.1f} "
                  f"bus {x['bus'] / n:.0f} upcalls {x['upcalls'] / n:.1f} a53 {f['a53'].get('work', 0) / max(1, f['a53'].get('calls', 1)):.0f}",
                  " ".join(f"{y:.3f}" for y in sp), flush=True)
        return
    globals()["cmd_" + args.cmd](args)


if __name__ == "__main__":
    main()
