#!/usr/bin/env python3
"""How much of a function's work its unit does, and whether that pays
(docs/evaluation.md §10).

  share.py run      [-j N] [--settings S,..] [--all]   the share, by setting
  share.py forward  [-j N]            the baseline that upcalls everything
  share.py a53      [-j N]            instructions of gcc -O3 for AArch64
  share.py walk                       one function, step by step (walk/*.patch)
  share.py report   FILE.json         the tables, as Markdown

Without --all: the 209 functions of §8. Each command adds its part to the
result file (--out), and keeps what it computed in --work, so a killed run
continues.

Work is counted in executed instructions, by a plugin for QEMU's user
emulation (written here, built in --work). Every counted function gets a small
wrapper in assembly, at whose entry and return the plugin reads its counters.

Environment: CCOMP, STDLIB, URSA_HWGEN as for fuzz.py; URSA_CORPORA; CROSS_CC
(a53; default aarch64-linux-gnu-gcc).
"""

import argparse
import collections
import concurrent.futures as cf
import glob
import hashlib
import json
import os
import random
import re
import shutil
import statistics
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fallback as fb                                                # noqa: E402
import unchanged as un                                               # noqa: E402

TUNED = ["-fhw-load-ports=1", "-fhw-sched", "-fhw-simp", "-fhw-cut-loops", "-fhw-chain=12"]
SETTINGS = dict(fb.SETTINGS, tuned=fb.SETTINGS["inline"] + TUNED)
RUN_TIMEOUT = int(os.environ.get("RUN_TIMEOUT", "300"))

PLUGIN = r"""
/* Written by share.py. Counts the instructions executed between the entry and
   the return of marked functions: those of the unit's stub apart, those of the
   simulator not at all. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t I; struct qemu_plugin_tb;
#define EXPORT __attribute__((visibility("default")))
EXPORT int qemu_plugin_version = 1;
void qemu_plugin_register_vcpu_tb_trans_cb(I, void (*)(I, struct qemu_plugin_tb *));
void qemu_plugin_register_vcpu_tb_exec_cb(struct qemu_plugin_tb *, void (*)(unsigned, void *), int, void *);
size_t qemu_plugin_tb_n_insns(const struct qemu_plugin_tb *);
uint64_t qemu_plugin_tb_vaddr(const struct qemu_plugin_tb *);
void qemu_plugin_register_atexit_cb(I, void (*)(I, void *), void *);
/* a line of the map: E entry, R return (of function n), M entry of a bus
   access, N its return, S lo hi the stub, W lo hi a wrapper */
static struct { char k; I a, b; } mp[20000]; static int nm;
static struct { I depth, calls, all, work, stub, w0, s0; } f[10000];
static I work, stub, sim; static const char *out;
struct tb { char k; I n, id; };
static void ex(unsigned c, void *u) {
  struct tb *t = u;
  switch (t->k) {
  case 'M': sim++; return;
  case 'N': sim--; return;
  case 'E': f[t->id].all++; if (!f[t->id].depth++) { f[t->id].calls++; f[t->id].w0 = work; f[t->id].s0 = stub; } return;
  case 'R': if (!--f[t->id].depth) { f[t->id].work += work - f[t->id].w0; f[t->id].stub += stub - f[t->id].s0; } return;
  case 'W': return;
  case 'S': if (!sim) stub += t->n; return;
  default: if (!sim) work += t->n;
  }
}
static void tr(I id, struct qemu_plugin_tb *tb) {
  I a = qemu_plugin_tb_vaddr(tb); struct tb *t = malloc(sizeof *t); int i;
  t->k = 0; t->n = qemu_plugin_tb_n_insns(tb); t->id = 0;
  for (i = 0; i < nm; i++) {
    if (mp[i].k == 'S' || mp[i].k == 'W') { if (a >= mp[i].a && a < mp[i].b && !t->k) t->k = mp[i].k; }
    else if (a == mp[i].a) { t->k = mp[i].k; t->id = mp[i].b; break; }
  }
  qemu_plugin_register_vcpu_tb_exec_cb(tb, ex, 0, t);
}
static void fin(I id, void *p) {
  FILE *o = fopen(out, "w"); int i;
  for (i = 0; i < 10000; i++) if (f[i].all)
    fprintf(o, "%d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", i, f[i].calls, f[i].all, f[i].work, f[i].stub, f[i].depth);
  fclose(o);
}
EXPORT int qemu_plugin_install(I id, const void *info, int argc, char **argv) {
  char k; I a, b; FILE *m = fopen(strchr(argv[0], '=') + 1, "r"); out = strchr(argv[1], '=') + 1;
  while (nm < 20000 && fscanf(m, " %c %" SCNx64 " %" SCNx64, &k, &a, &b) == 3) { mp[nm].k = k; mp[nm].a = a; mp[nm++].b = b; }
  fclose(m);
  qemu_plugin_register_vcpu_tb_trans_cb(id, tr); qemu_plugin_register_atexit_cb(id, fin, 0); return 0;
}
"""

# The return address goes to a stack of our own, so that the function finds its
# arguments on the stack where they were.
ENTER = {"x86_64": """
{f}:
__sh_e_{i}:
\tpopq\t%r11
\tmovq\t__sh_sp(%rip), %r10
\tmovq\t%r11, (%r10)
\taddq\t$8, __sh_sp(%rip)
\tcall\t{f}__real
__sh_r_{i}:
\tsubq\t$8, __sh_sp(%rip)
\tmovq\t__sh_sp(%rip), %r10
\tpushq\t(%r10)
\tret
__sh_z_{i}:
""", "aarch64": """
{f}:
__sh_e_{i}:
\tadrp\tx16, __sh_sp
\tldr\tx17, [x16, :lo12:__sh_sp]
\tstr\tx30, [x17], 8
\tstr\tx17, [x16, :lo12:__sh_sp]
\tbl\t{f}__real
__sh_r_{i}:
\tadrp\tx16, __sh_sp
\tldr\tx17, [x16, :lo12:__sh_sp]
\tldr\tx30, [x17, -8]!
\tstr\tx17, [x16, :lo12:__sh_sp]
\tret
__sh_z_{i}:
"""}
STACK = "\t.data\n\t.align 8\n\t.globl __sh_sp\n__sh_sp:\t.quad __sh_stack\n\t.comm __sh_stack,64000000,16\n"
BUS = ["read_i32", "read_i64", "read_f32", "read_f64", "write_i32", "write_i64", "write_f32", "write_f64"]
BUSASM = "\t.text\n" + "".join(f"""\t.globl __sh_mmio_{x}
__sh_mmio_{x}:
\tsubq\t$8, %rsp
\tcall\t__ursa_mmio_{x}
\t.globl __sh_mr_{x}
__sh_mr_{x}:
\taddq\t$8, %rsp
\tret
""" for x in BUS)


def must(cmd, cwd, env=None, timeout=600):
    rc, o, e = fb.sh(cmd, cwd, timeout, env)
    if rc != 0:
        raise RuntimeError(f"build: {os.path.basename(cmd[0])}: {rc}: " + (o + e).strip()[-300:])


def mark(path, ids, arch="x86_64"):
    """Wrappers around the functions [ids] (name -> number) of an assembly file."""
    s = open(path).read()
    for f, i in ids.items():
        s, n = re.subn(rf"^{re.escape(f)}:", f"{f}__real:", s, flags=re.M)
        if n != 1:
            raise RuntimeError(f"no label {f}")
        s = re.sub(rf"^(\s*\.size\s+){re.escape(f)}\s*,.*$", rf"\1{f}__real, .-{f}__real", s, flags=re.M)
        s += "\t.text\n" + "".join(f"\t.globl __sh_{x}_{i}\n" for x in "erz") + ENTER[arch].replace("{f}", f).replace("{i}", str(i))
        s = re.sub(rf"^(\s*\.type\s+){re.escape(f)}\s*,", rf"\1{f}__real,", s, flags=re.M)
    open(path, "w").write(s)


def symbols(exe, work, nm="nm"):
    out = fb.sh([nm, "-S", exe], work)[1]
    return {p[-1]: (int(p[0], 16), int(p[1], 16) if len(p) == 4 else 0) for p in (x.split() for x in out.splitlines()) if len(p) >= 3
            and p[0] != "U"}


class Bench:
    def __init__(self, work):
        self.work, self.lock, self.locks = work, threading.Lock(), {}
        self.so = os.path.join(work, "count.so")
        c = os.path.join(work, "count.c")
        open(c, "w").write(PLUGIN)
        must(["gcc", "-shared", "-fPIC", "-O2", c, "-o", self.so], work)
        key = hashlib.sha256((fb.sha(fb.CCOMP) + fb.sha(fb.HWGEN) + PLUGIN + repr(ENTER) + repr(SETTINGS)).encode()).hexdigest()[:10]
        self.sw = fb.Cache(os.path.join(work, f"sw-{key}.jsonl"))
        self.hw = fb.Cache(os.path.join(work, f"hw-{key}.jsonl"))
        self.arm = fb.Cache(os.path.join(work, f"a53-{key}.jsonl"))
        self.tmp = os.path.join(work, "tmp")
        self.key = key

    def once(self, k):
        with self.lock:
            return self.locks.setdefault(k, threading.Lock())

    def run(self, p, exe, ids, work, env=None, bus=False, arch="x86_64", stub=None):
        """rc, hash of the output, and per function: calls, all calls (also from
        inside), instructions, instructions of the stub."""
        sy = symbols(exe, work)
        m = []
        for i in ids:
            m += [("E", sy[f"__sh_e_{i}"][0], i), ("R", sy[f"__sh_r_{i}"][0], i),
                  ("W", sy[f"__sh_e_{i}"][0], sy[f"__sh_z_{i}"][0])]
        if bus:
            for x in BUS:
                m += [("M", sy["__sh_mmio_" + x][0], 0), ("N", sy["__sh_mr_" + x][0], 0)]
            a, z = sy[stub + "__real"]
            m.append(("S", a, a + z))
        open(os.path.join(work, "map"), "w").write("".join("%s %x %x\n" % x for x in m))
        cnt = os.path.join(work, "counts")
        cwd = os.path.join(fb.corpus.CORPORA, p.repo, p.rundir) if p.rundir else work
        rc, o, _ = fb.sh([f"qemu-{arch}", "-plugin", f"{self.so},map={work}/map,out={cnt}", exe] + p.args, cwd, RUN_TIMEOUT,
                         dict(os.environ, **(env or {})))
        c = {}
        if os.path.exists(cnt):
            for line in open(cnt):
                x = list(map(int, line.split()))
                c[x[0]] = {"calls": x[1], "all": x[2], "work": x[3], "stub": x[4], "open": x[5]}
        return rc, hashlib.sha256(o.encode()).hexdigest(), c

    def software(self, r, inline=True):
        """The program without hardware: its objects, and W of every function.
        Without [inline], for the functions that software never calls, because
        the compiler inlines all their calls (a hardware function it doesn't)."""
        p = un.program(r)
        k = p.repo + "|" + p.name
        d = os.path.join(self.work, "obj-" + self.key, k.replace("/", "-").replace("|", "-"))
        with self.once(k):
            srcs = fb.fuzz.sources(p)
            if not os.path.exists(os.path.join(d, "done")):
                shutil.rmtree(d, ignore_errors=True)
                os.makedirs(d)
                for n, s in enumerate(srcs):
                    must(fb.fuzz.ccomp_cmd(p, ["-fno-hardware"]) + ["-S", s, "-o", f"{n}.s"], d)
                    must(["gcc", "-c", f"{n}.s", "-o", f"{n}.o"], d)
                open(os.path.join(d, "stack.s"), "w").write(STACK)
                must(["gcc", "-c", "stack.s", "-o", "stack.o"], d)
                open(os.path.join(d, "bus.s"), "w").write(BUSASM)
                must(["gcc", "-c", "bus.s", "-o", "bus.o"], d)
                open(os.path.join(d, "done"), "w").close()

            def go():
                w = os.path.join(self.tmp, "sw-" + os.path.basename(d) + ("" if inline else "-noinline"))
                shutil.rmtree(w, ignore_errors=True)
                os.makedirs(w)
                ids, names = [], {}
                for n, s in enumerate(srcs):
                    if inline:
                        shutil.copy(os.path.join(d, f"{n}.s"), w)
                    else:
                        must(fb.fuzz.ccomp_cmd(p, ["-fno-hardware", "-fno-inline"]) + ["-S", s, "-o", f"{n}.s"], w)
                    fs = re.findall(r"^\s*\.type\s+([^,\s]+),\s*@function", open(os.path.join(w, f"{n}.s")).read(), re.M)
                    me = {}
                    for f in fs:
                        if f != "main":
                            me[f] = len(names)
                            names[len(names)] = os.path.relpath(s, fb.corpus.CORPORA) + "|" + f
                    mark(os.path.join(w, f"{n}.s"), me)
                    ids += me.values()
                    must(["gcc", "-c", f"{n}.s", "-o", f"{n}.o"], w)
                self.link(p, w, [f"{n}.o" for n in range(len(srcs))] + [os.path.join(d, "stack.o")])
                rc, o, c = self.run(p, os.path.join(w, "prog"), ids, w)
                shutil.rmtree(w)
                return {"rc": rc, "out": o, "functions": {names[i]: v for i, v in c.items()}}
            return p, srcs, d, self.sw.get(k + ("" if inline else "|noinline"), go)

    @staticmethod
    def link(p, w, objs):
        must(["gcc", "-no-pie", "-Wl,-z,now"] + objs + ["-o", "prog", "-L" + fb.STDLIB, "-lcompcert", "-lstdc++", "-lm"] + p.ldflags, w)

    def one(self, r, st):
        """The program with the function as hardware."""
        try:
            p, srcs, d, ref = self.software(r)
            if r["file"] + "|" + r["function"] not in ref["functions"]:
                ref = self.software(r, False)[3]
        except RuntimeError as e:
            return {"status": "software build failed", "why": str(e)}
        if r["file"] + "|" + r["function"] not in ref["functions"]:
            return {"status": "not called"}
        return self.hw.get("|".join((p.repo, r["program"], r["file"], r["function"], "baseline" if st == "forward" else st)),
                           lambda: self.hardware(r, st, p, srcs, d, ref))

    def hardware(self, r, st, p, srcs, d, ref, step=None):
        w = os.path.join(self.tmp, "h" + hashlib.sha256(repr((r["file"], r["program"], r["function"], st)).encode()).hexdigest()[:16])
        shutil.rmtree(w, ignore_errors=True)
        os.makedirs(w)
        fn, sw = r["function"], ref["functions"][r["file"] + "|" + r["function"]]
        try:
            n = [os.path.relpath(s, fb.corpus.CORPORA) for s in srcs].index(r["file"])
            wr = os.path.join(w, "hwgen.sh")
            open(wr, "w").write(f'#!/bin/sh\nexec {sys.executable} {os.path.abspath(fb.__file__)} hwgen-wrapper "$@"\n')
            os.chmod(wr, 0o755)
            env = dict(os.environ, URSA_HWGEN=wr, URSA_REAL_HWGEN=fb.HWGEN)
            src, flags, name = srcs[n], SETTINGS.get(st, SETTINGS["fast"]), fn
            if step:
                src, flags = step
            if st == "forward":
                src, name = forwarder(r, p, src, w)
            must(fb.fuzz.ccomp_cmd(p, ["-fhardware-functions=" + name, "-fno-hardware-verilog"] + flags)
                 + ["-S", src, "-o", "f.s"], w, env)
            sims = glob.glob(os.path.join(w, "*.ursa", "ursa_sim.cpp"))
            kir = glob.glob(os.path.join(w, "*.kir"))
            if not sims or not kir:
                return {"status": "no unit"}
            s = open(os.path.join(w, "f.s")).read().replace("__ursa_mmio_", "__sh_mmio_")
            open(os.path.join(w, "f.s"), "w").write(s)
            mark(os.path.join(w, "f.s"), {name: 0})
            must(["gcc", "-c", "f.s", "-o", "f.o"], w)
            must(["g++", "-std=c++17", "-O1", "-w", "-c", "-DNEEDS_BOOST_MULTIPRECISION", "-I", os.path.dirname(sims[0]), sims[0],
                  "-o", "sim.o"], w)
            self.link(p, w, [os.path.join(d, f"{i}.o") if i != n else "f.o" for i in range(len(srcs))]
                      + [os.path.join(d, x) for x in ("stack.o", "bus.o")] + ["sim.o"])
            stats = os.path.join(w, "stats.json")
            rc, o, c = self.run(p, os.path.join(w, "prog"), [0], w, {"URSA_STATS": stats}, True, stub=name)
            if rc == "timeout":
                return {"status": "run timeout"}
            if (rc, o) != (ref["rc"], ref["out"]):
                return {"status": "wrong output", "rc": rc}
            if 0 not in c or not os.path.exists(stats):
                return {"status": "not called"}
            c, u = c[0], json.load(open(stats))["units"][0]
            text = open(kir[0]).read()
            part = next(x for x in text.split("(design\n")[1:] if x.startswith(f" (name {name})"))
            sites = {m.group(1): (m.group(3), m.group(2)) for m in fb.UPCALL.finditer(part)}
            cost, kinds = 0, collections.Counter()
            for pc, k in u["upcall_nodes"].items():
                kind, desc = sites[pc]
                kinds[fb.classify(kind, desc)[0]] += k
                m = re.search(r"memcpy size (\d+)", desc) if kind == "builtin" else None
                cost += k * (2 * ((int(m.group(1)) + 7) // 8) if m else 2 if kind == "cond" else 1)
            return {"status": "ok", "calls": c["calls"], "starts": u["starts"], "W": sw["work"], "callees": c["work"], "sites": cost,
                    "stub": c["stub"], "bus": u["mmio_reads"] + u["mmio_writes"], "cycles": u["cycles"] - u["mem_stall_cycles"],
                    "loads": u["mem_loads"], "stores": u["mem_stores"], "upcalls": u["upcalls"], "kinds": dict(kinds),
                    **({} if c["calls"] == sw["calls"] and not c["open"] and not sw["open"] else {"calls_differ": [sw["calls"], c["calls"]]})}
        except RuntimeError as e:
            return {"status": "build timeout" if "timeout" in str(e)[:40] else "build failed", "why": str(e)[:300]}
        finally:
            if not os.environ.get("KEEP"):
                shutil.rmtree(w, ignore_errors=True)

    def a53(self, r):
        """Instructions of the function, compiled by gcc -O3 for the A53."""
        p, srcs, _, ref = self.software(r)
        if r["file"] + "|" + r["function"] not in ref["functions"]:
            ref = self.software(r, False)[3]
        if r["file"] + "|" + r["function"] not in ref["functions"]:
            return {"status": "not called"}
        return self.arm.get("|".join((p.repo, r["program"], r["file"], r["function"])), lambda: self.a53_run(r, p, srcs, ref))

    def a53_run(self, r, p, srcs, ref, src=None):
        w = os.path.join(self.tmp, "a" + hashlib.sha256(repr((r["file"], r["program"], r["function"])).encode()).hexdigest()[:16])
        shutil.rmtree(w, ignore_errors=True)
        os.makedirs(w)
        cc = os.environ.get("CROSS_CC", "aarch64-linux-gnu-gcc").split()
        base = os.path.join(fb.corpus.CORPORA, p.repo)
        try:
            objs = []
            for n, s in enumerate(srcs):
                f = os.path.join(w, f"{n}.c")
                mine = os.path.relpath(s, fb.corpus.CORPORA) == r["file"]
                open(f, "w").write(f'#include "{src or s}"\n' + (f'__typeof__({r["function"]}) {r["function"]} __attribute__((noipa));\n' if mine else ""))
                must(cc + ["-O3", "-mcpu=cortex-a53", "-w", "-fno-pie", "-S", f, "-o", f"{n}.s"] + [x for i in p.incs for x in ("-I", os.path.join(base, i))]
                     + [x for x in p.cflags if x != "-fall"], w)
                if mine:
                    mark(os.path.join(w, f"{n}.s"), {r["function"]: 0}, "aarch64")
                must(cc + ["-c", f"{n}.s", "-o", f"{n}.o"], w)
                objs.append(f"{n}.o")
            open(os.path.join(w, "stack.s"), "w").write(STACK)
            must(cc + ["-c", "stack.s", "-o", "stack.o"], w)
            must(cc + ["-static", "-no-pie"] + objs + ["stack.o", "-o", "prog", "-lm"], w)
            rc, o, c = self.run(p, os.path.join(w, "prog"), [0], w, arch="aarch64")
            if rc == "timeout" or 0 not in c:
                return {"status": "run timeout" if rc == "timeout" else "not called"}
            return {"status": "ok", "calls": c[0]["calls"], "work": c[0]["work"], "same_output": [rc, o] == [ref["rc"], ref["out"]]}
        except RuntimeError as e:
            return {"status": "build failed", "why": str(e)[:300]}
        finally:
            shutil.rmtree(w, ignore_errors=True)


def forwarder(r, p, src, work):
    """The file with a function that only calls [r]'s, and takes its place."""
    fn = r["function"]
    rc, o, e = fb.sh(fb.fuzz.ccomp_cmd(p, ["-fno-hardware"]) + ["-E", src], work)
    if rc != 0:
        raise RuntimeError("preprocessor: " + e[-200:])
    text = re.sub(r"^#(?!pragma).*$", "", o, flags=re.M)
    f = os.path.join(work, "sig.c")
    open(f, "w").write(text)
    ret, params = un.signature(f, fn, work)
    toks, depth, start, body, done = fb.TOKEN.findall(text), 0, 0, False, False
    for k, t in enumerate(toks):                        # the definition, at depth 0
        if len(t) == 1 and t in "({[":
            if t == "{" and depth == 0:
                head = [x for x in toks[start:k] if not x.isspace()]
                body = head[-1:] == [")"] and any(x == fn and y == "(" for x, y in zip(head, head[1:])) and "=" not in head
                brace = k
            depth += 1
        elif len(t) == 1 and t in ")}]":
            depth -= 1
        if depth == 0 and t in (";", "}"):
            if t == "}" and body:
                proto = [x for x in toks[start:brace] if x not in ("inline", "__inline", "__inline__")]
                # the other functions still call [fn], which is now the unit; so does [fn] itself, if it recurses
                # not static, or the compiler inlines it into its only caller, the unit
                toks[start:brace] = [fn + "__sw" if x == fn else "" if x in ("static", "inline", "__inline", "__inline__") else x
                                     for x in toks[start:brace]]
                toks[start:start] = proto + [";\n"]
                done = True
                break
            start = k + 1
    if not done:
        raise RuntimeError("definition not found")
    decl = ", ".join(q.replace("(*)", f"(*p{i})", 1) if "(*)" in q else f"{q} p{i}" for i, (q, _) in enumerate(params)) or "void"
    call = f"{fn}__sw({', '.join(f'p{i}' for i in range(len(params)))})"
    out = os.path.join(work, "fwd.c")
    open(out, "w").write("".join(toks) + f"\n{ret} {fn}({decl}) {{ {'' if ret == 'void' else 'return '}{call}; }}\n")
    return out, fn


# ----------------------------------------------------------------- commands

def functions(everything):
    """Those of §8's runs first, then the others in a random order."""
    d = json.load(open(un.BASE))
    fs = [r for r in un.distinct(d) if not r["program"].startswith("openssl/")]
    ran = {(r["program"], r["function"]) for r in d["run"]["functions"] if all(r[s]["status"] == "ok" for s in fb.SETTINGS)}
    first = [r for r in fs if (r["program"], r["function"]) in ran]
    rest = [r for r in fs if (r["program"], r["function"]) not in ran]
    return first + (random.Random(1).sample(rest, len(rest)) if everything else []), ran


def cmd(args, out):
    b = Bench(args.work)
    fs, ran = functions(args.all)
    rows = {(x["program"], x["file"], x["function"]): x for x in out.setdefault("functions", [])}
    sts = {"run": args.settings.split(","), "forward": ["forward"], "a53": ["a53"]}[args.cmd]
    if args.only:
        fs = [r for r in fs if r["program"].startswith(tuple(args.only.split(",")))]
    n = [0]

    def one(j):
        r, st = j
        n[0] += 1
        if n[0] % 50 == 0:
            print(f"  {n[0]}", flush=True)
        try:
            return b.a53(r) if st == "a53" else b.one(r, st)
        except Exception as e:                                       # noqa: BLE001 - counted as a failure
            return {"status": "failed", "why": repr(e)[:300]}
    jobs = [(r, st) for r in fs for st in sts]
    print(len(fs), "functions,", len(jobs), "jobs", flush=True)
    with cf.ThreadPoolExecutor(args.j) as pool:
        res = list(pool.map(one, jobs))
    for (r, st), x in zip(jobs, res):
        k = (r["program"], r["file"], r["function"])
        if k not in rows:
            rows[k] = {"program": k[0], "domain": r["domain"], "file": k[1], "function": k[2], "in_209": (k[0], k[2]) in ran}
            out["functions"].append(rows[k])
        rows[k][st] = x
    out.setdefault("settings", {}).update({s: SETTINGS[s] for s in sts if s in SETTINGS})
    for st in sts:
        print(st, collections.Counter(x["status"] for (r, s), x in zip(jobs, res) if s == st))


WALK = ("compcert/sha3", "keccak")
WALKFLAGS = SETTINGS["inline"] + ["-fhw-inline-size=5000", "-fhw-load-ports=1", "-fhw-sched", "-fhw-simp", "-fhw-cut-loops",
                                  "-fhw-chain=12", "-fhw-unroll"]


def cmd_walk(args, out):
    """§10.5: the function after each step (walk/*.patch), in its program."""
    global RUN_TIMEOUT
    RUN_TIMEOUT = 7200                  # step 1 has 14 million cycles per call
    b, w = Bench(args.work), os.path.join(args.work, "walk")
    r = next(x for x in functions(False)[0] if (x["program"], x["function"]) == WALK)
    p, srcs, d, ref = b.software(r)
    os.makedirs(w, exist_ok=True)
    cur, rows = srcs[0], []
    for step in range(6):
        patch = os.path.join(HERE, "walk", f"step{step}.patch")
        if os.path.exists(patch):
            nxt = os.path.join(w, f"step{step}.c")
            shutil.copy(cur, nxt)
            must(["patch", "-s", nxt, patch], w)
            cur = nxt
        flags = WALKFLAGS if step else SETTINGS["inline"]
        x = b.hardware(r, f"walk{step}", p, srcs, d, ref, (cur, flags))
        rows.append({"step": step, "flags": flags, "lines": [sum(l.startswith(c) and not l.startswith(c * 3) for l in open(patch)) for c in "-+"]
                     if os.path.exists(patch) else [0, 0], **x, "a53": b.a53_run(r, p, srcs, ref, cur)})
        print(json.dumps(rows[-1]), flush=True)
    out.setdefault("functions", [])
    old = {x["step"]: x for x in out.get("walk", [])}
    out["walk"] = [{**{k: v for k, v in old.get(x["step"], {}).items() if k == "pnr"}, **x} for x in rows]


# ------------------------------------------------------------------- report

def share(x):
    """The clamped share; [x] is a measurement that is ok."""
    return max(0.0, 1 - (x["callees"] + x["sites"]) / x["W"]) if x["W"] else 0.0


def relief(x):
    return (x["callees"] + x["stub"]) / x["W"]


CPU, BUS_US, MHZ = 1330.0, 0.15, 71.0       # MHz of the A53; one bus access; the best clock of any of our units


def times(f, st, lat, mhz=MHZ):
    """us per call: software at two instructions per cycle, the unit."""
    x, a = f[st], f["a53"]
    n = x["calls"]
    sw = a["work"] / a["calls"] / 2 / CPU
    hw = ((x["cycles"] + (x["loads"] + x["stores"]) * (lat + 6)) / mhz + BUS_US * (x["bus"] + x["stores"])
          + (x["callees"] + x["stub"]) / 2 / CPU) / n
    return sw, hw


CLASSES = [("≥ 99%", 0.99, 2), ("90 to 99%", 0.9, 0.99), ("50 to 90%", 0.5, 0.9), ("1 to 50%", 0.01, 0.5), ("< 1%", -1, 0.01)]


def dist(xs):
    return [sum(lo <= share(x) < hi for x in xs) for _, lo, hi in CLASSES]


def cmd_report(args):
    d = json.load(open(args.file))
    allf = d["functions"]
    ok = {st: [f for f in allf if f.get(st, {}).get("status") == "ok"] for st in list(SETTINGS) + ["forward", "a53"]}
    for name, fs in (("§8's", [f for f in allf if f["in_209"]]), ("all", allf)):
        print(f"## {name}: {len(fs)} functions\n")
        fb.table(["setting", "status"], [[st, dict(collections.Counter(f[st]["status"] for f in fs if st in f))] for st in ok])
        sts = [st for st in list(SETTINGS) + ["forward"] if any(st in f and f[st]["status"] == "ok" for f in fs)]
        # the same functions in every column
        base = [f for f in fs if all(f.get(st, {}).get("status") == "ok" for st in sts)] if name == "§8's" else None
        rows, rel = [], []
        for st in sts:
            xs = [f[st] for f in (base if base is not None else [f for f in fs if f in ok[st]])]
            if not xs:
                continue
            rows.append([st, len(xs)] + dist(xs) + [f"{100 * statistics.mean(map(share, xs)):.0f}%", f"{100 * statistics.median(map(share, xs)):.0f}%"])
            q = [relief(x) for x in xs]
            rel.append([st, len(xs), f"{statistics.median(x['stub'] / x['calls'] for x in xs):.0f}", f"{statistics.median(x['bus'] / x['calls'] for x in xs):.0f}",
                        sum(x < 1 for x in q), sum(x < .5 for x in q), sum(x < .1 for x in q), f"{statistics.median(q):.2f}",
                        sum(share(x) >= .9 and relief(x) >= 1 for x in xs)])
        fb.table(["setting", "functions"] + [c[0] for c in CLASSES] + ["mean", "median"], rows)
        fb.table(["setting", "functions", "stub instructions per call, median", "bus accesses per call, median", "relief < 1", "< 0.5", "< 0.1", "median",
                  "share ≥ 90%, relief ≥ 1"], rel)
        for st in ("inline",):
            g = [f for f in fs if f.get(st, {}).get("status") == "ok"]
            doms = [k for k, _ in collections.Counter(f["domain"] for f in g).most_common()]
            fb.table([st, "functions"] + [c[0] for c in CLASSES] + ["mean", "relief < 1"],
                     [[k, len(y)] + dist(y) + [f"{100 * statistics.mean(map(share, y)):.0f}%", sum(relief(x) < 1 for x in y)]
                      for k in doms for y in [[f[st] for f in g if f["domain"] == k]]])
    print("calls differ:", [(f["program"], f["function"], st, f[st]["calls_differ"]) for f in allf for st in list(SETTINGS) + ["forward"]
                            if "calls_differ" in f.get(st, {})][:20])
    print("not ok:", [(f["program"], f["function"], st, f[st]["status"], f[st].get("why", "")[-80:]) for f in allf for st in list(SETTINGS) + ["forward", "a53"]
                      if f.get(st, {}).get("status") not in (None, "ok", "not called")])
    for lo, hi in ((0, 100), (100, 1000), (1000, 10000), (10000, 1e18)):
        g = [f["inline"] for f in ok["inline"] if lo <= f["inline"]["W"] / f["inline"]["calls"] < hi]
        print(f"W per call from {lo} to {hi:g}: {len(g)} functions, share >= 99%: {dist(g)[0]}, < 1%: {dist(g)[4]}, mean {100 * statistics.mean(map(share, g)):.0f}%, "
              f"relief < 1: {sum(relief(x) < 1 for x in g)}")
    print("raw share below 0, by setting:", {st: sum(x["callees"] + x["sites"] > x["W"] for f in ok[st] for x in [f[st]]) for st in ok if st != "a53"})
    print("\n## Does it pay?\n")
    c = [f for f in allf if f.get("a53", {}).get("status") == "ok" and any(f in ok[st] for st in SETTINGS)]
    print(len(c), "functions;", sum(not f["a53"]["same_output"] for f in c), "with another output on AArch64")

    def best(f, lat):
        r = [(sw / hw, st, sw, hw) for st in SETTINGS if f in ok[st] for sw, hw in [times(f, st, lat)]]
        return max(r)
    rows = []
    for lat in (0, 2, 10, 20):
        q = [best(f, lat)[0] for f in c]
        rows.append([lat, sum(x > 1 for x in q), sum(x > .5 for x in q), sum(x > .1 for x in q), sum(2 * x > 1 for x in q), f"{max(q):.2f}", f"{statistics.median(q):.4f}"])
    fb.table(["L", "faster than software", "> 0.5", "> 0.1", "faster at one instruction per cycle", "best", "median"], rows)
    # what the CPU does for the unit is not the unit's merit
    print("In the table: only functions of which the unit does at least half.\n")
    top = sorted((f for f in c if share(f[best(f, 2)[1]]) >= .5), key=lambda f: -best(f, 2)[0])[:args.top]
    rows = []
    for f in top:
        q, st, sw, hw = best(f, 2)
        x = f[st]
        n = x["calls"]
        rows.append([f["program"], f["function"], st, f"{q:.2f}", f"{best(f, 20)[0]:.2f}", f"{sw:.2f}", f"{hw:.2f}", f"{x['cycles'] / n:.0f}", f"{x['loads'] / n:.1f}",
                     f"{x['stores'] / n:.1f}", f"{x['bus'] / n:.0f}", f"{x['upcalls'] / n:.1f}", f"{100 * share(x):.0f}%",
                     f"{(x['cycles'] / MHZ) / n:.2f}", f"{(x['loads'] + x['stores']) * 8 / MHZ / n:.2f}", f"{BUS_US * (x['bus'] + x['stores']) / n:.2f}"])
    fb.table(["program", "function", "setting", "speedup, L=2", "L=20", "software us", "unit us", "cycles", "loads", "stores", "bus", "upcalls", "share",
              "us logic", "us memory", "us bus"], rows)
    # what alone would keep the unit from winning, for every function
    k = collections.Counter()
    for f in c:
        q, st, sw, hw = best(f, 2)
        x = f[st]
        n = x["calls"]
        k["the bus accesses of an empty call (4) alone take longer than software"] += 4 * BUS_US >= sw
        k["the bus alone"] += BUS_US * (x["bus"] + x["stores"]) / n >= sw
        k["the memory alone (L=2)"] += (x["loads"] + x["stores"]) * 8 / MHZ / n >= sw
    print(dict(k), "\n")
    # an ideal platform: only the unit's cycles, and what functions that it calls cost
    ideal = []
    for f in c:
        q = [(f["a53"]["work"] / f["a53"]["calls"] / 2 / CPU / ((x["cycles"] / MHZ + x["callees"] / 2 / CPU) / x["calls"]), st)
             for st in SETTINGS if f in ok[st] for x in [f[st]] if share(x) >= .5]
        if q:
            ideal.append(max(q) + (f["program"], f["function"]))
    ideal.sort(reverse=True)
    print(f"Free bus, memory and stub, {len(ideal)} functions of which a unit does at least half: {sum(x[0] > 1 for x in ideal)} faster, best:",
          [(round(x[0], 2),) + x[1:] for x in ideal[:5]], "\n")
    if "walk" in d:
        best_sw = min((x["a53"] for x in d["walk"]), key=lambda a: a["work"])
        rows = []
        for x in d["walk"]:
            p = x.get("pnr", {})
            q = [times({"w": x, "a53": best_sw}, "w", lat, p.get("mhz") or MHZ) for lat in (2, 10, 20)]
            n = x["calls"]
            rows.append([x["step"], "-%d +%d" % tuple(x["lines"]), f"{100 * share(x):.1f}%", f"{x['cycles'] / n:,.0f}", f"{x['loads'] / n:,.0f}", f"{x['stores'] / n:,.0f}",
                         f"{x['upcalls'] / n:,.0f}", f"{p.get('luts', 0):,}", p.get("mhz") or f"not routed ({MHZ:.0f})"]
                        + [f"{sw / hw:.4f}" for sw, hw in q])
        fb.table(["step", "lines", "share", "cycles per call", "loads", "stores", "upcalls", "LUTs", "MHz", "speedup, L=2", "L=10", "L=20"], rows)
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["run", "forward", "a53", "walk", "report"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--work", default="/tmp/ursa-share")
    ap.add_argument("--settings", default="default,fast,inline,tuned")
    ap.add_argument("--all", action="store_true", help="not only the 209 of §8")
    ap.add_argument("--only", default="", help="comma-separated program names (prefix match)")
    ap.add_argument("--top", type=int, default=15, help="report: how many of the best candidates")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    if args.cmd == "report":
        return cmd_report(args)
    args.work = os.path.abspath(args.work)
    os.makedirs(os.path.join(args.work, "tmp"), exist_ok=True)
    path = args.out or os.path.join(HERE, "results", "share-2026-12-24.json")
    out = json.load(open(path)) if os.path.exists(path) else {"format": "ursa-share-1"}
    (cmd_walk if args.cmd == "walk" else cmd)(args, out)
    fs = out.pop("functions")
    text = json.dumps({**out, "functions": ["@"]}).replace('["@"]', "[\n" + ",\n".join(json.dumps(x) for x in fs) + "\n]")
    with open(path, "w") as f:
        f.write(re.sub(r"/(?:home|tmp)/[^\s\"\\\\:]*/", "", text) + "\n")
    print("results:", path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
