#!/usr/bin/env python3
"""How often a hardware function needs the CPU (docs/evaluation.md §8).

  fallback.py static   [-j N] [--work DIR]   upcall sites of every function
                                             of the fuzzing corpus
  fallback.py vericert [-j N] [--work DIR]   the same functions, given to
                                             Vericert ($VERICERT)
  fallback.py run      [-j N] [--work DIR]   upcalls that are executed, on a
                                             sample of programs (Cuttlesim)
  fallback.py report   FILE.json             the tables, as Markdown

The first three add their part to the result file (--out). They keep what
they computed in --work, keyed by the compiler, and continue from there.

`static` compiles each function alone as hardware (the fuzzer's mode
`each`) with `URSA_HWGEN=/bin/true ccomp -S`, which writes the .kir file
(one `upcall-kind` line per instruction the CPU has to do) and makes no
simulation model. It also follows calls between the functions of a program,
to find what would be left if every call could be inlined.

`main` and variadic functions stay in software and are not counted.

Environment: CCOMP, STDLIB, URSA_HWGEN as for fuzz.py; URSA_CORPORA (the
corpora are read, never changed: run `fuzz.py --fetch` first); VERICERT.
"""

import argparse
import collections
import concurrent.futures as cf
import datetime
import hashlib
import json
import os
import random
import re
import resource
import shutil
import signal
import statistics
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
FUZZ = os.path.join(ROOT, "ursa", "tests", "fuzz")
sys.path.insert(0, FUZZ)
DIST = os.path.join(ROOT, "_build", "default", "dist")
os.environ.setdefault("CCOMP", os.path.join(DIST, "bin", "ccomp"))
os.environ.setdefault("STDLIB", os.path.join(DIST, "lib", "compcert"))
os.environ.setdefault("URSA_HWGEN", os.path.join(DIST, "bin", "ursa-hwgen"))
import corpus    # noqa: E402
import fuzz      # noqa: E402
import openssl   # noqa: E402

CCOMP, STDLIB, HWGEN = (os.environ[v] for v in ("CCOMP", "STDLIB", "URSA_HWGEN"))
SETTINGS = {
    "default": [],
    "fast": ["-fhw-fast"],
    "inline": ["-fhw-fast", "-fhw-inline", "-fhw-inline-loops"],
}
TIMEOUT = 600


# ------------------------------------------------------------------ helpers

def sh(cmd, cwd, timeout=TIMEOUT, env=None, mem_gb=None):
    """rc (or "timeout"), stdout, stderr; the process group dies on timeout."""
    def limits():
        if mem_gb:
            resource.setrlimit(resource.RLIMIT_AS, (mem_gb << 30, mem_gb << 30))
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env=env, start_new_session=True, preexec_fn=limits)
    try:
        out, err = p.communicate(timeout=timeout)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        rc = "timeout"
    return rc, out.decode(errors="replace"), err.decode(errors="replace")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


class Cache:
    """One JSON object per line; a killed run continues where it stopped."""

    def __init__(self, path):
        self.path, self.d, self.lock = path, {}, threading.Lock()
        if os.path.exists(path):
            for line in open(path):
                try:
                    k, v = json.loads(line)
                    self.d[k] = v
                except ValueError:
                    pass

    def get(self, key, compute):
        if key not in self.d:
            v = compute()
            with self.lock:
                self.d[key] = v
                with open(self.path, "a") as f:
                    f.write(json.dumps([key, v]) + "\n")
        return self.d[key]


# ------------------------------------------------------------- source files

class Unit:
    """A C file of a program and the command that compiles it."""

    def __init__(self, program, domain, src, cmd, env=None, repo=""):
        self.program, self.domain, self.src, self.cmd = program, domain, src, cmd
        self.env, self.repo = dict(os.environ, **(env or {})), repo

    @property
    def rel(self):
        return os.path.relpath(self.src, corpus.CORPORA)

    def compile(self, work, hw, flags, what="-S", extra_env=None):
        """[hw]: the functions in hardware, or None."""
        os.makedirs(work, exist_ok=True)
        f = ["-fno-hardware"] if hw is None else ["-fhardware-functions=" + hw, "-fno-hardware-verilog"] + flags
        env = dict(self.env, **(extra_env or {}))
        out = os.path.join(work, {"-S": "out.s", "-c": "out.o", "-E": "out.i"}[what])
        if "CCOMP_GCC" in env:            # OpenSSL: flags go through the wrapper
            env["CCOMP_ARGS"] = " ".join(["-stdlib", STDLIB] + f)
            cmd = self.cmd + [what, self.src]
        else:
            cmd = self.cmd + f + [what, self.src]
        cmd += ["-o", out]
        rc, o, e = sh(cmd, work, env=env)
        if what == "-E" and rc == 0 and not os.path.exists(out):
            open(out, "w").write(o)
        return rc, e, out


def corpus_units():
    us = []
    for p in corpus.programs():
        for s in fuzz.sources(p):
            us.append(Unit(p.name, p.domain, s, fuzz.ccomp_cmd(p, []), repo=p.repo))
    return us


def openssl_unit(program, src):
    argv = openssl.absolutize(openssl.compile_command(src))
    i = argv.index("-o")
    del argv[i:i + 2]
    argv = [a for a in argv if a != "-c" and not a.endswith(".c")]
    return Unit(program, "openssl", os.path.join(openssl.SRC, src), argv,
                {"CCOMP_GCC": "1", "CCOMP": CCOMP}, repo="openssl")


def openssl_units():
    if not os.path.exists(os.path.join(openssl.BUILD, "libcrypto.a")):
        print("OpenSSL is not built (fuzz.py --openssl --fetch): left out", file=sys.stderr)
        return []
    return [openssl_unit("openssl/" + test, s) for _, test, srcs in openssl.TARGETS for s in srcs]


def functions_of(u, work):
    """(name, static?) of the functions defined in the file, without main."""
    rc, err, obj = u.compile(work, None, [], "-c")
    if rc != 0:
        raise RuntimeError(f"{u.rel}: {err[-300:]}")
    rc, out, _ = sh(["nm", "--defined-only", obj], work)
    fs = []
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and p[1] in "Tt" and p[2] != "main" and not p[2].startswith(("__ursa", "$")):
            fs.append((p[2], p[1] == "t"))
    return sorted(set(fs))


# --------------------------------------------------------------- .kir files

DESIGN = re.compile(r"^\(design\n \(name (\S+)\)", re.M)
UPCALL = re.compile(r'^ \(upcall-desc (\d+) "((?:[^"\\]|\\.)*)"\)\n \(upcall-kind \1 (\S+)\)', re.M)
FLOAT = re.compile(r"[<>=!]f|[-+*/]f\b|float|double|single|absf|negf|\bf\(|fs?\b")


def classify(kind, desc):
    """What the CPU has to do at an upcall site, and for a call, for whom."""
    text = re.sub(r"^\d+:\t", "", desc.replace("\\t", "\t").replace("\\n", "\n").replace('\\"', '"'))
    text = text.split("\n")[0]
    if kind == "call":
        m = re.search(r'(?:tailcall |= )"([^"]*)"\(', text)
        return ("call", m.group(1)) if m else ("indirect", None)
    if kind == "builtin":
        return ("volatile", None) if "volatile " in text else ("builtin", text)
    if kind == "op":
        rhs = text.split(" = ", 1)[1]
        if re.match(r"stack\(", rhs):
            return "addr-frame", None
        if re.match(r"&\S+$|[A-Za-z_]\w* \+ -?\d+ \(long\)$", rhs):   # x + n of a register is no upcall
            return "addr-global", None
        return ("float" if FLOAT.search(rhs) else "op"), rhs
    if kind == "cond":
        return ("float" if FLOAT.search(text) else "op"), text
    return kind.replace("-stack", ""), None


def rtl_shape(path, name, entry):
    """RTL instructions of a function, whether its graph has a cycle, and the
    nodes before the unit's entry point: addresses that the CPU computes
    with the arguments (HWFast's prologue). The .kir lists them as upcall
    sites, but the unit never stops there."""
    text = open(path).read()
    m = re.search(r"^" + re.escape(name) + r"\(.*?\) \{\n(.*?)^\}", text, re.M | re.S)
    if not m:
        raise RuntimeError(f"no RTL of {name}")
    order, succ = [], {}
    items = re.findall(r"^\s*(\d+):\t(.*(?:\n\t\tgoto \d+|\n\tgoto \d+|\n\t\t.*)*)", m.group(1), re.M)
    for i, (n, body) in enumerate(items):
        nxt = int(items[i + 1][0]) if i + 1 < len(items) else None
        targets = [int(x) for x in re.findall(r"goto (\d+)", body)]
        if not targets and not re.match(r"return|tailcall", body):
            targets = [nxt] if nxt else []
        order.append(int(n))
        succ[int(n)] = targets
    first = re.match(r"\s*goto (\d+)\n", m.group(1))
    v, before = int(first.group(1)) if first else order[0], set()
    while v != entry:
        before.add(v)
        v, = succ[v]
    color = {}
    for r in order:                      # iterative depth-first search
        if r in color:
            continue
        color[r], stack = 1, [(r, iter(succ[r]))]
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                color[v] = 2
                stack.pop()
            elif color.get(w) == 1:
                return len(order), True, before
            elif w not in color and w in succ:
                color[w] = 1
                stack.append((w, iter(succ[w])))
    return len(order), False, before


def analyse(u, fn, flags, work):
    """The upcall sites of [fn] compiled alone (or of every function: "*")."""
    shutil.rmtree(work, ignore_errors=True)
    rc, err, _ = u.compile(work, fn, flags, "-S", {"URSA_HWGEN": "/bin/true", "URSA_DUMP_RTL": "1"})
    try:
        if rc != 0:
            return {"error": "timeout" if rc == "timeout" else err.strip()[-300:]}
        kir = [f for f in os.listdir(work) if f.endswith(".kir")]
        if not kir:
            return {}
        text = open(os.path.join(work, kir[0])).read()
        res = {}
        starts = [(m.start(), m.group(1)) for m in DESIGN.finditer(text)] + [(len(text), None)]
        for (a, name), (b, _) in zip(starts, starts[1:]):
            part = text[a:b]
            sites, callees, notes = collections.Counter(), collections.Counter(), collections.Counter()
            entry = int(re.search(r"^ \(entry (\d+)\)", part, re.M).group(1))
            n, loop, before = rtl_shape(os.path.join(work, kir[0][:-4] + ".rtl"), name, entry)
            for m in UPCALL.finditer(part):
                k, what = classify(m.group(3), m.group(2))
                if int(m.group(1)) in before:
                    assert k.startswith("addr-"), (u.rel, name)
                    k = "prologue"
                sites[k] += 1
                if k == "call":
                    callees[what] += 1
                elif what:
                    notes[re.sub(r"\bx\d+\b", "x", what)] += 1
            listed = len(re.search(r"^ \(upcalls(.*)\)$", part, re.M).group(1).split())
            assert listed == sum(sites.values()), (u.rel, name)
            prologue = sites.pop("prologue", 0)
            # requests to the FPU (codes below 256; above are loads): the
            # theorem with the wrappers, ursa_board, leaves these units out
            fpu = any(int(c) < 256 for c in re.findall(r"\(ext (\d+) ", part))
            body = re.sub(r"^ \(unit \d+\)\n", "", part, flags=re.M)
            res[name] = {"sites": dict(sites), "callees": dict(callees), "notes": dict(notes.most_common(5)), "prologue": prologue,
                         "rtl": n, "loop": loop, "fpu": fpu, "hash": hashlib.sha256(body.encode()).hexdigest()[:16]}
        return res
    finally:
        shutil.rmtree(work, ignore_errors=True)


# ------------------------------------------------------------------- static

def libcrypto_index(work):
    """Global function -> source file, over all of libcrypto."""
    rc, out, _ = sh(["nm", "-A", "--defined-only", os.path.join(openssl.BUILD, "libcrypto.a")], work)
    objs = {}
    for d, _, fs in os.walk(openssl.BUILD):
        for f in fs:
            m = re.match(r"libcrypto-(?:lib|shlib)-(.*)\.o$", f)
            if m:
                objs.setdefault(f, os.path.relpath(os.path.join(d, m.group(1) + ".c"), openssl.BUILD))
    ix = {}
    for line in out.splitlines():
        p = line.split(":")[-1].split()
        if len(p) == 3 and p[1] == "T":
            src = objs.get(line.split(":")[1])
            if src and os.path.exists(os.path.join(openssl.SRC, src)):
                ix[p[2]] = src
    return ix


def closure(graph, start, resolve):
    """What is left of [start] if every call to a function whose source is
    known is inlined: reasons -> an example of each."""
    left, seen, stack = {}, {start}, [start]
    index, low, onstack, comp, counter = {}, {}, set(), [], [0]
    edges = {}
    while stack:
        f = stack.pop()
        node = graph(f)
        edges[f] = []
        if node is None:
            left.setdefault("variadic", f[1])
            continue
        for k, n in node["sites"].items():
            if k not in ("call", "addr-global", "addr-frame", "load", "store"):
                left.setdefault(k, f[1])
        for c in node["callees"]:
            g = resolve(f, c)
            if g is None:
                left.setdefault("library", c)
                left.setdefault("libs", [])
                left["libs"] = sorted(set(left["libs"]) | {c})
                continue
            edges[f].append(g)
            if g not in seen:
                seen.add(g)
                stack.append(g)
    # recursion: a cycle in the part of the call graph that was reached
    indeg = collections.Counter(g for f in edges for g in edges[f])
    todo = [f for f in edges if indeg[f] == 0]
    n = 0
    while todo:
        f = todo.pop()
        n += 1
        for g in edges[f]:
            indeg[g] -= 1
            if indeg[g] == 0:
                todo.append(g)
    if n < len(edges):
        left["recursion"] = next(f[1] for f in edges if indeg[f] > 0)
    return left, len(seen)


def cmd_static(args, out):
    cache = Cache(os.path.join(args.work, "static-" + sha(CCOMP)[:12] + ".jsonl"))
    tmp = os.path.join(args.work, "tmp")
    units = corpus_units() + openssl_units()
    if args.only:
        units = [u for u in units if u.program.startswith(tuple(args.only.split(",")))]
    byfile = {(u.program, u.rel): u for u in units}
    n = [0]

    def wd(*key):
        return os.path.join(tmp, hashlib.sha256(repr(key).encode()).hexdigest()[:20])

    def one(u, fn, st):
        def go():
            n[0] += 1
            if n[0] % 200 == 0:
                print(f"  {n[0]} compilations", flush=True)
            return analyse(u, fn, SETTINGS[st], wd(u.program, u.rel, fn, st))
        return cache.get(f"{u.program}|{u.rel}|{fn}|{st}", go)

    with cf.ThreadPoolExecutor(args.j) as pool:
        def names(u):
            def go():
                w = wd(u.program, u.rel, "nm")
                try:
                    return functions_of(u, w)
                except RuntimeError as e:
                    return str(e)
                finally:
                    shutil.rmtree(w, ignore_errors=True)
            return cache.get(f"{u.program}|{u.rel}|nm", go)
        funs = dict(zip(byfile, pool.map(names, units)))
        for k, v in funs.items():
            if isinstance(v, str):
                print("  not compiled in software:", v, file=sys.stderr)
                funs[k] = []
        jobs = [(k, f, st) for k in byfile for f, _ in funs[k] for st in SETTINGS]
        print(f"{len(units)} files, {len(jobs) // 3} functions, {len(jobs)} compilations", flush=True)
        res = dict(zip(jobs, pool.map(lambda j: one(byfile[j[0]], j[1], j[2]), jobs)))

    # --- the call graph, from -fhw-fast (no inlining into the unit)
    defs = {}                                   # program -> name -> file
    for k in byfile:
        for f, static in funs[k]:
            if not static:
                defs.setdefault(k[0], {})[f] = k
    local = {k: {f for f, _ in funs[k]} for k in byfile}
    ossl = libcrypto_index(args.work) if any(u.repo == "openssl" for u in units) else {}

    def file_of(k):                             # libcrypto files outside the targets
        if k not in byfile:
            byfile[k] = openssl_unit(k[0], os.path.relpath(os.path.join(corpus.CORPORA, k[1]), openssl.SRC))
            whole = one(byfile[k], "*", "fast")
            u = byfile[k]
            w = wd(u.program, u.rel, "nm")
            fl = cache.get(f"{u.program}|{u.rel}|nm", lambda: functions_of(u, w))
            local[k] = {f for f, _ in fl}
            res[k] = whole
        return k

    def graph(node):
        k, f = node
        r = res[k, f, "fast"] if (k, f, "fast") in res else res[k]
        if "error" in r:
            raise RuntimeError(f"{node}: {r['error']}")
        return r.get(f)

    def resolve(node, c):
        k = node[0]
        if c in local[k]:
            return k, c
        if c in defs.get(k[0], {}):
            return defs[k[0]][c], c
        if k[0].startswith("openssl/") and c in ossl:
            src = os.path.relpath(os.path.join(openssl.SRC, ossl[c]), corpus.CORPORA)
            return file_of((k[0], src)), c
        return None

    rows, excluded, errors = [], [], []
    for k in list(byfile):
        for f, static in funs.get(k, []):
            r = {st: res[k, f, st] for st in SETTINGS}
            bad = {st: v["error"] for st, v in r.items() if "error" in v}
            if bad:
                errors.append({"program": k[0], "file": k[1], "function": f, "errors": bad})
                continue
            if f not in r["default"]:
                excluded.append([k[0], k[1], f])
                continue
            row = {"program": k[0], "domain": byfile[k].domain, "file": k[1], "function": f,
                   "loop": r["default"][f]["loop"]}
            for st in SETTINGS:
                d = r[st][f]
                row[st] = {x: d[x] for x in ("sites", "callees", "notes", "rtl", "fpu", "hash", "prologue") if d[x] or x == "sites"}
                kinds = collections.Counter()
                for c, m in d["callees"].items():
                    g = resolve((k, f), c)
                    kinds["call-library" if g is None else "call-self" if g == (k, f) else "call-program"] += m
                row[st]["calls"] = dict(kinds)
            left, reached = closure(graph, (k, f), resolve)
            row["closure"] = {"left": left, "functions": reached}
            rows.append(row)
    out["static"] = {"compiler_sha256": sha(CCOMP), "settings": SETTINGS, "functions": rows,
                     "excluded_variadic": excluded, "errors": errors}
    print(f"{len(rows)} functions, {len(excluded)} without a unit (variadic), {len(errors)} errors")


# ----------------------------------------------------------------- vericert

TOKEN = re.compile(r'\s+|"(?:[^"\\]|\\.)*"|\'(?:[^\'\\]|\\.)*\'|[A-Za-z_]\w*|\.?\d[\w.]*|.', re.S)


def as_main(text, fn, others):
    """The preprocessed file, with [fn] as `main`, every other function
    `static inline` (Vericert compiles what main reaches, and handles a call
    only by inlining it), and the old main renamed."""
    toks = TOKEN.findall(re.sub(r"^#.*$", "", text, flags=re.M))
    items, cur, depth, body = [], [], 0, False
    for i, t in enumerate(toks):
        cur.append(t)
        if t in "({[" and len(t) == 1:
            if t == "{" and depth == 0:
                prev = [x for x in cur[:-1] if not x.isspace()]
                body = bool(prev) and prev[-1] == ")"
            depth += 1
        elif t in ")}]" and len(t) == 1:
            depth -= 1
            if depth == 0 and t == "}" and body:
                items.append(cur)
                cur = []
        elif t == ";" and depth == 0:
            items.append(cur)
            cur = []
    items.append(cur)
    names = set(others) | {fn, "main"}
    out = []
    for it in items:
        # the declared function: the first known name followed by "(" at depth 0
        d, who = 0, None
        sig = [x for x in it if not x.isspace()]
        for a, b in zip(sig, sig[1:] + [""]):
            if a in ("(", "{", "["):
                d += 1
            elif a in (")", "}", "]"):
                d -= 1
            elif d == 0 and a in names and b == "(":
                who = a
                break
            elif d == 0 and a in ("=", "typedef"):
                break
        if who is not None:
            j = next(i for i, x in enumerate(it) if x == who)
            head = [x for x in it[:j] if x not in ("static", "inline", "extern", "__inline", "__inline__")]
            it = ([] if who == fn else [" static inline "]) + head + it[j:]
        out += it
    ren = {fn: "main", "main": "ursa_old_main"}
    return "".join(ren.get(t, t) for t in out)


def vericert_one(u, fn, others, work, timeout, vericert):
    shutil.rmtree(work, ignore_errors=True)
    try:
        rc, err, i = u.compile(work, None, [], "-E")
        if rc != 0:
            return {"verdict": "failed", "why": "preprocessor: " + err[-200:]}
        src = os.path.join(work, "f.i")
        open(src, "w").write(as_main(open(i).read(), fn, others))
        flags = ["-fall"]
        rc, o, e = sh([vericert, "-S"] + flags + [src, "-o", os.path.join(work, "f.v")], work, timeout, mem_gb=4)
        if rc == 0:
            v = open(os.path.join(work, "f.v")).read()
            return {"verdict": "accepted", "lines": v.count("\n"),
                    "ok": bool(re.search(r"^module main\b", v, re.M))}
        if rc == "timeout":
            return {"verdict": "timeout"}
        msg = [l for l in (o + e).splitlines() if "error" in l.lower() or "exception" in l.lower()]
        why = (msg[0] if msg else (o + e).strip()[-200:] or f"exit {rc}").replace(work, "")[:300]
        # HLS errors have no line number; errors of the C front end have one
        front = bool(re.match(r"\S*f\.i:\d+|f\.i:\d+", why.strip("/")))
        return {"verdict": "front-end" if front else "rejected", "why": why}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def cmd_vericert(args, out):
    vericert = os.environ["VERICERT"]
    cache = Cache(os.path.join(args.work, "vericert-" + sha(vericert)[:12] + ".jsonl"))
    units = {(u.program, u.rel): u for u in corpus_units() + openssl_units()}
    stat = out["static"]
    names = collections.defaultdict(set)
    for r in stat["functions"]:
        names[r["program"], r["file"]].add(r["function"])
    for p, f, fn in stat["excluded_variadic"]:
        names[p, f].add(fn)
    n = [0]

    def one(r):
        k = (r["program"], r["file"])
        if args.only and not r["program"].startswith(tuple(args.only.split(","))):
            return None

        def go():
            n[0] += 1
            if n[0] % 200 == 0:
                print(f"  {n[0]} runs of Vericert", flush=True)
            w = os.path.join(args.work, "tmp", "v" + hashlib.sha256(repr((k, r["function"])).encode()).hexdigest()[:20])
            return vericert_one(units[k], r["function"], names[k] - {r["function"]}, w, args.timeout, vericert)
        return cache.get("|".join(k + (r["function"], str(args.timeout))), go)

    with cf.ThreadPoolExecutor(args.j) as pool:
        res = list(pool.map(one, stat["functions"]))
    out["vericert"] = {"sha256": sha(vericert), "timeout_s": args.timeout, "results": res}
    print(collections.Counter(v["verdict"] for v in res if v))


# --------------------------------------------------------------------- run

# About 30 programs, over all domains. Chosen for a short run, not for
# their upcalls; of a program with more than MAX_FUNCS functions, a
# random sample (seeded with the program's name) is taken.
SAMPLE = ["crypto/sha256", "crypto/aes", "crypto/tiny-aes", "crypto/monocypher", "crypto/ndes",
          "compcert/sha3", "flight/rosace-th1", "space/debie", "automotive/lift", "automotive/statemate",
          "dsp/fir2dim", "dsp/iir", "dsp/adpcm_enc", "dsp/fft", "dsp/gsm_dec",
          "multimedia/huff_dec", "multimedia/jfdctint", "multimedia/cjpeg_wrbmp",
          "control/petrinet", "networking/dijkstra", "general/anagram",
          "kernel/bsort", "kernel/quicksort", "kernel/matrix1", "kernel/cubic", "kernel/recursion",
          "compcert/fib", "compcert/binarytrees", "compcert/qsort", "compcert/lists", "compcert/nbody"]
MAX_FUNCS = 12


def hwgen_wrapper(argv):
    """ursa-hwgen, then count in the simulation model: the calls that made
    an upcall, those that made one other than for an address, and the
    upcalls by instruction."""
    rc = subprocess.run([os.environ["URSA_REAL_HWGEN"]] + argv).returncode
    if rc != 0:
        return rc
    path = os.path.join(argv[argv.index("-o") + 1], "ursa_sim.cpp")
    kir, s = open(argv[0]).read(), open(path).read()

    def sub(pat, rep, count=1):
        nonlocal s
        s, n = re.subn(pat, rep, s)
        if n != count:
            raise SystemExit(f"fallback.py: the model has {n} matches of {pat}")
    units = re.findall(r'ursa_register\(\d+, "([^"]*)", (\w+)_read', s)
    sub(r"#include <chrono>", "#include <chrono>\n#include <vector>")
    sub(r"struct ursa_unit_stats \{", "struct ursa_unit_stats {\n  std::uint64_t with_upcall = 0, with_real = 0;"
        " std::vector<char>& active = *new std::vector<char>;"
        # never freed: the statistics are written at exit
        " std::map<std::uint64_t, std::uint64_t>& pcs = *new std::map<std::uint64_t, std::uint64_t>;")
    sub(r'"\\"sim_ns\\": %llu, ', r'"\\"with_upcall\\": %llu, \\"with_real\\": %llu, \\"sim_ns\\": %llu, ')
    sub(r"\(unsigned long long\)s\.sim_ns,", "(unsigned long long)s.with_upcall, (unsigned long long)s.with_real, "
        "(unsigned long long)s.sim_ns,")
    sub(r'std::fprintf\(f, "\}"\);\n    if \(!s\.pc_cycles',
        r'std::fprintf(f, "}, \\"upcall_nodes\\": {"); { bool f2 = true; for (auto& x : s.pcs) { '
        r'std::fprintf(f, "%s\\"%llu\\": %llu", f2 ? "" : ", ", (unsigned long long)x.first, (unsigned long long)x.second); '
        r'f2 = false; } }\n    std::fprintf(f, "}");\n    if (!s.pc_cycles')
    parts = {m.group(1): m.end() for m in DESIGN.finditer(kir)}
    ends = sorted(parts.values()) + [len(kir)]
    for name, m in units:
        part = kir[parts[name]:ends[ends.index(parts[name]) + 1]]
        addr = [x.group(1) for x in UPCALL.finditer(part) if classify(x.group(3), x.group(2))[0].startswith("addr-")]
        test = " && ".join(["pc != " + a for a in addr]) or "true"
        # a stack: a unit can be started again while it waits for the CPU
        sub(rf"\b{m}_stats\.starts\+\+;", f"{{ {m}_stats.starts++; {m}_stats.active.push_back(0); }}")
        sub(rf"if \(st == 2\) \{{ {m}_stats\.upcalls\+\+; ({m}_stats\.kinds\[{m}_kind\((u\.get\(\d+\))\)\]\+\+;)",
            rf"if (st == 3 && !{m}_stats.active.empty()) {m}_stats.active.pop_back();\n"
            rf"    if (st == 2) {{ {m}_stats.upcalls++; \1 std::uint64_t pc = \2; {m}_stats.pcs[pc]++; "
            rf"char& a = {m}_stats.active.back(); if (!(a & 1)) {{ a \|= 1; {m}_stats.with_upcall++; }} "
            rf"if (!(a & 2) && ({test})) {{ a \|= 2; {m}_stats.with_real++; }}".replace("\\|", "|"))
    open(path, "w").write(s)
    return 0


def run_one(prog, fn, st, ref, work):
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    try:
        wrapper = os.path.join(work, "hwgen.sh")
        with open(wrapper, "w") as f:
            f.write(f'#!/bin/sh\nexec {sys.executable} {os.path.abspath(__file__)} hwgen-wrapper "$@"\n')
        os.chmod(wrapper, 0o755)
        env = dict(os.environ, URSA_HWGEN=wrapper, URSA_REAL_HWGEN=HWGEN)
        rc, o, e = sh(fuzz.ccomp_cmd(prog, ["-fhardware-functions=" + fn, "-fno-hardware-verilog"] + SETTINGS[st])
                      + fuzz.sources(prog) + ["-o", "prog"] + prog.ldflags, work, env=env)
        if rc != 0:
            return {"status": "build " + ("timeout" if rc == "timeout" else "failed"), "why": (o + e)[-300:]}
        stats = os.path.join(work, "stats.json")
        r, o, _ = execute(prog, work, dict(os.environ, URSA_STATS=stats))
        if r == "timeout":
            return {"status": "run timeout"}
        if r < 0:
            return {"status": f"crashed (signal {-r})"}
        if ref != (r, hashlib.sha256(o.encode()).hexdigest()):
            return {"status": "wrong output"}
        if not os.path.exists(stats):
            return {"status": "not called"}      # no unit was ever started
        kinds, tot = collections.Counter(), collections.Counter()
        desc = {}
        for f in os.listdir(work):
            if f.endswith(".kir"):
                text = open(os.path.join(work, f)).read()
                for part in text.split("(design\n")[1:]:
                    name = re.match(r" \(name (\S+)\)\n \(unit (\d+)\)", part)
                    desc[int(name.group(2))] = {m.group(1): classify(m.group(3), m.group(2))[0]
                                                for m in UPCALL.finditer(part)}
        for u in json.load(open(stats))["units"]:
            for k in ("starts", "upcalls", "with_upcall", "with_real"):
                tot[k] += u[k]
            for pc, c in u["upcall_nodes"].items():
                kinds[desc[u["id"]][pc]] += c
        if tot["starts"] == 0:
            return {"status": "not called"}
        return {"status": "ok", **tot, "kinds": dict(kinds)}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def execute(prog, work, env):
    cwd = os.path.join(corpus.CORPORA, prog.repo, prog.rundir) if prog.rundir else work
    return sh([os.path.join(work, "prog")] + prog.args, cwd, 120, env)


def cmd_run(args, out):
    key = hashlib.sha256((sha(CCOMP) + sha(HWGEN)).encode()).hexdigest()[:12]
    cache = Cache(os.path.join(args.work, "run-" + key + ".jsonl"))
    progs = {p.name: p for p in corpus.programs()}
    names = args.only.split(",") if args.only else SAMPLE
    funs = collections.defaultdict(set)
    for r in out["static"]["functions"]:
        funs[r["program"]].add(r["function"])
    tmp = os.path.join(args.work, "tmp")

    def reference(name):
        def go():
            w = os.path.join(tmp, "ref-" + name.replace("/", "-"))
            os.makedirs(w, exist_ok=True)
            rc, o, e = sh(fuzz.ccomp_cmd(progs[name], ["-fno-hardware"]) + fuzz.sources(progs[name])
                          + ["-o", "prog"] + progs[name].ldflags, w)
            if rc != 0:
                raise SystemExit(f"{name}: {e[-300:]}")
            r, o, _ = execute(progs[name], w, None)
            shutil.rmtree(w)
            return [r, hashlib.sha256(o.encode()).hexdigest()]
        return tuple(cache.get(name + "|ref", go))

    jobs, sampled = [], {}
    for name in names:
        fs = sorted(funs[name])
        pick = sorted(random.Random(name).sample(fs, MAX_FUNCS)) if len(fs) > MAX_FUNCS else fs
        sampled[name] = [len(pick), len(fs)]
        jobs += [(name, f, st) for f in pick for st in SETTINGS]
    print(f"{len(names)} programs, {len(jobs)} builds", flush=True)
    n = [0]

    def one(j):
        def go():
            n[0] += 1
            if n[0] % 50 == 0:
                print(f"  {n[0]} runs", flush=True)
            w = os.path.join(tmp, "r" + hashlib.sha256(repr(j).encode()).hexdigest()[:20])
            return run_one(progs[j[0]], j[1], j[2], reference(j[0]), w)
        return cache.get("|".join(j), go)
    for name in names:
        reference(name)
    with cf.ThreadPoolExecutor(args.j) as pool:
        res = list(pool.map(one, jobs))
    rows = {}
    for (name, f, st), r in zip(jobs, res):
        rows.setdefault((name, f), {"program": name, "function": f})[st] = r
    out["run"] = {"sampled_of": sampled, "functions": list(rows.values())}
    print(collections.Counter(r["status"] for r in res))


# ------------------------------------------------------------------- report

# Library functions, by what an HLS compiler would need for them.
PURE = re.compile(r"mem(cpy|set|move|cmp|chr)$|str(n?cpy|n?cmp|n?cat|len|r?chr|str|c?spn|pbrk)$|__compcert_|"
                  r"(sin|cos|tan|a(sin|cos|tan)2?|exp|log|log2|log10|pow|sqrt|fabs|floor|ceil|fmod|modf|ldexp|frexp|"
                  r"atan2|abs|labs)f?$|to(upper|lower)$|is(alpha|digit|space|alnum|upper|lower|print)$|__ctype_b_loc$|"
                  r"ato[ilf]$|htonl$|ntohl$|__builtin_")
HEAP = {"malloc", "calloc", "realloc", "free"}
ADDR = {"addr-global", "addr-frame"}


def lib_class(f):
    return "pure" if PURE.match(f) else "heap" if f in HEAP else "system"


def left_class(left):
    """The strongest reason of a function that full inlining leaves with
    upcalls. The first three no HLS compiler gets rid of by compiling more
    source; the others are limits of Ursa's units, or need the source of a
    library function."""
    libs = {lib_class(f) for f in left.get("libs", [])}
    if "system" in libs:
        return "system"
    if {"indirect", "recursion", "variadic"} & set(left):
        return "indirect"
    if "heap" in libs:
        return "heap"
    if "volatile" in left or "builtin" in left:
        return "volatile"
    if "float" in left or "op" in left:
        return "op"
    return "pure" if libs else "none"


LEFT = [("none", "none"), ("pure", "only library functions that compute (memcpy, strlen, sin)"),
        ("op", "operations missing in Ursa's units (single comparisons, some divisions)"),
        ("volatile", "volatile accesses, builtins"),
        ("heap", "malloc, free"), ("indirect", "function pointers, recursion, variadic functions"),
        ("system", "other library functions (input and output, exit, time)")]


def table(head, rows):
    print("| " + " | ".join(head) + " |\n|" + "---|" * len(head))
    for r in rows:
        print("| " + " | ".join(str(x) for x in r) + " |")
    print()


def cmd_report(args):
    d = json.load(open(args.file))
    allf = d["static"]["functions"]
    ver = d.get("vericert", {}).get("results") or [None] * len(allf)
    seen, fs = set(), []
    for r, v in zip(allf, ver):         # the five ROSACE threads share their code
        key = (r["function"], r["default"]["hash"], r["fast"]["hash"], r["inline"]["hash"])
        if key not in seen:
            seen.add(key)
            fs.append((r, v))
    print(f"{len(allf)} functions, {len(fs)} distinct; {sum(r['loop'] for r, _ in fs)} with a loop; "
          f"{len(d['static']['excluded_variadic'])} variadic left out, {len(d['static']['errors'])} not compiled.\n")
    doms = [x for x, _ in collections.Counter(r["domain"] for r, _ in fs).most_common()]

    def real(r, st):
        return {k: n for k, n in r[st]["sites"].items() if k not in ADDR}
    print("Functions without upcall sites (in parentheses: also those with only addresses):\n")
    rows = []
    for dom in doms + [None]:
        g = [r for r, _ in fs if dom in (None, r["domain"])]
        row = [dom or "**all**", len(g)]
        for st in SETTINGS:
            row.append(f"{sum(not r[st]['sites'] for r in g)} ({sum(not real(r, st) for r in g)})")
        row.append(sum(left_class(r["closure"]["left"]) == "none" for r in g))
        row.append(sum(left_class(r["closure"]["left"]) in ("system", "indirect", "heap") for r in g))
        rows.append(row)
    table(["domain", "functions"] + list(SETTINGS) + ["all calls inlined", "heap, indirect or system"], rows)

    print("Functions with at least one site of a kind:\n")
    kinds = [("load", "load"), ("store", "store"), ("call-library", "call of a library function"),
             ("call-program", "call of a function of the program"), ("call-self", "call of itself"),
             ("indirect", "indirect call"), ("volatile", "volatile access"), ("builtin", "other builtin"),
             ("float", "floating point"), ("op", "other operation"), ("addr", "address of a global or of the frame")]

    def has(r, st, k):
        if k == "addr":
            return bool(ADDR & set(r[st]["sites"]))
        return k in r[st]["sites"] or k in r[st]["calls"]
    rows = [[t] + [sum(has(r, st, k) for r, _ in fs) for st in SETTINGS] for k, t in kinds]
    table(["kind"] + list(SETTINGS), rows)
    print("RTL instructions, median: " + ", ".join(
        f"{st} {statistics.median(r[st]['rtl'] for r, _ in fs):.0f}" for st in SETTINGS) + "\n")

    print("What is left if every call to a function with known source is inlined:\n")
    c = collections.Counter(left_class(r["closure"]["left"]) for r, _ in fs)
    lp = collections.Counter(left_class(r["closure"]["left"]) for r, _ in fs if r["loop"])
    inl = collections.Counter(left_class(r["closure"]["left"]) for r, _ in fs if real(r, "inline"))
    own = collections.Counter()
    for r, _ in fs:
        me = dict(r["fast"]["sites"])
        libs = [f for f in r["fast"].get("callees", {}) if f in r["closure"]["left"].get("libs", [])]
        cls = left_class({**me, "libs": libs, **({"recursion": 1} if "call-self" in r["fast"]["calls"] else {})})
        if cls == left_class(r["closure"]["left"]):
            own[cls] += 1
    table(["strongest reason", "functions", "of which with a loop", "of which upcalls with `inline`", "itself, not a callee"],
          [[t, c[k], lp[k], inl[k], own[k] if k != "none" else ""] for k, t in LEFT])
    libs = collections.Counter(f for r, _ in fs for f in r["closure"]["left"].get("libs", []))
    for cls in ("pure", "heap", "system"):
        print(f"{cls}: " + ", ".join(f"{f} {n}" for f, n in libs.most_common() if lib_class(f) == cls))
    print()

    vs = [(r, v) for r, v in fs if v]
    if vs:
        print(f"Vericert ({d['vericert']['timeout_s']} s per function):\n")
        cols = ["accepted", "rejected", "crash", "front-end", "timeout", "failed"]

        def verdict(v):
            return "crash" if v["verdict"] == "rejected" and "exception" in v["why"] else v["verdict"]
        rows = []
        for dom in doms + [None]:
            g = collections.Counter(verdict(v) for r, v in vs if dom in (None, r["domain"]))
            rows.append([dom or "**all**", sum(g.values())] + [g[x] for x in cols])
        table(["domain", "functions"] + cols, rows)
        why = collections.Counter(re.sub(r"^\S*f\.i: error: In function \S+: ", "", v["why"])[:90]
                                  for r, v in vs if verdict(v) in ("rejected", "crash"))
        table(["first error", "functions"], why.most_common(20))
        rows = []
        for k, t in LEFT:
            g = collections.Counter(verdict(v) for r, v in vs if left_class(r["closure"]["left"]) == k)
            rows.append([t, sum(g.values())] + [g[x] for x in cols])
        table(["left after full inlining", "functions"] + cols, rows)
        acc = [r for r, v in vs if v["verdict"] == "accepted"]
        print(f"accepted: {sum(not r['default']['sites'] for r in acc)} without loads, stores or calls, "
              f"{sum(r['loop'] for r in acc)} with a loop, median "
              f"{statistics.median([r['default']['rtl'] for r in acc] or [0]):.0f} RTL instructions\n")

    if "run" in d:
        report_run(d, {(r["program"], r["function"]): r for r in allf})
    return 0


def report_run(d, static):
    rows = d["run"]["functions"]
    print(f"Executed: {len(d['run']['sampled_of'])} programs, {len(rows)} functions\n")
    print({st: dict(collections.Counter(r[st]["status"] for r in rows)) for st in SETTINGS}, "\n")
    ok = [r for r in rows if all(r[st]["status"] == "ok" for st in SETTINGS)]

    def share(r, st):
        return r[st]["with_upcall"] / r[st]["starts"]
    out = []
    for st in SETTINGS:
        sh_ = [share(r, st) for r in ok]
        out.append([st, len(ok), sum(x == 0 for x in sh_), sum(0 < x < 1 for x in sh_), sum(x == 1 for x in sh_),
                    f"{100 * statistics.mean(sh_):.0f}%",
                    f"{statistics.median(r[st]['upcalls'] / r[st]['starts'] for r in ok):.3g}",
                    f"{sum(r[st]['with_upcall'] for r in ok)} of {sum(r[st]['starts'] for r in ok)}"])
    table(["setting", "functions called", "no call makes an upcall", "some do", "every call does",
           "calls with an upcall, mean over functions", "upcalls per call, median", "calls with an upcall, sum"], out)
    out = []
    for st in SETTINGS:
        k = collections.Counter()
        for r in ok:
            for x, n in r[st]["kinds"].items():
                k[x] += n
        out.append([st, sum(k.values())] + [k[x] for x in ("load", "store", "call", "indirect", "volatile", "builtin",
                                                           "float", "op", "addr-global", "addr-frame")])
    table(["setting", "upcalls", "load", "store", "call", "indirect", "volatile", "builtin", "float", "op",
           "address of a global", "of the frame"], out)
    print("Functions with upcall sites under `inline` that some call or every call does not reach:\n")
    out = []
    for r in ok:
        s = static[r["program"], r["function"]]["inline"]
        if s["sites"] and share(r, "inline") < 1:
            x = r["inline"]
            out.append([r["program"], r["function"], x["starts"], x["with_upcall"], x["upcalls"], s["sites"]])
    table(["program", "function", "calls", "with an upcall", "upcalls", "sites"], out)
    print("By program, `inline`:\n")
    out = []
    for p, (n, of) in d["run"]["sampled_of"].items():
        g = [r["inline"] for r in ok if r["program"] == p]
        if g:
            out.append([p, f"{n} of {of}", len(g), sum(x["with_upcall"] == 0 for x in g),
                        f"{100 * statistics.mean(x['with_upcall'] / x['starts'] for x in g):.0f}%",
                        f"{statistics.median(x['upcalls'] / x['starts'] for x in g):.3g}"])
    table(["program", "functions tried", "called", "of these never an upcall", "calls with an upcall, mean",
           "upcalls per call, median"], out)


def main():
    if sys.argv[1:2] == ["hwgen-wrapper"]:
        return hwgen_wrapper(sys.argv[2:])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["static", "vericert", "run", "report"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--work", default="/tmp/ursa-fallback")
    ap.add_argument("--only", default="", help="comma-separated program names (prefix match)")
    ap.add_argument("--timeout", type=int, default=60, help="of one run of Vericert, in seconds")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    if args.cmd == "report":
        return cmd_report(args)
    args.work = os.path.abspath(args.work)
    os.makedirs(os.path.join(args.work, "tmp"), exist_ok=True)
    path = args.out or os.path.join(HERE, "results", f"fallback-{datetime.date.today().isoformat()}.json")
    out = json.load(open(path)) if os.path.exists(path) else {"format": "ursa-fallback-1"}
    out["date"] = datetime.datetime.now().isoformat(timespec="seconds")
    {"static": cmd_static, "vericert": cmd_vericert, "run": cmd_run}[args.cmd](args, out)
    with open(path, "w") as f:
        json.dump(out, f, indent=0)
        f.write("\n")
    print("results:", path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
