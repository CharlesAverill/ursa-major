#!/usr/bin/env python3
"""The functions of fallback.py, unchanged, given to Bambu (docs/evaluation.md §9).

  unchanged.py accept  [-j N] [--pilot N]   does Bambu (and Ursa Major) take it?
  unchanged.py meaning [-j N]               what an accepted circuit leaves out
  unchanged.py run     [-j N] [--sample N]  co-simulation against software
  unchanged.py glue    [-j N]               the runs again, with a script's glue
                                            for global variables
  unchanged.py report  FILE.json            the tables, as Markdown

Each command adds its part to the result file (--out), and keeps what it
computed in --work, so a killed run continues.

Environment: CCOMP, STDLIB as for fuzz.py; URSA_CORPORA; BAMBU_HLS (its usr/
directory); OSS_CAD (Verilator).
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
import shutil
import statistics
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fallback as fb                                                # noqa: E402

BASE = os.path.join(HERE, "results", "fallback-2026-12-23.json")     # the functions
URSA_FLAGS = ["-fhw-fast", "-fhw-inline", "-fhw-inline-loops"]
BAMBU = ["-O2", "-m64", "--addr-bus-bitsize=64"]
BAMBU2 = ["-O1", "-m64", "--addr-bus-bitsize=64", "--memory-allocation-policy=NO_BRAM"]
TOP = "unchanged_top"
MATH = re.compile(r"(a?(sin|cos|tan)h?|atan2|exp2?|expm1|log(2|10|1p)?|pow|sqrt|cbrt|hypot|fabs|floor|ceil|fmod|modf|"
                  r"ldexp|frexp|round|trunc|rint|remainder|scalbn|copysign|fmax|fmin)[fl]?")
ANSI = re.compile(r"\x1b\[[0-9;]*m")


def bambu_env():
    h, oss = os.environ["BAMBU_HLS"], os.environ["OSS_CAD"]
    return dict(os.environ, BAMBU_HLS=h, BAMBU_HLS_BACKEND_PATH=h,
                PATH=":".join([h + "/bin", h + "/compilers/clang-16/bin", oss + "/bin", os.environ["PATH"]]),
                LD_LIBRARY_PATH=h + "/lib/panda:" + h + "/lib32")


def distinct(d):
    """The 1573 functions of §8, with Vericert's verdict."""
    seen, fs = set(), []
    for r, v in zip(d["static"]["functions"], d["vericert"]["results"]):
        key = (r["function"], r["default"]["hash"], r["fast"]["hash"], r["inline"]["hash"])
        if key not in seen:
            seen.add(key)
            fs.append(dict(r, vericert=v["verdict"]))
    return fs


class Corpus:
    def __init__(self, work):
        self.d, self.work, self.mods, self.lock = json.load(open(BASE)), work, {}, threading.Lock()
        self.fs = distinct(self.d)
        self.units = {(u.program, u.rel): u for u in fb.corpus_units() + fb.openssl_units()}
        self.byname = collections.defaultdict(dict)       # program -> function -> rows
        for r in self.d["static"]["functions"]:
            self.byname[r["program"]].setdefault(r["function"], []).append(r)
        self.ossl = fb.libcrypto_index(work)

    def files(self, r):
        """The other files that a function needs, by the calls of §8."""
        prog, me = self.byname[r["program"]], r["file"]
        out, seen, todo = [], {r["function"]}, [r]
        while todo:
            x = todo.pop()
            for c in x["fast"].get("callees", {}):
                if c in seen:
                    continue
                seen.add(c)
                ys = prog.get(c, [])
                y = next((y for y in ys if y["file"] == x["file"]), ys[0] if ys else None)
                f = y["file"] if y else self.ossl_file(r, c)
                if y:
                    todo.append(y)
                if f and f != me and f not in out:
                    out.append(f)
        for f in self.data_files(r):
            if f != me and f not in out:
                out.append(f)
        return out

    def modules_of(self, r, files):
        """What the functions of these files do with variables, the variables,
        and the file that defines each."""
        with self.lock:
            k = tuple(files)
            if k not in self.mods:
                fun, glob, where = {}, {}, {}
                w = os.path.join(self.work, "tmp", "data")
                for f in files:
                    os.makedirs(w, exist_ok=True)
                    a, b = modules(self, r, [f], w)
                    shutil.rmtree(w, ignore_errors=True)
                    fun.update(a)
                    for n, v in b.items():
                        if n not in glob or glob[n]["extern"]:
                            glob[n] = v
                        if not v["extern"]:
                            where.setdefault(n, f)
                self.mods[k] = fun, glob, where
            return self.mods[k]

    def data_files(self, r):
        """The files of the program that define the variables it uses."""
        if r["program"].startswith("openssl/"):
            return []
        files = [os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(program(r))]
        if len(files) < 2:
            return []
        fun, glob, where = self.modules_of(r, files)
        me = next((n for n in (r["file"] + ":" + r["function"], r["function"]) if n in fun), None)
        return sorted({where[n] for n in reach(fun, glob, [me]) if n in where}) if me else []

    def ossl_file(self, r, name):
        if r["program"].startswith("openssl/") and name in self.ossl:
            return os.path.relpath(os.path.join(fb.openssl.SRC, self.ossl[name]), fb.corpus.CORPORA)
        return None

    def file_of(self, r, name):
        ys = self.byname[r["program"]].get(name)
        return ys[0]["file"] if ys else self.ossl_file(r, name)

    def unit(self, program, rel):
        if (program, rel) not in self.units:
            self.units[program, rel] = fb.openssl_unit(
                program, os.path.relpath(os.path.join(fb.corpus.CORPORA, rel), fb.openssl.SRC))
        return self.units[program, rel]

    def preprocessed(self, r, rel, work, n):
        """ccomp -E of a file, without line markers. A `main` can't stay in two files."""
        d = os.path.join(work, f"pp{n}")
        rc, err, i = self.unit(r["program"], rel).compile(d, None, [], "-E")
        if rc != 0:
            raise RuntimeError("preprocessor: " + err[-200:])
        text = re.sub(r"^#(?!pragma).*$", "", open(i).read(), flags=re.M)
        out = os.path.join(work, f"f{n}.c")
        open(out, "w").write(text)
        return out


# ------------------------------------------------------------------ wrapper

def signature(src, fn, work):
    """(return type, [parameter types]) as clang prints them, and which of
    them are structures."""
    rc, o, e = fb.sh(["clang-16", "-fsyntax-only", "-w", "-Xclang", "-ast-dump=json", "-Xclang",
                      "-ast-dump-filter=" + fn, src], work, 60, bambu_env())
    dec, i, best = json.JSONDecoder(), 0, None
    while True:
        i = o.find("{", i)
        if i < 0:
            break
        node, i = dec.raw_decode(o, i)
        if node.get("kind") == "FunctionDecl" and node.get("name") == fn:
            has = any(x.get("kind") == "CompoundStmt" for x in node.get("inner", []))
            if best is None or has:
                best = node
    if best is None:
        raise RuntimeError("no declaration of " + fn)

    def ty(t):
        return t["qualType"], t.get("desugaredQualType", t["qualType"])
    params = [ty(p["type"]) for p in best.get("inner", []) if p.get("kind") == "ParmVarDecl"]
    q = best["type"]["qualType"]
    # the type before the parameter list; a function pointer result is not handled
    ret = q[:q.index("(")].strip()
    if ret.endswith("("):
        raise RuntimeError("return type " + q)
    return ret, params


def wrapper(src, fn, work, low=False):
    """C text of [TOP]: pointers and structures go through `unsigned char *`.
    (Integers would do in C, but Bambu then loses some of the stores.)"""
    ret, params = signature(src, fn, work)
    ps, args = [], []

    def kind(k, t):                             # 5: pointer, 12: structure
        f = os.path.join(work, "kind.c")
        open(f, "w").write(open(src).read() + f"\n_Static_assert(__builtin_classify_type(*({t} *)0) == {k}, \"\");\n")
        return fb.sh(["clang-16", "-fsyntax-only", "-w", f], work, 60, bambu_env())[0] == 0
    for i, (q, dq) in enumerate(params):
        plain = re.sub(r"\b(const|volatile|restrict)\b", "", dq).strip()
        q1 = re.sub(r"\s*\b(const|volatile|restrict)$", "", q)
        if "*" in dq:
            ps.append(f"unsigned char *p{i}")
            args.append(f"({q1})p{i}")
        elif re.match(r"(struct|union) ", plain) or not scalar(dq) and (kind(12, q1) or kind(13, q1)):
            ps.append(f"unsigned char *p{i}")
            args.append(f"*({q1} *)p{i}")
        else:
            ps.append(f"{(scalar(dq) or 'int') if low else q1} p{i}")
            args.append(f"p{i}")
    call = f"{fn}({', '.join(args)})"

    if ret == "void":
        body, rt = call + ";", "void"
    elif "*" in ret or kind(5, ret):
        body, rt = f"return (unsigned long){call};", "unsigned long"
    else:
        if not kind(12, ret) and not kind(13, ret):
            body, rt = f"return {call};", ret
        else:
            ps.insert(0, "unsigned char *ret")
            body, rt = f"*({ret} *)ret = {call};", "void"
    return {"text": f"\n{rt} {TOP}({', '.join(ps) or 'void'}) {{ {body} }}\n", "params": params, "ret": ret,
            "rt": rt, "ps": ps}


# ------------------------------------------------------------------- accept

INST = re.compile(r"^\s{2,}(\\?[A-Za-z_]\w*)\s+(?:#\(|[A-Za-z_\\][\w]*\s*\()", re.M)
KEYWORDS = set("module function task if else begin end case casez for while always assign wire reg input output inout "
               "parameter localparam generate endgenerate genvar integer initial posedge negedge or return automatic "
               "import export real logic signed default int assert and or not nand nor xor xnor buf".split())


def netlist(d, top):
    """Checks the Verilog that Bambu wrote: the module of [top], every
    instantiated module defined; the modules that act in simulation only."""
    texts = [open(os.path.join(d, f)).read() for f in sorted(os.listdir(d)) if f.endswith(".v")]
    mods = {}
    for t in texts:
        for m in re.finditer(r"^module\s+(\S+?)\s*[(#;](.*?)^endmodule", t, re.M | re.S):
            mods[m.group(1)] = m.group(2)
    if top not in mods:                          # Bambu collapses underscores
        top = re.sub("_+", "_", top)
    if top not in mods:
        return {"error": "no module of the function"}
    seen, todo, missing = set(), [top], set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        for x in INST.findall(mods[m]):
            if x in KEYWORDS or x.startswith("end"):
                continue
            if x in mods:
                todo.append(x)
            else:
                missing.add(x)
    sim = []
    for m in seen:
        off = "".join(re.findall(r"synthesis translate_off(.*?)synthesis translate_on", mods[m], re.S))
        if re.search(r'import "DPI-C"|\$f?write|\$finish|\$fopen', off):
            sim.append(m)
    ops = [o for m in sim for o in re.findall(r"\bsel_(\w+?)\b", mods[m]) if not o.startswith("builtin")]
    return {"missing": sorted(missing), "sim_only": sorted(sim), "sim_ops": sorted(set(ops)),
            "functions": sorted(re.sub(r"^controller_", "", m) for m in seen if m.startswith("controller_")),
            "lines": sum(t.count("\n") for t in texts)}


def reason(log):
    """The first error of Bambu, and a class."""
    log = ANSI.sub("", log)
    pats = [("missing function", r"does not exist a functional unit in the resource library: (.*?) in vertex"),
            ("front end", r"^\S+\.c:\d+:\d+: (error: .*)"),
            ("interface", r"(Top function .*? by value|Unable to infer the .*? of parameter '.*?')"),
            ("opaque structure", r"(RequireCompleteType)"),
            ("static function", r"File not found: \S*(external-symbols.txt)|(Function \S+ not found in IR)"),
            ("pointer result", r"(get_ret_node.*failed)"),
            ("tool crash", r"([^ ]*:\d+: .*Assertion .* failed|Segmentation fault|Illegal instruction|Aborted|PLEASE submit a bug report)"),
            ("recursion", r"(Recursive functions not yet supported.*)"),
            ("variadic", r"(function \S+ is varargs)"),
            ("type", r"(not supported precision \d+)"),
            ("internal error", r"error -> (.*)|^(.*(?:rror|xception|assert).*)")]
    for k, p in pats:
        ms = [next(g for g in m.groups() if g is not None) for m in re.finditer(p, log, re.M)]
        if ms:
            if k == "front end" and "by value" in ms[0]:
                k = "interface"
            if k == "tool crash" and "Assertion" not in ms[0]:
                ms = [" ".join(re.findall(r"^\d+\.\t(?!Program)(.*)", log, re.M))[-250:] or ms[0]]
            return k, sorted(set(ms))[:12] if k == "missing function" else ms[0][:300]
    return "other", log.strip()[-300:]


def bambu_run(srcs, top, flags, d, timeout):
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    t = datetime.datetime.now()
    rc, o, e = fb.sh(["bambu"] + srcs + ["--top-fname=" + top] + flags, d, timeout, bambu_env(), mem_gb=6)
    r = {"s": round((datetime.datetime.now() - t).total_seconds(), 1), "rc": rc}
    if rc == 0:
        n = netlist(d, top)
        if n.get("error") or n["missing"]:
            r.update(verdict="refused", cls="no complete netlist", why=n.get("error") or n["missing"])
        else:
            r.update(verdict="accepted", **n)
    elif rc == "timeout":
        r.update(verdict="timeout")
    else:
        k, w = reason(o + "\n" + e)
        if k == "other" and isinstance(rc, int) and rc < 0:
            k, w = "tool crash", f"signal {-rc}"
        r.update(verdict="refused", cls=k, why=w)
    return r


def slice_file(src, roots, out):
    """The file without the functions, prototypes and initialized variables
    that [roots] don't reach. Returns the names that are used."""
    toks = fb.TOKEN.findall(open(src).read())
    items, cur, depth, body = [], [], 0, False
    for t in toks:                               # as in fallback.as_main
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

    def name(it):
        """Of a function or an initialized variable; None: always kept."""
        sig = [x for x in it if not x.isspace()]
        while sig[:1] in (["__extension__"], [";"]):
            sig = sig[1:]
        if not sig or sig[0] in ("typedef", "#", "_Static_assert"):
            return None
        d, prev = 0, None
        for i, t in enumerate(sig):
            if t in ("(", "{", "["):
                if d == 0 and t == "(" and prev not in (None, "__attribute__", "__attribute", "__asm__", "_Alignas") \
                        and re.match(r"[A-Za-z_]\w*$", prev) and prev not in ("int", "void", "char", "long", "unsigned"):
                    return prev
                if d == 0 and t == "[" and "=" in sig:
                    return prev
                d += 1
            elif t in (")", "}", "]"):
                d -= 1
            elif d == 0 and t == "=":
                return prev
            elif d == 0 and t == ",":
                return None
            if d == 0:
                prev = t
        return None
    named, always, used = collections.defaultdict(list), [], set(roots)
    for i, it in enumerate(items):
        n = name(it)
        if n is None:
            always.append(i)
        else:
            named[n].append(i)
    keep, todo = set(always), list(roots)
    while todo:
        n = todo.pop()
        for i in named.get(n, []):
            if i not in keep:
                keep.add(i)
                for t in items[i]:
                    if t not in used:
                        used.add(t)
                        todo.append(t)
    open(out, "w").write("".join("".join(it) for i, it in enumerate(items) if i in keep))
    return used


def slices(srcs, fn):
    used, n = {fn}, 0
    while n != len(used):                                # the files call each other
        n = len(used)
        for x in srcs:
            used |= slice_file(x, used, x[:-2] + "s.c")
    return [x[:-2] + "s.c" for x in srcs]


def common(c, r):
    """What the program itself needs from any compiler."""
    return (["-Wno-implicit-function-declaration", "-Wno-int-conversion", "-Wno-incompatible-function-pointer-types"] +
            (["-fcommon"] if "-fcommon" in c.unit(r["program"], r["file"]).cmd else []))


def accept_bambu(c, r, work, timeout, keep=False):
    """The tries of the protocol; the one that worked is the last."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    tries, fn, done = [], r["function"], []
    top, flags, wrap = fn, BAMBU, None
    libm = common(c, r)                                  # -lm only when needed: it adds 20 s to a run
    try:
        rels = [r["file"]] + c.files(r)
        full = [c.preprocessed(r, f, work, i) for i, f in enumerate(rels)]
        srcs = list(full)

        def cut():
            return slices(full, fn)
        x = {"cls": None}
        for _ in range(12):
            x = bambu_run(srcs, top, flags + libm, os.path.join(work, "out"), timeout)
            x["try"] = "+".join(done) or "plain"
            tries.append(x)
            cls = x.get("cls")
            if x["verdict"] in ("accepted", "timeout"):
                break
            if cls == "missing function":                # more files, by what is missing
                more = {c.file_of(r, f) for f in x["why"]} - {None} - set(rels)
                if any(MATH.fullmatch(f) for f in x["why"]) and "-lm" not in libm:
                    libm = libm + ["-lm"]
                elif more:
                    for f in sorted(more):
                        full.append(c.preprocessed(r, f, work, len(rels)))
                        rels.append(f)
                    srcs = cut() if "slice" in done else list(full)
                else:
                    break
                tries.pop()
            elif "wrapper" not in done and (cls in ("interface", "no complete netlist", "pointer result", "static function")
                                            or cls == "tool crash" and "slice" in done):
                done.append("wrapper")
                wrap = wrapper(full[0], fn, work)
                top = TOP
            elif "slice" not in done:
                done.append("slice")
                srcs = cut()
            elif cls == "front end" and "original" not in done and not wrap:
                done.append("original")
                u, inc = c.unit(r["program"], r["file"]), []
                for i, a in enumerate(u.cmd):
                    if a.startswith("-D") or a.startswith("-I") and a != "-I":
                        inc.append(a)
                    elif i and u.cmd[i - 1] == "-I":
                        inc.append("-I" + a)
                srcs, flags = [c.unit(r["program"], f).src for f in rels], BAMBU + inc
                continue
            elif "O1" not in done and "original" not in done:
                done.append("O1")
                flags = BAMBU2
            else:
                break
            if wrap:
                t = open(srcs[0]).read()
                if TOP not in t:
                    open(srcs[0], "a").write(wrap["text"])
        return {"tries": tries, "files": rels, "verdict": x["verdict"], "how": tries[-1]["try"] if tries else ""}
    except (RuntimeError, ValueError) as e:
        return {"tries": tries, "files": [], "verdict": "refused" if tries else "failed", "how": "", "why": str(e)[:300]}
    finally:
        if not keep:
            shutil.rmtree(work, ignore_errors=True)


def accept_ursa(c, r, work):
    """Two tries, as Bambu gets more than one: with inlining, and without."""
    x = ursa_try(c, r, work, URSA_FLAGS)
    return x if x["verdict"] == "accepted" else dict(ursa_try(c, r, work, URSA_FLAGS[:1]), first=x)


def ursa_try(c, r, work, flags):
    """The compiler and ursa-hwgen, up to the Verilog of the unit."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    try:
        u = c.unit(r["program"], r["file"])
        env, out = dict(u.env), os.path.join(work, "out.s")
        f = ["-fhardware-functions=" + r["function"]] + flags
        if "CCOMP_GCC" in env:
            env["CCOMP_ARGS"] = " ".join(["-stdlib", fb.STDLIB] + f)
            cmd = u.cmd + ["-S", u.src]
        else:
            cmd = u.cmd + f + ["-S", u.src]
        t = datetime.datetime.now()
        rc, o, e = fb.sh(cmd + ["-o", out], work, 120, env, mem_gb=6)
        s = round((datetime.datetime.now() - t).total_seconds(), 1)
        if rc == "timeout":
            return {"verdict": "timeout", "s": s}
        v = [os.path.join(p, x) for p, _, xs in os.walk(work) for x in xs if x.endswith(".v")]
        kir = [x for x in os.listdir(work) if x.endswith(".kir")]
        if rc != 0 or not v or not kir:
            return {"verdict": "refused", "s": s, "why": (o + e).strip()[-300:]}
        text = open(os.path.join(work, kir[0])).read()
        ok = r["function"] in fb.DESIGN.findall(text)
        return {"verdict": "accepted" if ok else "refused", "s": s, "upcall_sites": len(fb.UPCALL.findall(text))}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def key(r):
    return "|".join((r["program"], r["file"], r["function"]))


def cmd_accept(args, out):
    c = Corpus(args.work)
    tag = hashlib.sha256((repr((BAMBU, BAMBU2)) + fb.sha(fb.CCOMP)).encode()).hexdigest()[:8]
    cache = fb.Cache(os.path.join(args.work, f"accept-{tag}.jsonl"))
    ucache = fb.Cache(os.path.join(args.work, f"ursa-{tag}.jsonl"))
    # a random order: what is done at any time is a random sample
    fs = random.Random(1).sample(c.fs, len(c.fs))
    if args.pilot:
        fs = fs[:args.pilot]
    n = [0]

    def one(r):
        w = os.path.join(args.work, "tmp", hashlib.sha256(key(r).encode()).hexdigest()[:16])

        def go():
            n[0] += 1
            if n[0] % 50 == 0:
                print(f"  {n[0]} functions", flush=True)
            return accept_bambu(c, r, w, args.timeout)
        ucache.get(key(r), lambda: accept_ursa(c, r, w + "u"))
        return cache.get(key(r), go)
    with cf.ThreadPoolExecutor(args.j) as pool:
        list(pool.map(one, fs))
    out["accept"] = {"ccomp_sha256": fb.sha(fb.CCOMP), "timeout_s": args.timeout, "bambu_flags": [BAMBU, BAMBU2],
                     "ursa_flags": URSA_FLAGS, "of": len(c.fs), "functions": [
        {"program": r["program"], "file": r["file"], "function": r["function"], "domain": r["domain"],
         "left": fb.left_class(r["closure"]["left"]), "libs": r["closure"]["left"].get("libs", []),
         "closure": sorted(set(r["closure"]["left"]) - {"libs"}), "vericert": r["vericert"],
         "ursa": ucache.d[key(r)], "bambu": cache.d[key(r)]} for r in fs]}
    print(collections.Counter(cache.d[key(r)]["verdict"] for r in fs),
          collections.Counter(ucache.d[key(r)]["verdict"] for r in fs))


# ------------------------------------------------------------------ meaning

NAME = r'@(?:"[^"]*"|[-\w.$]+)'


class Module:
    """What each function of an LLVM module (clang -O0, then mem2reg and
    instcombine) does with global variables. Names of internal symbols get the
    file as a prefix."""

    def __init__(self, text, tag):
        self.fun, self.glob, self.tag = {}, {}, tag
        self.internal = {m.group(1) for m in re.finditer(rf"^({NAME}) = (?:internal|private) ", text, re.M)}
        self.internal |= {m.group(1) for m in re.finditer(rf"^define internal .*?({NAME})\(", text, re.M)}
        ro = {}                              # function -> parameters that it only reads
        for m in re.finditer(rf"^define .*?({NAME})\((.*)\)[^()]*\{{$", text, re.M):
            ro[m.group(1)] = [bool(re.search(r"\b(readonly|readnone)\b", a)) for a in self.args(m.group(2))]
        for m in re.finditer(rf"^({NAME}) = (.*)$", text, re.M):
            t = m.group(2)
            kind = re.search(r"\b(constant|global)\b", t)
            if kind:
                self.glob[self.q(m.group(1))] = {
                    "const": kind.group(1) == "constant", "extern": bool(re.match(r"external ", t)),
                    "refs": {self.q(x) for x in re.findall(NAME, t)}}
        for m in re.finditer(rf"^define .*?({NAME})\(.*?\{{\n(.*?)^\}}", text, re.M | re.S):
            self.fun[self.q(m.group(1))] = self.body(m.group(2), ro)

    def q(self, n):
        return (self.tag + ":" if n in self.internal else "") + n[1:].strip('"')

    @staticmethod
    def args(t):
        out, d, cur = [], 0, ""
        for ch in t:
            d += (ch in "([{<") - (ch in ")]}>")
            if ch == "," and d == 0:
                out.append(cur)
                cur = ""
            else:
                cur += ch
        return out + ([cur] if cur.strip() else [])

    def body(self, text, ro):
        rd, wr, refs, taint, ret = set(), set(), set(), {}, set()
        lines = [x.split(", !")[0].strip() for x in text.splitlines()]
        flags = {"indirect": False, "volatile": False}

        def gl(t):
            g = {self.q(x) for x in re.findall(NAME, t)}
            for v in re.findall(r"%[\w.]+", t):
                g |= taint.get(v, set())
            return g
        while True:
            before = sum(map(len, taint.values()))
            for x in lines:
                m = re.match(r"(%[\w.]+) = (.*)", x)
                dst, op = (m.group(1), m.group(2)) if m else (None, x)
                w = op.split(" ")[0]
                if w in ("tail", "musttail", "notail"):
                    op = op.split(" ", 1)[1]
                    w = "call"
                refs |= {self.q(y) for y in re.findall(NAME, op)}
                if " volatile " in " " + op and w in ("load", "store"):
                    flags["volatile"] = True
                if w == "load":
                    rd |= gl(op)
                elif w == "store":
                    a = self.args(op)
                    wr |= gl(a[1])
                    if gl(a[0]):
                        rd |= gl(a[0])
                        wr |= gl(a[0])
                elif w in ("getelementptr", "phi", "select", "bitcast", "freeze"):
                    if dst:
                        taint.setdefault(dst, set()).update(gl(op))
                elif w == "icmp":
                    pass
                elif w == "call":
                    c = re.search(rf"({NAME}|%[\w.]+)\((.*)\)", op)
                    if not c:
                        continue
                    f = c.group(1)
                    if f.startswith("%"):
                        flags["indirect"] = True
                    for i, y in enumerate(self.args(c.group(2))):
                        g = gl(y)
                        copy = re.match(r"@llvm\.mem(cpy|move)", f)
                        if not (copy and i == 0 or f.startswith("@llvm.memset")):
                            rd |= g
                        if not (copy and i == 1 or f in ro and i < len(ro[f]) and ro[f][i] or "readonly" in y
                                or f[1:] in ("strlen", "strcmp", "memcmp", "puts")
                                or f[1:] in ("strcpy", "memcpy", "strcat") and i == 1):
                            wr |= g
                else:
                    rd |= gl(op)
                    wr |= gl(op)
                    if w == "ret":
                        ret |= gl(op)
            if sum(map(len, taint.values())) == before:
                break
        return {"rd": rd, "wr": wr, "refs": refs, "ret": ret, **flags}


def modules(c, r, files, work):
    """The LLVM modules of some files of a program."""
    fun, glob = {}, {}
    for i, f in enumerate(files):
        src = c.preprocessed(r, f, work, f"m{i}")
        ll = src[:-2] + ".ll"
        rc, o, e = fb.sh(["clang-16", "-w", "-m64", "-O1", "-Xclang", "-disable-llvm-passes", "-fno-builtin", "-Wno-implicit-function-declaration", "-S",
                          "-emit-llvm", src, "-o", ll], work, 120, bambu_env())
        if rc != 0:
            raise RuntimeError("clang: " + e[-200:])
        rc, o, e = fb.sh(["opt-16", "-S", "-passes=function(mem2reg,instcombine),cgscc(function-attrs)", ll, "-o", ll],
                         work, 120, bambu_env())
        if rc != 0:
            raise RuntimeError("opt: " + e[-200:])
        m = Module(open(ll).read(), f)
        fun.update(m.fun)
        for g, v in m.glob.items():
            if g not in glob or glob[g]["extern"]:
                glob[g] = v
    return fun, glob


def reach(fun, glob, roots, without=()):
    seen, todo = set(), [x for x in roots]
    while todo:
        x = todo.pop()
        if x in seen or x in without:
            continue
        seen.add(x)
        if x in fun:
            todo += fun[x]["refs"]
        elif x in glob:
            todo += glob[x]["refs"]
    return seen


def meaning(mods, r, b):
    """What is different in a mixed program."""
    fun, glob = mods
    t = b["tries"][-1]
    me = next((n for n in (r["file"] + ":" + r["function"], r["function"]) if n in fun), None)
    if me is None:
        return {"error": "not in the LLVM module"}
    mine = reach(fun, glob, [me])
    whole = "main" in fun
    other = reach(fun, glob, ["main"], {me}) if whole else set(fun) - mine
    cf, of = [fun[x] for x in mine if x in fun], [fun[x] for x in other if x in fun]
    rd, wr = set().union(*[f["rd"] for f in cf]), set().union(*[f["wr"] for f in cf])
    ord_, owr = set().union(*[f["rd"] for f in of] or [set()]), set().union(*[f["wr"] for f in of] or [set()])
    # what a used table points to can be read and written through it
    shared = sorted(g for g in rd | wr if g in glob and not glob[g]["const"]
                    and (glob[g]["extern"] or g in fun[me]["ret"] or g in rd and g in owr or g in wr and g in ord_
                         or not whole and g in wr and ":" not in g))
    libs = r["closure"]["left"].get("libs", [])
    sysl = [f for f in libs if fb.lib_class(f) == "system"]
    out = {"globals": shared, "indirect": any(f["indirect"] for f in cf), "volatile": any(f["volatile"] for f in cf),
           "dropped": sorted(set(t.get("sim_ops", [])) | set(sysl)),
           "heap": any(f in ("internal_malloc", "internal_free", "internal_calloc", "internal_realloc")
                       for f in t.get("functions", []))}
    return out


def cmd_meaning(args, out):
    c = Corpus(args.work)
    rows = {key(r): r for r in c.fs}
    acc = [f for f in out["accept"]["functions"] if f["bambu"]["verdict"] == "accepted"]
    groups = collections.defaultdict(list)
    for f in acc:
        r = rows[key(f)]
        if r["program"].startswith("openssl/"):
            groups[r["program"], tuple(f["bambu"]["files"])].append((f, r))
        else:
            groups[r["program"], tuple(os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(program(r)))].append((f, r))

    def one(g):
        (prog, files), fs = g
        w = os.path.join(args.work, "tmp", "m" + hashlib.sha256(repr(g[0]).encode()).hexdigest()[:16])
        os.makedirs(w, exist_ok=True)
        try:
            mods = modules(c, fs[0][1], files, w)
            for f, r in fs:
                f["meaning"] = meaning(mods, r, f["bambu"])
        except RuntimeError as e:
            for f, r in fs:
                f["meaning"] = {"error": str(e)}
        finally:
            shutil.rmtree(w, ignore_errors=True)
    with cf.ThreadPoolExecutor(args.j) as pool:
        list(pool.map(one, groups.items()))
    k = collections.Counter()
    for f in acc:
        m = f["meaning"]
        k["error" if "error" in m else tuple(x for x in ("dropped", "heap", "globals", "indirect") if m[x])] += 1
    print(k)


# --------------------------------------------------------------------- glue

def glue_plan(c, r, files):
    """The variables that go to the circuit as pointers: all that can change
    and that the function reaches, and constant tables with the address of
    one of those. Not static variables inside of a function, and not what
    only libc defines. (Those are returned second.)"""
    if not r["program"].startswith("openssl/"):
        files = [os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(program(r))]
    fun, glob, where = c.modules_of(r, files)
    me = next((n for n in (r["file"] + ":" + r["function"], r["function"]) if n in fun), None)
    if me is None:
        raise RuntimeError("glue: not in the LLVM module")
    mine = {n for n in reach(fun, glob, [me]) if n in glob}
    take = {n for n in mine if not glob[n]["const"]}
    while True:
        more = {n for n in mine - take if glob[n]["refs"] & take}
        if not more:
            break
        take |= more
    left = {n for n in take if n not in where or "." in n.split(":")[-1]}
    return [(n, where[n], n.split(":")[-1]) for n in sorted(take - left)], sorted(left)


def glue_sources(srcs, files, plan, work):
    """Rewrites the circuit's C in place: behind each declaration of a
    variable of the plan, a pointer with its type; in the functions, `x`
    becomes `(*pointer)`. Clang's syntax tree gives the places. Returns the
    lines and the references."""
    lines, refs, setter = 0, 0, set()
    for src, file in zip(srcs, files):
        mine = {n: i for i, (q, f, n) in enumerate(plan) if ":" not in q or f == file}
        text = open(src, "rb").read()
        if not any(re.search(rb"\b" + n.encode() + rb"\b", text) for n in mine):
            continue
        rc, o, e = fb.sh(["clang-16", "-fsyntax-only", "-w", "-Wno-implicit-function-declaration", "-Xclang",
                          "-ast-dump=json", src], work, 120, bambu_env())
        tree = json.loads(o)
        edits, ids = [], {}
        for d in tree["inner"]:
            if d.get("kind") == "VarDecl" and d.get("name") in mine and "offset" in d.get("loc", {}):
                ids[d["id"]] = mine[d["name"]]
                k, depth = d["range"]["end"]["offset"], 0
                k = max(k, d["loc"]["offset"])
                while text[k:k + 1] != b";" or depth > 0:       # the end of the declaration
                    depth += (text[k:k + 1] in (b"(", b"{", b"[")) - (text[k:k + 1] in (b")", b"}", b"]"))
                    k += 1
                i = mine[d["name"]]
                edits.append((k + 1, 0, f" __typeof__({d['name']}) *unchanged_glue_{i};"))
                lines += 1
                if i not in setter:
                    setter.add(i)
                    edits.append((len(text), 0, f"\nvoid unchanged_set_{i}(unsigned char *p) {{ unchanged_glue_{i} = (void *)p; }}\n"))
                    lines += 1

        def walk(n, static):
            nonlocal refs
            if n.get("kind") == "VarDecl" and n.get("storageClass") == "static":
                static = True
            if n.get("kind") == "DeclRefExpr" and n["referencedDecl"]["id"] in ids:
                if static:
                    raise RuntimeError("glue: address in the initializer of a static variable")
                b = n["range"]["begin"]
                edits.append((b["offset"], b["tokLen"], f"(*unchanged_glue_{ids[n['referencedDecl']['id']]})"))
                refs += 1
            for x in n.get("inner", []):
                walk(x, static)
        for d in tree["inner"]:
            if d.get("kind") == "FunctionDecl":
                walk(d, False)
        out = text
        for k, n, new in sorted(set(edits), key=lambda x: (-x[0], x[1])):
            out = out[:k] + new.encode() + out[k + n:]
        open(src, "wb").write(out)
    if len(setter) != len(plan):
        raise RuntimeError("glue: no declaration of " + ", ".join(p[2] for i, p in enumerate(plan) if i not in setter))
    return lines, refs


def glue_config(c, r, b, work, low=False):
    """config(), with the variables as parameters of the top function."""
    os.makedirs(work, exist_ok=True)
    plan, left = glue_plan(c, r, b["files"])
    how = [h for h in b["how"].split("+") if h != "wrapper"]
    srcs, _, flags = config(c, r, dict(b, how="+".join(how) or "plain"), work)
    first = os.path.join(work, "f0.c")
    w = wrapper(first, r["function"], work, low)
    lines, refs = glue_sources(srcs, b["files"], plan, work)
    ps = w["ps"] + [f"unsigned char *g{i}" for i in range(len(plan))]
    body = w["text"][w["text"].index("{") + 1:]
    open(srcs[0], "a").write("".join(f"void unchanged_set_{i}(unsigned char *);\n" for i in range(len(plan))) +
                             f"{w['rt']} {TOP}({', '.join(ps) or 'void'})\n{{ " +
                             "".join(f"unchanged_set_{i}(g{i}); " for i in range(len(plan))) + body)
    # the circuit's side: also the top function with a call for each; the program's: an address each, and the call
    info = {"variables": len(plan), "left": left, "references": refs, "lines": lines + 2 * len(plan) + 3 + len(plan) + 1}
    return srcs, TOP, flags + ["-fcommon"], plan, info


def glue_accept(c, r, b, work, timeout):
    """Does Bambu take the function with the glue? With -O1 as the second try."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    x, info = {}, {}
    try:
        for low, o1 in ((False, False), (False, True)):
            bb = dict(b, how=b["how"] + ("+O1" if o1 and "O1" not in b["how"] else ""))
            for lm in (bb.get("lm", False), True):
                bb["lm"] = lm
                srcs, top, flags, plan, info = glue_config(c, r, bb, os.path.join(work, "k"), low)
                x = bambu_run(srcs, top, flags, os.path.join(work, "out"), timeout)
                if x.get("cls") != "missing function" or lm:
                    break
            if x["verdict"] == "accepted":
                break
        return {**info, "verdict": x["verdict"], "cls": x.get("cls"), "why": x.get("why"), "how": bb["how"], "lm": bb["lm"],
                "sim_ops": x.get("sim_ops", []), "functions": x.get("functions", [])}
    except (RuntimeError, ValueError) as e:
        return {**info, "verdict": "no glue", "why": str(e)[:300]}
    finally:
        if not os.environ.get("KEEP"):
            shutil.rmtree(work, ignore_errors=True)


# ---------------------------------------------------------------------- run

SHIM = r"""
/* Written by unchanged.py. The program calls SHIM; some of the calls go to
   the C function and to the circuit, from the same memory, and are compared. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef unsigned long W;
extern char __data_start[], _end[];
extern void *__libc_stack_end;
struct st { W n, depth, checked, bad; FILE *log; char *a[6]; };
static struct st *S;                    /* outside of the memory that is compared */
static char *arena;                     /* arena[0..7]: bytes used */
#define ARENA (256ul << 20)
static void init(void) {
  if (S) return;
  S = mmap(0, 4096, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  arena = mmap(0, ARENA, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  *(W *)arena = 64;
  S->log = fopen(LOG, "w");
}
void *unchanged_malloc(W n) { init(); W *u = (W *)arena; W p = *u; *u = (p + n + 16 + 15) & ~15ul;
  if (*u > ARENA) { *u = p; return 0; } *(W *)(arena + p) = n; return arena + p + 16; }
void unchanged_free(void *p) { }
void *unchanged_calloc(W n, W k) { void *p = unchanged_malloc(n * k); if (p) memset(p, 0, n * k); return p; }
void *unchanged_realloc(void *q, W n) { void *p = unchanged_malloc(n); if (p && q) { W o = *(W *)((char *)q - 16);
  memcpy(p, q, o < n ? o : n); } return p; }
struct reg { char *p; W n; };
static void regions(char *sp, struct reg *r) {
  r[0].p = __data_start; r[0].n = _end - __data_start;
  r[1].p = arena; r[1].n = *(W *)arena;
  r[2].p = sp; r[2].n = (char *)__libc_stack_end - sp;
  if (sp > (char *)__libc_stack_end || r[2].n > (64ul << 20)) r[2].n = 0;
}
static char *room(int i, W n) { S->a[i] = mmap(0, n + 1, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); return S->a[i]; }
static W on(W n) { return n <= 8 || (n <= 65536 && (n & (n - 1)) == 0); }
GLUE
RET unchanged_shim(PARAMS) __asm__(SHIMNAME);      /* the names may be libc's */
extern RET unchanged_sw(PARAMS) __asm__(SW);
#ifdef STATICCIRC
extern RET unchanged_static(PARAMS) __asm__(STATICCIRC);
#endif
RET __attribute__((noinline)) unchanged_shim(PARAMS) {
  typedef RET F(CPARAMS);
  static F *circ;
  init();
  if (S->depth) { return unchanged_sw(ARGS); }
  S->n++;
  if (!on(S->n)) { return unchanged_sw(ARGS); }
#ifdef NULLTEST                         /* Bambu's testbench can't pass a null pointer */
  if (NULLTEST) { fprintf(S->log, "null %lu\n", S->n); fflush(S->log); return unchanged_sw(ARGS); }
#endif
#ifdef STATICCIRC
  circ = unchanged_static;
#else
  if (!circ) circ = (F *)dlsym(RTLD_NEXT, CIRC);
  if (!circ) { fprintf(S->log, "nocircuit\n"); fclose(S->log); _exit(99); }
#endif
  S->depth = 1; S->checked++;
#ifdef WHOLE
  SET(r2) circ(CARGS);
  S->depth = 0; fprintf(S->log, "call %lu ran\n", S->n); fflush(S->log);
  return RVAL(r2);
#else
  char *sp = (char *)__builtin_frame_address(0) + 16;
  struct reg r0[3], r1[3]; int i; W j;
  regions(sp, r0);
  for (i = 0; i < 3; i++) memcpy(room(i, r0[i].n), r0[i].p, r0[i].n);
  SET(r1v) unchanged_sw(ARGS);
  regions(sp, r1);
  for (i = 0; i < 3; i++) memcpy(room(3 + i, r1[i].n), r1[i].p, r1[i].n);
  if (r1[1].n > r0[1].n) memset(r1[1].p + r0[1].n, 0, r1[1].n - r0[1].n);
  for (i = 0; i < 3; i++) memcpy(r0[i].p, S->a[i], r0[i].n);
  fprintf(S->log, "call %lu", S->n); fflush(S->log);
  SET(r2v) circ(CARGS);
  int bad = 0;
#ifndef ISVOID
  RET x1 = r1v, x2 = r2v;               /* the bits; a structure can't be here */
  if (memcmp(&x1, &x2, sizeof x1)) { W b1 = 0, b2 = 0; memcpy(&b1, &x1, sizeof x1); memcpy(&b2, &x2, sizeof x2);
    fprintf(S->log, " result %lx not %lx", b2, b1); bad = 1; }
#endif
  for (i = 0; i < 3; i++) {
    W cnt = 0, first = 0;
    for (j = 0; j < r1[i].n; j++) if (r1[i].p[j] != S->a[3 + i][j]) { if (!cnt) first = j; cnt++; }
    if (cnt) { W b1 = 0, b2 = 0, k = first & ~7ul; if (k + 8 <= r1[i].n) { memcpy(&b1, S->a[3 + i] + k, 8); memcpy(&b2, r1[i].p + k, 8); }
      fprintf(S->log, " memory%d+%lx(%lu bytes) %lx not %lx", i, k, cnt, b2, b1); bad = 1; }
    memcpy(r1[i].p, S->a[3 + i], r1[i].n);
    munmap(S->a[i], r0[i].n + 1); munmap(S->a[3 + i], r1[i].n + 1);
  }
  S->bad += bad; S->depth = 0;
  fprintf(S->log, bad ? " BAD\n" : " ok\n"); fflush(S->log);
  return RVAL(r1v);
#endif
}
"""


def scalar(dq):
    """The type of the same size and class, without the program's names."""
    t = re.sub(r"\b(const|volatile|restrict)\b", "", dq).strip()
    if "*" in t or "[" in t:
        return "unsigned long"
    if t.startswith("enum "):
        return "int"
    if re.fullmatch(r"(_Bool|float|double|((un)?signed )?(char|short|int|long|long long)|unsigned|void)", t):
        return t
    return None


def program(r):
    """Two programs are called crypto/md5."""
    return next(p for p in fb.corpus.programs() if p.name == r["program"]
                and r["file"] in [os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(p)])


def split_program(c, r, work, hw):
    """The program with calls of the function going to the shim: C files, and
    the names (shim, software, hardware copy)."""
    fn = r["function"]
    p = program(r)
    files = [os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(p)]
    out, info = [], None
    for i, f in enumerate(files):
        src = c.preprocessed(r, f, work, f"t{i}")
        toks = fb.TOKEN.findall(open(src).read())
        toks = [t if t not in fb.HEAP else "unchanged_" + t for t in toks]
        if f == r["file"]:
            depth, start, items = 0, 0, []
            for k, t in enumerate(toks):
                if len(t) == 1 and t in "({[":
                    depth += 1
                elif len(t) == 1 and t in ")}]":
                    depth -= 1
                if depth == 0 and (t == ";" or t == "}"):
                    items.append((start, k + 1))
                    start = k + 1
            defs = []
            for a, b in items:
                it = [t for t in toks[a:b] if not t.isspace()]
                if it and it[-1] == "}" and fn in it and "{" in it and it[0] != "typedef":
                    j = it.index("{")
                    if fn in it[:j] and it[it.index(fn) + 1] == "(" and it[j - 1] == ")" and "=" not in it[:it.index(fn)]:
                        defs.append((a, b))
            if len(defs) != 1:
                raise RuntimeError("definition not found")
            a, b = defs[0]
            body = toks[a:b]
            brace = body.index("{")
            if "static" in body[brace:]:
                raise RuntimeError("static local variable")
            static = any(fn in toks[x:y] and "static" in toks[x:y][:toks[x:y].index(fn)] for x, y in items
                         if fn in toks[x:y] and "{" not in toks[x:y][:toks[x:y].index(fn)])
            shim = fn + "__shim" if static else fn
            drop = ("static", "inline", "__inline", "__inline__", "extern")

            def ren(ts, new, strip=False):
                return [new if t == fn else t for t in ts if not (strip and t in drop)]
            head = [" "] + ren(body[:brace], shim, True) + [";\n"]
            text = []
            for x, y in items + [(items[-1][1], len(toks))]:
                ts = toks[x:y]
                if (x, y) == (a, b):
                    text += head + ren(body[:brace], fn + "__sw", True) + ren(body[brace:], fn + "__sw")
                    if hw:
                        text += ["\n"] + ren(body[:brace], fn + "__hw", True) + ren(body[brace:], fn + "__hw")
                elif fn in ts and "{" not in ts and "typedef" not in ts:   # a prototype
                    text += ren(ts, shim, "(" in ts[ts.index(fn):])
                else:
                    text += ren(ts, shim)
            open(src, "w").write("".join(text))
            info = (shim, fn + "__sw", fn + "__hw")
        else:
            open(src, "w").write("".join(toks))
        out.append((src, f == r["file"]))
    return p, out, info


def build_program(c, r, work, tool, whole, circ, plan=()):
    os.makedirs(work, exist_ok=True)
    p, files, (shim, sw, hwn) = split_program(c, r, work, tool == "ursa")
    src = next(f for f, own in files if own)
    probe = os.path.join(work, "probe.c")
    ret, params = signature(c.preprocessed(r, r["file"], work, "sig"), r["function"], work)
    text = open(os.path.join(work, "fsig.c")).read()
    open(probe, "w").write(text + (f"\nextern {ret} unchanged_probe;\n" if ret != "void" else ""))
    rt = "void"
    if ret != "void":
        rc, o, _ = fb.sh(["clang-16", "-fsyntax-only", "-w", "-Xclang", "-ast-dump=json", "-Xclang",
                          "-ast-dump-filter=unchanged_probe", probe], work, 60, bambu_env())
        t = json.JSONDecoder().raw_decode(o, o.index("{"))[0]["type"]
        rt = scalar(t.get("desugaredQualType", t["qualType"]))

    def enum(q):                          # a typedef of an anonymous enum
        f = os.path.join(work, "isenum.c")
        open(f, "w").write(text + f"\n_Static_assert(__builtin_classify_type(*({q} *)0) <= 4 && sizeof({q}) == 4, \"\");\n")
        return "int" if fb.sh(["clang-16", "-fsyntax-only", "-w", f], work, 60, bambu_env())[0] == 0 else None
    ts = [scalar(dq) or enum(q) for q, dq in params]
    if rt is None or None in ts:
        raise RuntimeError("structure by value")
    defs = {"RET": rt, "SHIMNAME": f'"{shim}"', "SW": f'"{sw}"', "LOG": '"' + os.path.join(work, "calls.log") + '"',
            "PARAMS": ", ".join(f"{t} p{i}" for i, t in enumerate(ts)) or "void",
            "ARGS": ", ".join(f"p{i}" for i in range(len(ts))), "CIRC": f'"{circ}"',
            "SET(x)": "" if rt == "void" else "RET x =", "RVAL(x)": "" if rt == "void" else "x"}
    n = range(len(plan))
    defs["GLUE"] = " ".join(f"extern unsigned char *unchanged_addr_{i}(void);" for i in n)
    defs["CPARAMS"] = ", ".join([f"{t} p{i}" for i, t in enumerate(ts)] + [f"unsigned char *g{i}" for i in n]) or "void"
    defs["CARGS"] = ", ".join([f"p{i}" for i in range(len(ts))] + [f"unchanged_addr_{i}()" for i in n])
    for (f, own), rel in zip(files, [os.path.relpath(s, fb.corpus.CORPORA) for s in fb.fuzz.sources(p)]):
        open(f, "a").write("".join(f"\nunsigned char *unchanged_addr_{i}(void) {{ return (unsigned char *)&{name}; }}\n"
                                   for i, (_, where, name) in enumerate(plan) if where == rel))
    if rt == "void":
        defs["ISVOID"] = "1"
    if whole:
        defs["WHOLE"] = "1"
    nul = " || ".join(f"!p{i}" for i, (q, dq) in enumerate(params) if "*" in dq)
    if tool == "bambu" and nul:
        defs["NULLTEST"] = nul
    if tool == "ursa":
        defs["STATICCIRC"] = f'"{hwn}"'
    sc = os.path.join(work, "shim.c")
    open(sc, "w").write("".join(f"#define {k} {v}\n" for k, v in defs.items()) + SHIM)
    objs = [os.path.join(work, "shim.o")]

    def must(cmd, env=None):
        rc, o, e = fb.sh(cmd, work, 300, env)
        if rc != 0:
            raise RuntimeError(f"build: {os.path.basename(cmd[0])}: " + (o + e).strip()[-300:])
    must(["gcc", "-O1", "-fno-omit-frame-pointer", "-fno-optimize-sibling-calls", "-w", "-c", sc, "-o", objs[0]])
    cf = [x for x in p.cflags if x.startswith("-f")]
    for f, own in files:
        hw = ["-fhardware-functions=" + hwn] + URSA_FLAGS if own and tool == "ursa" else ["-fno-hardware"]
        s = f[:-2] + ".s"
        must([fb.CCOMP, "-stdlib", fb.STDLIB] + cf + hw + ["-S", f, "-o", s])
        must(["gcc", "-c", s, "-o", f[:-2] + ".o"])
        objs.append(f[:-2] + ".o")
    if tool == "ursa":                                   # the model's own state stays out of the comparison
        d = src[:-2] + ".ursa"
        must(["g++", "-std=c++17", "-O1", "-w", "-shared", "-fPIC", "-DNEEDS_BOOST_MULTIPRECISION", "-I", d,
              os.path.join(d, "ursa_sim.cpp"), "-o", os.path.join(work, "libsim.so")])
        objs += [os.path.join(work, "libsim.so"), "-Wl,-rpath," + work]
    exe = os.path.join(work, "prog")
    must(["gcc", "-rdynamic"] + objs + ["-o", exe, "-L" + fb.STDLIB, "-lcompcert", "-ldl"] + p.ldflags)
    return p, exe


def reference(c, r, work):
    p = program(r)
    os.makedirs(work, exist_ok=True)
    rc, o, e = fb.sh(fb.fuzz.ccomp_cmd(p, ["-fno-hardware"]) + fb.fuzz.sources(p) + ["-o", "prog"] + p.ldflags, work)
    if rc != 0:
        raise RuntimeError(e[-300:])
    r, o, _ = fb.execute(p, work, None)
    return [r, o]


def calls_of(work):
    f = os.path.join(work, "calls.log")
    lines = open(f).read().splitlines() if os.path.exists(f) else []
    return {"calls": sum(x.startswith("call") for x in lines), "null": sum(x.startswith("null") for x in lines), "ok": sum(x.endswith((" ok", " ran")) for x in lines),
            "bad": [x[:400] for x in lines if x.endswith("BAD")][:4], "n_bad": sum(x.endswith("BAD") for x in lines),
            "open": [x for x in lines[-1:] if x.startswith("call") and not x.endswith((" ok", " ran", "BAD"))]}


def run_ursa(c, r, work, whole, ref):
    shutil.rmtree(work, ignore_errors=True)
    try:
        p, exe = build_program(c, r, work, "ursa", whole, "")
        stats = os.path.join(work, "stats.json")
        rc, o, _ = fb.execute(p, work, dict(os.environ, URSA_STATS=stats))
        x = {"rc": rc, "output_ok": [rc, o] == ref, **calls_of(work)}
        if os.path.exists(stats):
            u = json.load(open(stats))["units"][0]
            x.update({k: u[k] for k in ("starts", "upcalls", "cycles")})
        return x
    except (RuntimeError, ValueError) as e:
        return {"error": str(e)[:400]}
    finally:
        if not os.environ.get("KEEP"):
            shutil.rmtree(work, ignore_errors=True)


def config(c, r, b, work, low=False):
    """Sources, top and flags of the try that worked."""
    os.makedirs(work, exist_ok=True)
    how = b["how"].split("+")
    srcs = [c.preprocessed(r, f, work, i) for i, f in enumerate(b["files"])]
    first, top, flags = srcs[0], r["function"], list(BAMBU2 if "O1" in how else BAMBU) + common(c, r)
    if "slice" in how:
        srcs = slices(srcs, top)
    if "wrapper" in how or low:
        w = wrapper(first, top, work, low)
        open(srcs[0], "a").write(w["text"])
        top = TOP
    if b.get("lm") or any(MATH.fullmatch(f) for f in r["closure"]["left"].get("libs", [])):
        flags.append("-lm")
    return srcs, top, flags


def run_bambu(c, r, b, work, whole, ref, timeout, low=False, glue=False):
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    x = {}
    try:
        plan = ()
        if glue:
            srcs, top, flags, plan, _ = glue_config(c, r, b, os.path.join(work, "k"), low)
        else:
            srcs, top, flags = config(c, r, b, os.path.join(work, "k"), low)
        p, exe = build_program(c, r, os.path.join(work, "p"), "bambu", whole, top, plan)
        out = os.path.join(work, "out")
        os.makedirs(out)
        cmd = (["bambu"] + srcs + ["--top-fname=" + top] + flags +
               ["--simulate", "--simulator=VERILATOR", "--generate-tb=" + exe, "--tb-memory-mapping=SHARED",
                "--accept-nonzero-return", "--max-sim-cycles=20000000"] + ["--tb-arg=" + a for a in p.args])
        rc, o, e = fb.sh(cmd, out, timeout, bambu_env(), mem_gb=6)
        if rc == 19 and not b.get("lm"):
            return run_bambu(c, r, dict(b, lm=True), work, whole, ref, timeout, low, glue)
        x = {"rc": rc, **calls_of(os.path.join(work, "p"))}
        t = os.path.join(out, "bambu_time_simulation.txt")
        if os.path.exists(t):
            cs = re.findall(r"(\d+)\|(\d+)", open(t).read())
            x["cycles"] = sum(int(b_) - int(a_) for a_, b_ in cs) // 2
            x["starts"] = len(cs)
        logs = [os.path.join(d, f) for d, _, fs in os.walk(out) for f in fs if f.endswith(".log")]
        tb = "".join(open(f, errors="replace").read() for f in logs if f.endswith("prog.log") or "testbench.log" in f)
        x["output_ok"] = bool(ref[1].strip()) and ref[1].strip() in tb or None if not ref[1].strip() else ref[1].strip() in tb
        if rc != 0 or x["open"] or not x["calls"]:
            x["log"] = ANSI.sub("", (o + e + tb)).strip()[-600:]
            if not low and any(f.endswith("launch.log") and "mdpi_wrapper.cpp.o] Error" in open(f).read() for f in logs):
                # Bambu's testbench compiles the source as C++ to get at a parameter's type
                return dict(run_bambu(c, r, b, work, whole, ref, timeout, True, glue), low=True)
        return x
    except (RuntimeError, ValueError) as e:
        return dict(x, error=str(e)[:400])
    finally:
        if not os.environ.get("KEEP"):
            shutil.rmtree(work, ignore_errors=True)


def run_model(c, r, b, work, whole, ref, glue=False):
    """The same harness, with the C code that Bambu got, compiled by clang into
    a library with global variables of its own, in the place of the circuit.
    What differs here differs because the variables aren't shared."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    try:
        plan = ()
        if glue:
            srcs, top, flags, plan, _ = glue_config(c, r, b, os.path.join(work, "k"))
        else:
            srcs, top, flags = config(c, r, b, os.path.join(work, "k"))
        p, exe = build_program(c, r, os.path.join(work, "p"), "bambu", whole, "unchanged_alias", plan)
        lib = os.path.join(work, "k.so")
        open(srcs[0], "a").write(f'\nextern __typeof__({top}) unchanged_alias __attribute__((alias("{top}")));\n')
        cc = (["clang-16", "-w", "-O2", "-m64", "-shared", "-fPIC", "-Wl,-Bsymbolic"] +
              [x for x in flags if x.startswith(("-W", "-I", "-D", "-fcommon"))] + srcs + ["-o", lib, "-lm"])
        rc, o, e = fb.sh(cc, work, 120, bambu_env())
        if rc == 0:                     # variables that are only declared: Bambu makes one of its own, with zeros
            u = set(re.findall(r" U (\w+)$", fb.sh(["nm", "-D", lib], work)[1], re.M))
            own = [(n, z) for z, n in re.findall(r"^\S+ (\S+) [BDG] (\w+)$", fb.sh(["nm", "-S", exe], work)[1], re.M) if n in u]
            stub = os.path.join(work, "stub.c")
            open(stub, "w").write("".join(f"char {n}[{int(z, 16)}] __attribute__((aligned(16)));\n" for n, z in own))
            rc, o, e = fb.sh(cc + [stub], work, 120, bambu_env())
        if rc != 0:
            return {"error": e[-300:]}
        env = dict(os.environ, LD_PRELOAD=lib)
        rc, o, _ = fb.sh([exe] + p.args, work, 60, env, mem_gb=6)
        return {"rc": rc, **calls_of(os.path.join(work, "p"))}
    except (RuntimeError, ValueError) as e:
        return {"error": str(e)[:400]}
    finally:
        if not os.environ.get("KEEP"):
            shutil.rmtree(work, ignore_errors=True)


def same_log(x, y):
    """The same calls differ, in the same places and by the same values. Not
    compared: addresses (inside of Bambu's circuit a variable is at a small
    one), and the counts of bytes, which depend on them."""
    def norm(ls):
        return [re.sub(r"\(\d+ bytes\)", "", re.sub(r"\b(7[0-9a-f]|[56][0-9a-f])[0-9a-f]{10}\b", "ADDR", v)) for v in ls]

    def same(a, b):
        a, b = a.split(), b.split()
        return len(a) == len(b) and all(u == v or v == "ADDR" and re.fullmatch("[0-9a-f]{3,5}", u) for u, v in zip(a, b))
    return (bool(x["n_bad"]) and x["n_bad"] == y.get("n_bad") and len(x["bad"]) == len(y["bad"])
            and all(same(a, b) for a, b in zip(norm(x["bad"]), norm(y["bad"]))))


def cmd_run(args, out):
    """Every function with calls goes through Ursa Major; of those that Bambu
    accepts, --sample in a random order go through Bambu too."""
    c = Corpus(args.work)
    tag = hashlib.sha256((repr((BAMBU, BAMBU2, SHIM)) + fb.sha(fb.CCOMP)).encode()).hexdigest()[:8]
    cu = fb.Cache(os.path.join(args.work, f"run-ursa-{tag}.jsonl"))
    cb = fb.Cache(os.path.join(args.work, f"run-bambu-{tag}.jsonl"))
    cm = fb.Cache(os.path.join(args.work, f"run-model-{tag}.jsonl"))
    refs = {}
    rows = {key(r): r for r in c.fs}
    fs = [f for f in out["accept"]["functions"] if not f["program"].startswith("openssl/")]   # already shuffled

    def ref(r):
        k = "ref|" + r["program"] + "|" + program(r).repo
        if k not in refs:
            refs[k] = cu.get(k, lambda: reference(c, r, wd("ref", k)))
        return refs[k]

    def wd(*k):
        return os.path.join(args.work, "tmp", "r" + hashlib.sha256(repr(k).encode()).hexdigest()[:16])

    def whole(f):
        return any(fb.lib_class(x) == "system" for x in f["libs"])

    def ursa(f):
        r = rows[key(f)]
        try:
            f["ursa_run"] = cu.get(key(f), lambda: run_ursa(c, r, wd("u", key(f)), whole(f), ref(r)))
        except RuntimeError as e:
            f["ursa_run"] = {"error": "reference: " + str(e)}

    n = [0]

    def bambu(f):
        r = rows[key(f)]
        n[0] += 1
        if n[0] % 20 == 0:
            print(f"  {n[0]} runs of Bambu", flush=True)
        f["bambu_run"] = cb.get(key(f), lambda: run_bambu(c, r, f["bambu"], wd("b", key(f)), whole(f), ref(r), 400))
    with cf.ThreadPoolExecutor(args.j) as pool:
        list(pool.map(ursa, fs))
        called = [f for f in fs if f["ursa_run"].get("calls")]
        print(len(fs), "functions,", len(called), "called,",
              sum("error" in f["ursa_run"] for f in fs), "without a harness,",
              sum(bool(f["ursa_run"].get("n_bad")) for f in fs), "wrong (Ursa Major)", flush=True)
        todo = [f for f in called if f["bambu"]["verdict"] == "accepted"][:args.sample or None]
        list(pool.map(bambu, todo))

        def model(f):
            if f["bambu_run"].get("n_bad"):
                f["model_run"] = cm.get(key(f), lambda: run_model(c, rows[key(f)], f["bambu"], wd("m", key(f)),
                                                                  whole(f), ref(rows[key(f)])))
        list(pool.map(model, todo))
    print(len(todo), "through Bambu,", sum(bool(f["bambu_run"].get("n_bad")) for f in todo), "different")


def cmd_glue(args, out):
    """The same with the glue: the runs of the functions that `run` gave to
    Bambu, then acceptance of all that Bambu accepts without it."""
    c = Corpus(args.work)
    tag = hashlib.sha256((repr((BAMBU, BAMBU2, SHIM)) + fb.sha(fb.CCOMP)).encode()).hexdigest()[:8]
    cu = fb.Cache(os.path.join(args.work, f"run-ursa-{tag}.jsonl"))
    cr = fb.Cache(os.path.join(args.work, f"glue-run-{tag}.jsonl"))
    cm = fb.Cache(os.path.join(args.work, f"glue-model-{tag}.jsonl"))
    ca = fb.Cache(os.path.join(args.work, f"glue-accept-{tag}.jsonl"))
    rows = {key(r): r for r in c.fs}
    fs = [f for f in out["accept"]["functions"] if f["bambu"]["verdict"] == "accepted"]
    n = [0]

    def wd(*k):
        return os.path.join(args.work, "tmp", "g" + hashlib.sha256(repr(k).encode()).hexdigest()[:16])

    def whole(f):
        return any(fb.lib_class(x) == "system" for x in f["libs"])

    def tick():
        n[0] += 1
        if n[0] % 25 == 0:
            print(f"  {n[0]}", flush=True)

    def plan(f):
        try:
            p, left = glue_plan(c, rows[key(f)], f["bambu"]["files"])
            f["glue"] = {"variables": len(p), "left": left}
        except RuntimeError as e:
            f["glue"] = {"variables": 0, "left": [], "why": str(e)[:200]}
        return f["glue"]["variables"]

    def accept(f):
        tick()
        f["glue"] = ca.get(key(f), lambda: glue_accept(c, rows[key(f)], f["bambu"], wd("a", key(f)), args.timeout))

    def run(f):
        tick()
        r, g = rows[key(f)], f["glue"]
        if g["verdict"] != "accepted":
            f["glue_run"] = {"error": "Bambu: " + g["verdict"]}
            return
        ref = cu.get("ref|" + r["program"] + "|" + program(r).repo, lambda: reference(c, r, wd("ref", key(f))))
        b = dict(f["bambu"], how=g["how"], lm=g["lm"])
        f["glue_run"] = cr.get(key(f), lambda: run_bambu(c, r, b, wd("r", key(f)), whole(f), ref, 400, glue=True))
        if f["glue_run"].get("n_bad"):
            f["glue_model"] = cm.get(key(f), lambda: run_model(c, r, b, wd("m", key(f)), whole(f), ref, True))
    todo = [f for f in fs if plan(f)]
    first = [f for f in todo if "bambu_run" in f]
    print(len(todo), "functions reach a variable that can change;", len(first), "of them were run", flush=True)
    with cf.ThreadPoolExecutor(args.j) as pool:
        list(pool.map(accept, first))
        list(pool.map(run, first))
        print("runs done", flush=True)
        list(pool.map(accept, todo))
    for f in todo:                           # of what the glue leaves, only what matters outside
        f["glue"]["left"] = [x for x in f["glue"]["left"] if x in f["meaning"].get("globals", [])]
    print(collections.Counter(f["glue"]["verdict"] for f in todo))


# ------------------------------------------------------------------- report

def refusal(f):
    """Why Bambu refuses: its last message, and what the function reaches."""
    b, clo = f["bambu"], f["closure"]
    if b["verdict"] == "timeout":
        return "timeout"
    t = b["tries"][-1] if b["tries"] else {"cls": "other", "why": b.get("why", "")}
    k, why = t.get("cls"), str(t.get("why", ""))
    if k == "recursion" or k == "tool crash" and "Segmentation fault" in why and "recursion" in clo:
        return "recursion" if "recursion" in clo else "function pointer" if "indirect" in clo else "crash"
    if k == "tool crash" and "id_extract_insn" in why:
        return "a callee returns a structure by value (crash)"
    if k in ("tool crash", "opaque structure") and f["program"].startswith("openssl/"):
        return "OpenSSL's error handling, big numbers with a pointer to an incomplete structure (crash)"
    if k == "missing function":
        return "library function: " + ("input, output, system" if any(fb.lib_class(x) == "system" for x in t["why"]) else
                                       "malloc" if any(x in fb.HEAP for x in t["why"]) else "computation")
    return {"tool crash": "crash", "opaque structure": "crash: pointer to an incomplete structure",
            "type": "unsupported type"}.get(k, k)


def changed(f):
    """The strongest change of meaning of an accepted function, or None."""
    m = f.get("meaning", {})
    for k in ("dropped", "heap", "indirect", "globals"):
        if m.get(k):
            return k
    return None


def outcome(x, whole):
    if x is None:
        return "not run"
    if x.get("error"):
        return "no harness"
    if not x["calls"]:
        return "not called" if x.get("rc") == 0 else "no simulation"
    if x["n_bad"]:
        return "different"
    if x["open"] or x["rc"] == "timeout":
        return "no end"
    if whole:
        return "right" if x["output_ok"] else "output differs"
    return "right"


# Looked at one by one (docs/evaluation.md §9.4).
EXAMINED = {
    ("crypto/aes", "aes_key_setup"): "wrong circuit",
    ("crypto/aes", "aes_encrypt_ccm"): "wrong circuit",
    ("crypto/aes", "aes_decrypt_ccm"): "wrong circuit",
    ("crypto/aes", "aes_ccm_test"): "wrong circuit",
    ("compcert/fftsp", "dfft"): "libm, last bit",
    ("compcert/almabench", "planetpv"): "libm, last bit",
    ("multimedia/epic", "epic_build_pyr"): "undefined behaviour in the C",
    ("crypto/base64", "base64_test"): "undefined behaviour in the C",
}
EXAMINED_GLUE = {                                        # §9.4, runs with the glue
    ("compcert/nbody", "setup_bodies"): "wrong circuit",
    ("space/debie", "Convert_AD"): "wrong circuit",
}
CAUSES = ["right", "wrong circuit", "a call does nothing", "own heap", "function pointer", "own globals",
          "own globals, not confirmed", "libm, last bit", "undefined behaviour in the C", "testbench fails",
          "no end in 400 s", "unexplained"]


def cause(f, k, whole):
    """Why a run is not right, with the evidence that the run gives."""
    x, o = f[k], outcome(f[k], whole)
    if o == "right":
        return "right"
    if (f["program"], f["function"]) in EXAMINED:
        return EXAMINED[f["program"], f["function"]]
    m, c = f.get("model_run", {}), changed(f)
    if k == "ursa_run":
        return "unexplained"
    if o == "different":
        if m.get("n_bad") and same_log(x, m):
            return "own heap" if f["meaning"]["heap"] else "own globals"
        if c == "indirect":
            return "function pointer"
        if c == "heap" and all(re.search(r"memory1|result", b) for b in x["bad"]):
            return "own heap"
        if f["meaning"]["globals"] and (m.get("n_bad") or m.get("rc") == -11):
            return "own globals, not confirmed"
    if o == "output differs" and c == "dropped":
        return "a call does nothing"
    if c == "indirect":
        return "function pointer"
    if x.get("rc") == "timeout" and not x.get("null"):
        return "no end in 400 s"
    if not x["calls"] and x.get("null"):
        return "testbench fails"                 # all calls have a null pointer
    if o in ("no simulation", "no harness") or "Unknown parameter address" in x.get("log", ""):
        return "testbench fails"
    if x["rc"] == "timeout":
        return "function pointer" if c == "indirect" else "no end in 400 s"
    return "unexplained"


CHANGED = [("dropped", "a call does nothing (`printf`, `exit`)"), ("heap", "own heap"),
           ("indirect", "calls a function pointer: waits for hardware at that address"),
           ("globals", "own copy of a global variable that other code uses")]


def glued(f):
    """The function as it is with the glue: its run, and what still changes."""
    g, m = f.get("glue", {}), f.get("meaning", {})
    if not g.get("variables"):
        return f
    ok = g.get("verdict") == "accepted"
    m = dict(m, globals=[x for x in m.get("globals", []) if not ok or x in g["left"]])
    out = dict(f, meaning=m)
    if "glue_run" in f:
        out.update(bambu_run=f["glue_run"], model_run=f.get("glue_model", {}))
    return out


def report_glue(fs, whole):
    acc = [f for f in fs if f["bambu"]["verdict"] == "accepted"]
    gl = [f for f in acc if f.get("glue", {}).get("variables")]
    if not gl:
        return
    print(f"\nWith glue: {len(gl)} of {len(acc)} accepted functions reach a variable that can change.\n")
    fb.table(["Bambu, with the glue", "functions"], collections.Counter(f["glue"].get("verdict") for f in gl).most_common())
    b, a = collections.Counter(changed(f) for f in acc), collections.Counter(changed(glued(f)) for f in acc)
    fb.table(["accepted", "without glue", "with glue"], [["meaning unchanged", b[None], a[None]]] + [[t, b[k], a[k]] for k, t in CHANGED])
    ok = [f["glue"] for f in gl if f["glue"].get("verdict") == "accepted"]
    med = statistics.median
    print(f"for each function: variables median {med(g['variables'] for g in ok):.0f}, at most {max(g['variables'] for g in ok)}; "
          f"lines median {med(g['lines'] for g in ok):.0f}, at most {max(g['lines'] for g in ok)}; "
          f"changed references median {med(g['references'] for g in ok):.0f}, at most {max(g['references'] for g in ok)}\n")
    run = [f for f in fs if "bambu_run" in f]
    if not any("glue_run" in f for f in run):
        return

    def why(f):
        x = f["bambu_run"]
        return "refused with the glue" if str(x.get("error", "")).startswith("Bambu: ") else cause(f, "bambu_run", whole(f))
    before = {key(f): why(f) for f in run}
    after = {key(f): EXAMINED_GLUE.get((f["program"], f["function"]), "") or why(glued(f)) for f in run}
    cu = collections.Counter(cause(f, "ursa_run", whole(f)) for f in run)
    cb, ca = collections.Counter(before.values()), collections.Counter(after.values())
    fb.table([f"the same {len(run)} functions", "Ursa Major", "Bambu", "Bambu with glue"],
             [[k, cu[k], cb[k], ca[k]] for k in CAUSES + ["refused with the glue"]])
    fb.table(["before", "after", "functions"], [[x, y, n] for (x, y), n in collections.Counter(
        (before[k], after[k]) for k in before if before[k] != after[k]).most_common()])
    fb.table(["program", "function", "before", "after", "evidence"],
             [[f["program"], f["function"], before[key(f)], after[key(f)],
               str(f["glue_run"].get("bad") or f["glue_run"].get("error") or f["glue_run"].get("log", ""))[-200:].replace("\n", " ")]
              for f in run if "glue_run" in f and after[key(f)] != "right"])
    q = [f for f in run if "glue_run" in f and before[key(f)] == after[key(f)] == "right" and f["glue_run"].get("starts")
         and f["glue_run"]["starts"] == f["bambu_run"].get("starts")]
    if q:
        print(f"cycles, with / without glue, both right: {len(q)} functions, geometric mean "
              f"{statistics.geometric_mean(max(f['glue_run']['cycles'], 1) / max(f['bambu_run']['cycles'], 1) for f in q):.2f}")


def cmd_report(args):
    d = json.load(open(args.file))
    fs = d["accept"]["functions"]
    n = len(fs)
    acc = [f for f in fs if f["bambu"]["verdict"] == "accepted"]
    ch = collections.Counter(changed(f) for f in acc)
    v = collections.Counter(f["vericert"] for f in fs)
    u = collections.Counter(f["ursa"]["verdict"] for f in fs)
    to = sum(f["bambu"]["verdict"] == "timeout" for f in fs)
    print(f"{n} functions of {d['accept']['of']}\n")
    fb.table(["tool", "accepted unchanged", "accepted, meaning changed", "refused", "timeout"], [
        ["Ursa Major", u["accepted"], 0, n - u["accepted"] - u["timeout"], u["timeout"]],
        ["Bambu", ch[None], len(acc) - ch[None], n - len(acc) - to, to],
        ["Vericert", v["accepted"], 0, n - v["accepted"] - v["timeout"], v["timeout"]]])
    fb.table(["how Bambu took it", "functions"], collections.Counter(f["bambu"]["how"] for f in acc).most_common())
    any_ = collections.Counter(k for f in acc for k, _ in CHANGED if f.get("meaning", {}).get(k))
    fb.table(["accepted, meaning changed", "functions", "with this one at all"], [[t, ch[k], any_[k]] for k, t in CHANGED])
    print("no analysis:", sum("error" in f.get("meaning", {"error": 1}) for f in acc), "\n")
    fb.table(["refused because", "functions"], collections.Counter(refusal(f) for f in fs if f not in acc).most_common())
    dom = collections.defaultdict(collections.Counter)
    for f in fs:
        k = "changed" if f in acc and changed(f) else f["bambu"]["verdict"]
        dom[f["domain"]][k] += 1
    fb.table(["domain", "functions", "unchanged", "meaning changed", "refused", "timeout"],
             [[k, sum(c.values()), c["accepted"], c["changed"], c["refused"], c["timeout"]]
              for k, c in sorted(dom.items(), key=lambda x: -sum(x[1].values()))])
    if not any("ursa_run" in f for f in fs):
        return 0

    def whole(f):
        return any(fb.lib_class(x) == "system" for x in f["libs"])
    run = [f for f in fs if "bambu_run" in f]
    allu = [f for f in fs if "ursa_run" in f]
    c = collections.Counter(outcome(f["ursa_run"], whole(f)) for f in allu)
    print("Ursa Major, all functions outside of OpenSSL:", dict(c), "\n")
    cb = collections.Counter(cause(f, "bambu_run", whole(f)) for f in run)
    cu = collections.Counter(cause(f, "ursa_run", whole(f)) for f in run)
    cn = collections.Counter(cause(f, "bambu_run", whole(f)) for f in run if not changed(f))
    fb.table([f"the same {len(run)} functions", "Ursa Major", "Bambu", "Bambu, meaning unchanged"],
             [[k, cu[k], cb[k], cn[k]] for k in CAUSES])
    print("calls compared:", {k: sum(f[k]["calls"] for f in run if f[k].get("calls")) for k in ("ursa_run", "bambu_run")})
    print("\nBambu, neither right nor explained by the run itself:\n")
    fb.table(["program", "function", "cause", "evidence"],
             [[f["program"], f["function"], cause(f, "bambu_run", whole(f)),
               str(f["bambu_run"].get("bad") or f["bambu_run"].get("error") or f["bambu_run"].get("log", ""))[-200:].replace("\n", " ")]
              for f in run if cause(f, "bambu_run", whole(f)) not in ("right", "own globals", "own heap", "a call does nothing")])
    both = [f for f in run if outcome(f["bambu_run"], whole(f)) == "right" == outcome(f["ursa_run"], whole(f))
            and not f["bambu_run"].get("null") and f["bambu_run"].get("cycles") and f["ursa_run"].get("starts")]
    if both:
        def per(f, k):
            return f[k]["cycles"] / f[k]["starts"]
        for t, g in (("no upcalls", [f for f in both if not f["ursa_run"]["upcalls"]]),
                     ("upcalls", [f for f in both if f["ursa_run"]["upcalls"]])):
            if g:
                q = [per(f, "ursa_run") / max(per(f, "bambu_run"), 1) for f in g]
                print(f"cycles, Ursa Major / Bambu, {t}: {len(g)} functions, geometric mean {statistics.geometric_mean(q):.2f}, "
                      f"median {statistics.median(q):.2f}, Ursa Major fewer in {sum(x < 1 for x in q)}")
    report_glue(fs, whole)
    return 0


def dump(out):
    """JSON with one function per line, and no paths of this machine."""
    acc = dict(out["accept"])
    fs = acc.pop("functions")
    text = json.dumps({**out, "accept": {**acc, "functions": ["@"]}})
    text = text.replace('["@"]', "[\n" + ",\n".join(json.dumps(x) for x in fs) + "\n]")
    return re.sub(r"/(?:home|tmp)/[^\s\"\\\\:]*/", "", text) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["accept", "meaning", "run", "glue", "report"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("--work", default="/tmp/ursa-unchanged")
    ap.add_argument("--pilot", type=int, default=0, help="only the first N of the random order")
    ap.add_argument("--sample", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=120, help="of one run of Bambu, in seconds")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    if args.cmd == "report":
        return cmd_report(args)
    args.work = os.path.abspath(args.work)
    os.makedirs(os.path.join(args.work, "tmp"), exist_ok=True)
    path = args.out or os.path.join(HERE, "results", f"unchanged-{datetime.date.today().isoformat()}.json")
    out = json.load(open(path)) if os.path.exists(path) else {"format": "ursa-unchanged-1"}
    out["date"] = datetime.datetime.now().isoformat(timespec="seconds")
    {"accept": cmd_accept, "meaning": cmd_meaning, "run": cmd_run, "glue": cmd_glue}[args.cmd](args, out)
    with open(path, "w") as f:
        f.write(dump(out))
    print("results:", path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
