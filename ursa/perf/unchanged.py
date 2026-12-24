#!/usr/bin/env python3
"""The functions of fallback.py, unchanged, given to Bambu (docs/evaluation.md §9).

  unchanged.py accept  [-j N] [--pilot N]   does Bambu (and Ursa Major) take it?
  unchanged.py meaning [-j N]               what an accepted circuit leaves out
  unchanged.py run     [-j N] [--sample N]  co-simulation against software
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
import subprocess
import sys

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
        self.d = json.load(open(BASE))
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
        return out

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


def wrapper(src, fn, work):
    """C text of [TOP]: pointers and structures go through 64-bit integers."""
    ret, params = signature(src, fn, work)
    ps, args = [], []
    for i, (q, dq) in enumerate(params):
        plain = re.sub(r"\b(const|volatile|restrict)\b", "", dq).strip()
        q1 = re.sub(r"\s*\b(const|volatile|restrict)$", "", q)
        if "*" in dq:
            ps.append(f"unsigned long p{i}")
            args.append(f"({q1})p{i}")
        elif re.match(r"(struct|union) ", plain):
            ps.append(f"unsigned long p{i}")
            args.append(f"*({q1} *)p{i}")
        else:
            ps.append(f"{q1} p{i}")
            args.append(f"p{i}")
    call = f"{fn}({', '.join(args)})"
    probe = f"typedef __typeof__({fn}) unchanged_fn;\n"
    if ret == "void":
        body, rt = call + ";", "void"
    elif "*" in ret:
        body, rt = f"return (unsigned long){call};", "unsigned long"
    else:
        s = os.path.join(work, "isstruct.c")
        open(s, "w").write(open(src).read() + f"\n{ret} *unchanged_x; int unchanged_y[__builtin_classify_type(*unchanged_x) >= 12 ? -1 : 1];\n")
        rc, _, _ = fb.sh(["clang-16", "-fsyntax-only", "-w", s], work, 60, bambu_env())
        if rc == 0:
            body, rt = f"return {call};", ret
        else:
            ps.insert(0, "unsigned long ret")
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
            if x in KEYWORDS:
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
            ("static function", r"File not found: \S*(external-symbols.txt)"),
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


def accept_bambu(c, r, work, timeout, keep=False):
    """The tries of the protocol; the one that worked is the last."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    tries, fn, done = [], r["function"], []
    top, flags, libm, wrap = fn, BAMBU, [], None        # libm only when needed: it adds 20 s to a run
    try:
        rels = [r["file"]] + c.files(r)
        full = [c.preprocessed(r, f, work, i) for i, f in enumerate(rels)]
        srcs = list(full)

        def cut():
            used, new = {fn}, []
            for i, s in enumerate(full):
                new.append(s[:-2] + "s.c")
                used |= slice_file(s, used, new[-1])
            return new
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
                if any(MATH.fullmatch(f) for f in x["why"]) and not libm:
                    libm = ["-lm"]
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
    """The compiler and ursa-hwgen, up to the Verilog of the unit."""
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    try:
        u = c.unit(r["program"], r["file"])
        env, out = dict(u.env), os.path.join(work, "out.s")
        f = ["-fhardware-functions=" + r["function"]] + URSA_FLAGS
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


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["accept", "meaning", "run", "report"])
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
    {"accept": cmd_accept, "meaning": globals().get("cmd_meaning"), "run": globals().get("cmd_run")}[args.cmd](args, out)
    with open(path, "w") as f:
        json.dump(out, f, indent=0)
        f.write("\n")
    print("results:", path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
