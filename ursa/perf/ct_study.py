#!/usr/bin/env python3
"""The constant-time check on real cryptographic code (docs/constant-time.md,
"On real code").  The functions and their labels are in ct_cases.py.

  ct_study.py check  [-j N] [--only P,Q] [--set S,T]   the verdicts, in several settings
  ct_study.py sample [-j N] [--only P,Q] [-n RUNS]     runs of the units with random secrets
  ct_study.py report                                   the tables, as Markdown

Each function is compiled alone as hardware, from a file that includes the
sources it needs, so that everything it calls can be inlined.  `check` runs
-fhw-constant-time.  `sample` builds the same unit without the check, calls
it from a program with random secrets in its arguments, in memory and in the
registers that the CPU does not write, and compares between the calls: the
number of cycles, the state in each cycle, and the address of every load and
store that the unit makes.

Results go to --out (JSON), which is updated after every function.
Environment: CCOMP, STDLIB, URSA_HWGEN; URSA_CORPORA (fuzz.py --fetch);
CT_EXT, a directory with the other sources (git clones, nothing is run):
  bearssl/src     https://www.bearssl.org/git/BearSSL   7bea48e
  kyber/src       https://github.com/pq-crystals/kyber  3edd5af
  kyber-old/src   the same                              bc8e640~1
  dilithium/src   https://github.com/pq-crystals/dilithium d35ba3f
CT_LIBS, for `sample`: bearssl.a, kyber.a, kyber-old.a and dilithium.a, each
all .c files of src/ or ref/, compiled with gcc (functions that the program
calls and that are not in the file with the unit).
"""
import argparse
import collections
import concurrent.futures as cf
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

from ct_cases import CASES

HERE = os.path.dirname(os.path.abspath(__file__))
FUZZ = os.path.join(HERE, "..", "tests", "fuzz")
CORPORA = os.environ.get("URSA_CORPORA", os.path.join(FUZZ, "corpora"))
EXT = os.environ.get("CT_EXT", os.path.join(CORPORA, "ct"))
CCOMP, STDLIB, HWGEN = (os.environ.get(v, "") for v in ("CCOMP", "STDLIB", "URSA_HWGEN"))
LIBS = os.environ.get("CT_LIBS", os.path.join(EXT, "lib"))
OB, OS = os.path.join(CORPORA, "openssl-build"), os.path.join(CORPORA, "openssl")

ROOTS = {
    "monocypher": (os.path.join(CORPORA, "Monocypher"), []),
    "bearssl": (os.path.join(EXT, "bearssl/src"), ["-Iinc", "-Isrc"]),
    "kyber": (os.path.join(EXT, "kyber/src"), ["-Iref"]),
    "kyber-old": (os.path.join(EXT, "kyber-old/src"), ["-Iref"]),
    "dilithium": (os.path.join(EXT, "dilithium/src"), ["-Iref"]),
    "crypto-algorithms": (os.path.join(CORPORA, "crypto-algorithms"), []),
    "tiny-aes": (os.path.join(CORPORA, "tiny-AES-c"), []),
    "tacle": (os.path.join(CORPORA, "tacle-bench"), []),
    "openssl": (OS, ["-I" + os.path.join(r, d) for r in (OB, OS) for d in
                     (".", "include", "providers/common/include", "providers/implementations/include", "crypto/bn", "crypto/ec", "crypto/ml_kem")]
                + ["-DSTATIC_LEGACY", "-DL_ENDIAN", "-DOPENSSL_BUILDING_OPENSSL", "-DNDEBUG",
                   "-DOPENSSL_NO_BUILTIN_OVERFLOW_CHECKING", "-D_DEFAULT_SOURCE"]),
}
INL = "-fhw-fast -fhw-inline -fhw-inline-loops -fhw-inline-size=4000 -fhw-sched"
SETTINGS = {            # all of them are proved settings: no -fhw-memport
    "inline": INL,
    "fast": "-fhw-fast",
    "chain16": INL + " -fhw-chain=16 -fhw-load-ports=1",
    "branches1": INL + " -fhw-branches=1",
    "nochain": INL + " -fhw-chain=0",
    # changes of the source: memcpy, memmove, memset and memcmp in C, so that
    # they can be inlined; and also without `volatile`
    "libc": INL + " LIBC",
    "novol": INL + " LIBC -Dvolatile=",
    "big": INL + " LIBC -Dvolatile= -fhw-inline-size=1000000",
    # and what is public in memory is declared (the option mem=)
    "mem": INL + " LIBC -Dvolatile= -fhw-inline-size=1000000 MEM",
    "novol1": INL + " LIBC -Dvolatile= -fhw-branches=1",
}
TIMEOUT = 900

PROLOGUE = """
static unsigned char B0[8192] __attribute__((aligned(16))), B1[8192] __attribute__((aligned(16))), B2[8192] __attribute__((aligned(16))),
  B3[8192] __attribute__((aligned(16))), B4[8192] __attribute__((aligned(16))), B5[8192] __attribute__((aligned(16)));
static unsigned long long ct_x = 88172645463325252ull;
static unsigned long long R64(void) { ct_x ^= ct_x << 13; ct_x ^= ct_x >> 7; ct_x ^= ct_x << 17; return ct_x * 2685821657736338717ull; }
#define W32(b) ((unsigned int*)(b))
#define H16(b) ((unsigned short*)(b))
static void ct_fill(unsigned char* b, int kind) {
  int i; for (i = 0; i < 1024; i++) ((unsigned long long*)b)[i] = kind == 1 ? 0 : kind == 2 ? ~0ull : R64();
}
"""
LIBC = """
void *memcpy(void *d, const void *s, unsigned long n) { unsigned long i; for (i = 0; i < n; i++) ((unsigned char *) d)[i] = ((const unsigned char *) s)[i]; return d; }
void *memset(void *d, int c, unsigned long n) { unsigned long i; for (i = 0; i < n; i++) ((unsigned char *) d)[i] = c; return d; }
void *memmove(void *d, const void *s, unsigned long n) {
  unsigned long i;
  if ((unsigned long) d <= (unsigned long) s) for (i = 0; i < n; i++) ((unsigned char *) d)[i] = ((const unsigned char *) s)[i];
  else for (i = n; i > 0; i--) ((unsigned char *) d)[i - 1] = ((const unsigned char *) s)[i - 1];
  return d;
}
"""
# Call k gets random buffers; every eighth has one all zero, or all ones.
MAIN = """
int main(int argc, char** argv) {
  int k, n = %d;
  for (k = 0; k < n; k++) {
    int z = k %% 8 == 7 ? (k >> 3) %% 14 : 99;
    ct_fill(B0, z == 0 ? 1 : z == 7 ? 2 : 0); ct_fill(B1, z == 1 ? 1 : z == 8 ? 2 : 0); ct_fill(B2, z == 2 ? 1 : z == 9 ? 2 : 0);
    ct_fill(B3, z == 3 ? 1 : z == 10 ? 2 : 0); ct_fill(B4, z == 4 ? 1 : z == 11 ? 2 : 0); ct_fill(B5, z == 5 ? 1 : z == 12 ? 2 : 0);
    { %s }
    %s;
  }
  return 0;
}
"""


def sh(cmd, cwd, timeout=TIMEOUT, env=None, mem_gb=int(os.environ.get("CT_MEM_GB", 5))):
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (mem_gb << 30, mem_gb << 30))
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env, start_new_session=True, preexec_fn=limits)
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out.decode(errors="replace")
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        return "timeout", p.communicate()[0].decode(errors="replace")


def source(c, main, setting):
    root = ROOTS[c["root"]][0]
    t = ""
    if c["pre"] and not c["pre"].startswith("DEF:"):
        t += '#include "%s"\n' % os.path.join(root, c["pre"])
    t += "".join('#include "%s"\n' % os.path.join(root, s) for s in c["srcs"])
    if c["pre"].startswith("DEF:"):
        t += c["pre"][4:] + "\n"
    return t + (LIBC if "LIBC" in SETTINGS[setting] else "") + PROLOGUE + main


def command(c, setting, what):
    root, fl = ROOTS[c["root"]]
    return ([CCOMP, "-stdlib", STDLIB] + ["-I" + os.path.join(root, f[2:]) if f.startswith("-I") else f for f in fl + c["flags"]]
            + ["-I" + os.path.dirname(os.path.join(root, c["srcs"][-1])), "-fno-hardware-verilog", "-fhardware-functions=" + c["fn"]]
            + [f for f in SETTINGS[setting].split() if f not in ("LIBC", "MEM")] + what)


def check(c, setting, work):
    os.makedirs(work, exist_ok=True)
    # the call from main keeps a static function alive
    open(work + "/t.c", "w").write(source(c, MAIN % (1, c["init"], c["call"]), setting))
    spec = c["fn"] + (":public=" + c["pub"] if c["pub"] else "") + (":mem=" + c["decl"] if "MEM" in SETTINGS[setting] else "") + ":keep:with-calls"
    t0 = time.time()
    rc, out = sh(command(c, setting, ["-S", "-fhw-constant-time=" + spec, "t.c", "-o", "t.s"]), work)
    r = {"sec": round(time.time() - t0, 1)}
    m = re.search(r": (?:constant time: |(?=no leak through))(.*)", out)
    if rc == "timeout":
        r["verdict"] = "timeout"
    elif not m:
        r.update(verdict="error", msg=out.strip()[-400:])
    else:
        r["msg"] = m.group(1)[:600]
        r["verdict"] = "assumed" if "under an assumption" in m.group(1) else "accepted" if m.group(1).startswith("accepted") else "no leak" if m.group(1).startswith("no leak") else "rejected"
        if (rc == 0) != (r["verdict"] != "rejected"):
            r = dict(r, verdict="error", msg="exit code %s: %s" % (rc, m.group(1)))
    return r


HWWRAP = """#!/bin/sh
# ursa-hwgen, and then trace points in the simulation model
"$CT_HWGEN" "$@" || exit $?
for a in "$@"; do case "$a" in *.kir) python3 "$CT_PATCH" patch "$a" ;; esac; done
"""


def patch(kir):
    """Trace points in ursa_sim.cpp: a hash of (status, state) in each cycle
    and of the addresses, printed at DONE; random leftovers at START."""
    d = kir[:-4] + ".ursa"
    p = os.path.join(d, "ursa_sim.cpp")
    t = open(p).read()
    if "ct_trace" in t:
        return
    regs = re.search(r"^ \(regs([ \d]*)\)", open(kir).read(), re.M).group(1).split()
    t = t.replace("struct ursa_unit_entry {", """struct ct_trace {
  std::uint64_t h = 1469598103934665603ull, a = 1469598103934665603ull, cycles = 0, loads = 0, stores = 0, ups = 0, x = 7;
  bool wr[100000] = {false};
  void add(std::uint64_t& s, std::uint64_t v) { s = (s ^ v) * 1099511628211ull; s ^= s >> 29; }
  std::uint64_t r() { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return x * 2685821657736338717ull; }
};
static ct_trace ct;
struct ursa_unit_entry {""", 1)
    t, n = re.subn(r"(std::uint64_t r = 0; )(std::memcpy\(&r, \(const void\*\)\(std::uintptr_t\) a, (\d)\);)", r"\1ct.add(ct.a, a * 16 + \3); ct.loads++; \2", t)
    t = re.sub(r"(case \d+: )(v = get\(\d+\); std::memcpy\(\(void\*\))", r"\1ct.add(ct.a, a * 16 + 15); ct.stores++; \2", t)
    t, n = re.subn(r"(void step\(\) \{\s*)([^}]*this->cycle\(\);)", r"\1if (ct.cycles++) ct.add(ct.h, get(1) | get(2) << 2); \2", t)
    assert n >= 1
    t = re.sub(r"(    std::uint64_t st = u.get\(1\);\n)", r"""\1    ct.add(ct.h, st | u.get(2) << 2);
    if (st == 2) ct.ups++;
    if (st == 3) { std::fprintf(stderr, "CT %llu %llx %llx %llu %llu %llu\\n", (unsigned long long) ct.cycles, (unsigned long long) ct.h, (unsigned long long) ct.a,
      (unsigned long long) ct.loads, (unsigned long long) ct.stores, (unsigned long long) ct.ups); std::uint64_t x = ct.x; ct = ct_trace(); ct.x = x; }
""", t)
    left = "if (idx == 0 && v == 1) { static const int rs[] = {%s}; for (int q : rs) if (!ct.wr[q]) %%s.set(q, ct.r()); }\n  if (idx < 100000) ct.wr[idx] = true;" % (
        ", ".join(str(16 + int(x)) for x in regs) or "3")
    t = re.sub(r"  (ursa_\w+_get\(\))\.set\(idx, v\);", lambda m: "  " + left % m.group(1) + "\n" + m.group(0), t)
    assert "ct.add(ct.h" in t and "ct.wr[idx]" in t
    open(p, "w").write(t)


def sample(c, setting, runs, work):
    os.makedirs(work, exist_ok=True)
    open(work + "/t.c", "w").write(source(c, MAIN % (runs, c["init"], c["call"]), setting))
    open(work + "/hwgen.sh", "w").write(HWWRAP)
    os.chmod(work + "/hwgen.sh", 0o755)
    env = dict(os.environ, URSA_HWGEN=work + "/hwgen.sh", CT_HWGEN=HWGEN, CT_PATCH=os.path.abspath(__file__))
    what = ["t.c", "-o", "t"]
    if c["root"] == "openssl":
        what += [os.path.join(OB, "libcrypto.a"), "-WUl,-no-pie"]      # (built without PIC)
    elif os.path.exists(os.path.join(LIBS, c["root"] + ".a")):
        what += [os.path.join(LIBS, c["root"] + ".a")]
    what += ["-Wl,-z,muldefs"]
    rc, out = sh(command(c, setting, what), work, env=env, timeout=1800)
    if rc != 0:
        return {"error": "build: " + (out.strip()[-400:] if rc != "timeout" else "timeout")}
    rc, out = sh(["./t"], work, timeout=900)      # what it has done by then is kept
    ls = [l.split()[1:] for l in out.splitlines() if l.startswith("CT ") and len(l.split()) == 7]
    if not ls:
        return {"error": "run: %s %s" % (rc, out[-200:])}
    cyc = [int(l[0]) for l in ls]
    return {"setting": setting, "exit": rc, "calls": len(ls), "traces": len({l[1] for l in ls}), "addresses": len({l[2] for l in ls}),
            "cycles": [min(cyc), max(cyc)], "loads": sorted({int(l[3]) for l in ls})[:3], "stores": sorted({int(l[4]) for l in ls})[:3],
            "stops": sorted({int(l[5]) for l in ls})[:3]}


def failed(r):
    return r is None or r.get("verdict") == "error" or "error" in r


def best(c, res):
    """The setting whose verdict is reported: the first that accepts, or else
    the first without a leak, or else `inline`."""
    vs = res.get(c["name"], {}).get("check", {})
    for want in ("accepted", "assumed", "no leak"):
        for s in SETTINGS:
            if vs.get(s, {}).get("verdict") == want:
                return s
    return "inline"


def main():
    if sys.argv[1:2] == ["patch"]:
        return patch(sys.argv[2])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["check", "sample", "report"])
    ap.add_argument("-j", type=int, default=2)
    ap.add_argument("-n", type=int, default=400)
    ap.add_argument("--only", default="")
    ap.add_argument("--set", default=",".join(SETTINGS))
    ap.add_argument("--out", default=os.path.join(HERE, "results", "ct_study.json"))
    ap.add_argument("--work", default="")
    ap.add_argument("--again", action="store_true", help="also what the result file has already")
    a = ap.parse_args()
    res = json.load(open(a.out)) if os.path.exists(a.out) else {}
    if a.cmd == "report":
        import ct_report
        return ct_report.report(res)
    lock = threading.Lock()
    cases = [c for c in CASES if not a.only or c["name"].startswith(tuple(a.only.split(",")))]
    work = a.work or tempfile.mkdtemp(prefix="ct-study.")

    def save(c, part, key, r):
        with lock:
            e = res.setdefault(c["name"], {})
            (e.setdefault(part, {}) if key else e)[key or part] = r
            with open(a.out + ".tmp", "w") as f:
                json.dump(res, f, indent=1, sort_keys=True)
            os.replace(a.out + ".tmp", a.out)
            print(c["name"], key, r.get("verdict") or r.get("error") or "traces %(traces)s addresses %(addresses)s cycles %(cycles)s stops %(stops)s" % r,
                  r.get("msg", "")[:150].replace("\n", " "), flush=True)

    def one(job):
        c, s = job
        w = os.path.join(work, c["name"].replace("/", "-") + "-" + s + "-" + a.cmd)
        if a.cmd == "check":
            save(c, "check", s, check(c, s, w))
        else:
            save(c, "sample", s, sample(c, s, a.n, w))
        if not a.work:
            shutil.rmtree(w, ignore_errors=True)

    if a.cmd == "check":
        jobs = [(c, s) for s in a.set.split(",") for c in cases]
    else:
        jobs = [(c, s) for c in cases for s in ([best(c, res)] if a.set == ",".join(SETTINGS) else a.set.split(","))]
    jobs = [(c, s) for c, s in jobs if ("MEM" not in SETTINGS[s] or c["decl"]) and (a.again or failed(res.get(c["name"], {}).get(a.cmd, {}).get(s)))]
    with cf.ThreadPoolExecutor(a.j) as pool:
        list(pool.map(one, jobs))


if __name__ == "__main__":
    main()
