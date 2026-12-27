#!/usr/bin/env python3
"""Is the printed Verilog the circuit of the theorems, for the functions of the fuzzing corpus?

usage: netlist_corpus.py OUT.jsonl [-j N] [-t SECONDS] [--only PROGRAM,...] [--flags "..."]
  Compiles every source file of the corpus with all of its functions in hardware, and checks each unit and
  wrapper with ../hwgen/check_verilog.py.  One line of OUT for each design; designs that are there already
  are not checked again.  Exit status 1 if one differs.
  env: CCOMP, STDLIB, URSA_HWGEN, URSA_CORPORA as for fuzz/fuzz.py; yosys and yosys-abc in PATH."""
import argparse, concurrent.futures as cf, glob, hashlib, json, os, re, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE + "/fuzz", HERE + "/../hwgen"]
import check_verilog, corpus, fuzz

FLAGS = "-fhw-fast -fhw-load-ports=4 -fhw-inline -fhw-inline-loops -fhw-unroll=250 -fhw-sched -fhw-narrow -fhw-simp -fhw-cut-loops -fhw-bind -fhw-chain=12"

def generate(prog, src, flags, d):
    """the designs of one source file: [(name, design, top)], or what went wrong"""
    os.makedirs(d, exist_ok=True)
    env = dict(os.environ, URSA_HWGEN=fuzz.HWGEN)
    rc, out, err = fuzz.run(fuzz.ccomp_cmd(prog, ["-fhardware-functions=*", "-c"] + flags) + [src, "-o", d + "/x.o"], d, 900, env)
    if rc != 0: return [], (out + err).decode(errors="replace")[-300:]
    for k in glob.glob(d + "/*.kir"):
        p = subprocess.run([fuzz.HWGEN, "-designs", k, "-o", d + "/out"], capture_output=True, text=True)
        if p.returncode: return [], (p.stdout + p.stderr)[-300:]
    return [(os.path.basename(f)[:-7], f, re.sub(r"_(core|ctl|poll)\.design$", "_top.v", f)) for f in sorted(glob.glob(d + "/out/*.design"))], None

def digest(design, top):
    return hashlib.sha256((open(design).read() + "\0" + open(top).read()).encode()).hexdigest()

def one(job, limit):
    h, prog, name, design, top = job; t = time.time()
    try: why = check_verilog.check(design, top, limit)
    except subprocess.TimeoutExpired: why = "not decided in %d s" % limit
    except Exception as e: why = "ERROR: %s" % str(e)[-300:]
    return {"id": h, "program": prog, "design": name, "result": "same" if why is None else why[:400], "s": round(time.time() - t, 1)}

def main():
    a = argparse.ArgumentParser(); a.add_argument("out"); a.add_argument("-j", type=int, default=4); a.add_argument("-t", type=int, default=60)
    a.add_argument("--only", default=""); a.add_argument("--flags", default=FLAGS); a = a.parse_args()
    done = {json.loads(l)["id"] for l in open(a.out)} if os.path.exists(a.out) else set()
    only, seen, jobs, bad = [o for o in a.only.split(",") if o], set(), [], 0
    with tempfile.TemporaryDirectory(prefix="ursa-net-") as tmp, cf.ThreadPoolExecutor(a.j) as ex, open(a.out, "a") as out:
        gens = {}
        for prog in corpus.programs():
            if only and not any(prog.name.startswith(o) for o in only): continue
            for src in fuzz.sources(prog):
                key = (src, tuple(prog.cflags))
                if key not in seen:
                    seen.add(key); gens[ex.submit(generate, prog, src, a.flags.split(), "%s/%d" % (tmp, len(gens)))] = (prog.name, src)
        for f in cf.as_completed(gens):
            ds, why = f.result(); name, src = gens[f]
            if why: print("no circuit: %s %s: %s" % (name, os.path.basename(src), why.strip().splitlines()[-1][:160] if why.strip() else "?"), flush=True)
            for n, d, top in ds:
                h = digest(d, top)
                if h not in done: done.add(h); jobs.append((h, name, n, d, top))
        print("%d source files, %d designs to check" % (len(gens), len(jobs)), flush=True)
        n = {}
        for r in (f.result() for f in cf.as_completed([ex.submit(one, j, a.t) for j in jobs])):
            out.write(json.dumps(r) + "\n"); out.flush()
            k = r["result"].split()[0]; n[k] = n.get(k, 0) + 1
            if k in ("DIFFERENT", "ERROR:"): bad = 1; print(r, flush=True)
        print(n)
    sys.exit(bad)

if __name__ == "__main__":
    main()
