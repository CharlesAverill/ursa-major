"""OpenSSL as a fuzzing target.

OpenSSL (libcrypto, libssl, apps, ~200 test programs) is built entirely
with Ursa Major's ccomp through the gcc-compatible wrapper ccomp-gcc.sh,
with assembly, threads, shared libraries and dynamic modules disabled.
CompCert-built OpenSSL passes OpenSSL's own test suite (4051 tests).

A configuration moves one libcrypto function to hardware:

  1. recompile the object that defines it with -fhardware-functions=f
     (ccomp merges the unit's simulation model into the object);
  2. replace that member in a copy of libcrypto.a;
  3. relink one of OpenSSL's self-test programs against the copy;
  4. run it and compare stdout and exit status with the software build.

Only that one object is recompiled, so a configuration takes seconds,
not the ~10 minutes of a full libcrypto build.
"""

import hashlib
import os
import shlex
import shutil
import signal
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
CORPORA = os.environ.get("URSA_CORPORA", os.path.join(HERE, "corpora"))
SRC = os.path.join(CORPORA, "openssl")
BUILD = os.path.join(CORPORA, "openssl-build")
WRAPPER = os.path.join(HERE, "ccomp-gcc.sh")

REPO = ("https://github.com/openssl/openssl.git",
        "c8bd5a57108599ac650bbae77fcabe3109dab2e8")       # openssl-3.6.5

CONFIGURE = [
    "linux-x86_64", "no-asm", "no-threads", "no-thread-pool", "no-default-thread-pool",
    "no-shared", "no-module", "no-dso", "no-dynamic-engine", "no-async", "no-makedepend",
    "no-afalgeng", "no-devcryptoeng", "no-padlockeng", "no-secure-memory", "no-ktls",
    "no-sse2", "no-pic", "no-docs", "no-quic", "no-jitter",
    # gcc's preprocessor (used by CompCert) claims __builtin_*_overflow exist
    "-DOPENSSL_NO_BUILTIN_OVERFLOW_CHECKING",
    # expose POSIX declarations (fdopen, nanosleep, ...) in glibc headers
    "-D_DEFAULT_SOURCE",
]

# (domain, self-test program, libcrypto source files whose functions are fuzzed)
TARGETS = [
    ("crypto", "sha_test", ["crypto/sha/sha256.c", "crypto/sha/sha512.c"]),
    ("crypto", "aesgcmtest", ["crypto/aes/aes_core.c", "crypto/modes/gcm128.c"]),
    ("crypto", "chacha_internal_test", ["crypto/chacha/chacha_enc.c"]),
    ("crypto", "poly1305_internal_test", ["crypto/poly1305/poly1305.c"]),
    ("crypto", "siphash_internal_test", ["crypto/siphash/siphash.c"]),
    ("crypto", "destest", ["crypto/des/des_enc.c", "crypto/des/set_key.c", "crypto/des/ecb_enc.c"]),
    ("crypto", "rc4test", ["crypto/rc4/rc4_enc.c", "crypto/rc4/rc4_skey.c"]),
    ("crypto", "modes_internal_test", ["crypto/modes/cbc128.c", "crypto/modes/ctr128.c",
                                       "crypto/modes/cts128.c"]),
    ("crypto", "sm3_internal_test", ["crypto/sm3/sm3.c"]),
    ("crypto", "sm4_internal_test", ["crypto/sm4/sm4.c"]),
    ("crypto", "curve448_internal_test", ["crypto/ec/curve448/f_generic.c",
                                          "crypto/ec/curve448/scalar.c"]),
    ("crypto", "bntest", ["crypto/bn/bn_asm.c", "crypto/bn/bn_mul.c", "crypto/bn/bn_div.c",
                          "crypto/bn/bn_word.c", "crypto/bn/bn_shift.c"]),
]


def run(cmd, cwd, timeout=600, env=None):
    # in a process group of its own, killed whole on timeout (see fuzz.run)
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env=env, start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return p.returncode, out, err
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, err = p.communicate()
        return "timeout", out or b"", err or b""


def _compiler_fingerprint():
    """The compiler the build used: a build by another ccomp or ursa-hwgen
    is stale (builds never reuse outputs of other inputs)."""
    h = hashlib.sha256()
    for var in ("CCOMP", "URSA_HWGEN", "STDLIB"):
        path = os.environ.get(var, "")
        h.update(var.encode() + b"=" + path.encode() + b"\n")
        if os.path.isfile(path):
            with open(path, "rb") as f:
                h.update(f.read())
    return h.hexdigest()


def ensure_built(log=print):
    """Configure and build OpenSSL with ccomp (once per compiler; ~15 minutes)."""
    stamp = os.path.join(BUILD, ".ursa-compiler")
    fp = _compiler_fingerprint()
    if os.path.isdir(BUILD):
        try:
            with open(stamp) as f:
                old = f.read().strip()
        except OSError:
            old = None
        if old != fp:
            log("OpenSSL was built by another compiler: rebuilding")
            shutil.rmtree(BUILD)
    if os.path.exists(os.path.join(BUILD, "libcrypto.a")) and \
       all(os.path.exists(os.path.join(BUILD, "test", t)) for _, t, _ in TARGETS):
        return True
    if not os.path.isdir(SRC):
        return False
    os.makedirs(BUILD, exist_ok=True)
    env = dict(os.environ, CC=WRAPPER)
    if not os.path.exists(os.path.join(BUILD, "Makefile")):
        log("configuring OpenSSL for ccomp")
        rc, out, err = run(["perl", os.path.join(SRC, "Configure")] + CONFIGURE, BUILD, 600, env)
        if rc != 0:
            log(err.decode(errors="replace")[-2000:])
            return False
    with open(stamp, "w") as f:
        f.write(fp + "\n")
    log("building OpenSSL with ccomp (once, ~15 min)")
    jobs = str(max(1, (os.cpu_count() or 2) // 2))
    run(["make", "-k", "-j" + jobs, "build_libs"], BUILD, 7200, env)
    for _, t, _ in TARGETS:
        run(["make", "test/" + t], BUILD, 1800, env)
    return os.path.exists(os.path.join(BUILD, "libcrypto.a"))


def _make_n(*args):
    p = subprocess.run(["make", "-n"] + list(args), cwd=BUILD, capture_output=True, text=True)
    return p.stdout


def object_of(src):
    """libcrypto object built from src, e.g. crypto/sha/libcrypto-lib-sha256.o."""
    d, f = os.path.split(src)
    return os.path.join(d, "libcrypto-lib-" + f[:-2] + ".o")


def compile_command(src):
    """The ccomp-gcc.sh command OpenSSL's Makefile uses for src (as argv)."""
    obj = object_of(src)
    out = _make_n("-W", os.path.join("..", "openssl", src), obj)
    for line in out.splitlines():
        if "ccomp-gcc.sh" in line and " -c " in line:
            return shlex.split(line)
    raise RuntimeError("no compile command for " + src)


def absolutize(argv):
    res, nxt_o = [], False
    for a in argv:
        if a.startswith("-I") and len(a) > 2 and not os.path.isabs(a[2:]):
            a = "-I" + os.path.join(BUILD, a[2:])
        elif a.endswith(".c") and not os.path.isabs(a):
            a = os.path.normpath(os.path.join(BUILD, a))
        res.append(a)
    return res


def functions_of(src):
    rc, out, _ = run(["nm", "--defined-only", os.path.join(BUILD, object_of(src))], BUILD)
    names = []
    for line in out.decode().splitlines():
        p = line.split()
        if len(p) == 3 and p[1] in ("T", "t") and not p[2].startswith("__ursa"):
            names.append(p[2])
    return sorted(set(names))


def link_command(test, work):
    out = _make_n("-W", f"test/{test}-bin-{test}.o", f"test/{test}")
    cmd = " ".join(l.strip().rstrip("\\") for l in out.splitlines()
                   if l.strip() and not l.startswith("rm "))
    cmd = cmd[cmd.index("ccomp-gcc.sh"):]
    argv = shlex.split(cmd)
    argv[0] = WRAPPER
    res, skip = [], False
    for a in argv[1:]:
        if skip:
            skip = False
            continue
        if a == "-o":
            res += ["-o", os.path.join(work, "prog")]
            skip = True
        elif a == "-L.":
            res += ["-L" + work, "-L" + BUILD]
        elif a.endswith(".o") or a.endswith(".a"):
            res.append(os.path.join(BUILD, a))
        else:
            res.append(a)
    return [WRAPPER] + res


def reference(test):
    rc, out, _ = run([os.path.join(BUILD, "test", test)], BUILD, 600)
    rc2, out2, _ = run([os.path.join(BUILD, "test", test)], BUILD, 600)
    if rc != rc2 or out != out2:
        return None                     # nondeterministic output: not usable
    return {"rc": rc, "out": out}


def test_config(test, src, fn, ref, work, timeout):
    """Move [fn] (defined in [src]) to hardware and rerun [test]."""
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ, CCOMP_ARGS=os.environ.get("CCOMP_ARGS", "") +
               f" -fhardware-functions={fn} -fno-hardware-verilog")
    obj = os.path.join(work, os.path.basename(object_of(src)))
    cc = absolutize(compile_command(src))
    i = cc.index("-o")
    cc[i + 1] = obj
    rc, out, err = run(cc, work, timeout, env)
    if rc != 0:
        msg = (out + err).decode(errors="replace").strip().splitlines()
        reason = next((l for l in msg if "error" in l.lower()), msg[-1] if msg else "?")
        return {"hw": [fn], "src": src, "outcome": "HWFAIL",
                "reason": "build timeout" if rc == "timeout" else reason[:300]}
    nunits = sum(open(os.path.join(work, f)).read().count("(design")
                 for f in os.listdir(work) if f.endswith(".kir"))
    if nunits == 0:
        return {"hw": [fn], "src": src, "outcome": "NOTHW", "reason": "no unit generated (inlined?)"}
    lib = os.path.join(work, "libcrypto.a")
    shutil.copy(os.path.join(BUILD, "libcrypto.a"), lib)
    rc, _, err = run(["ar", "r", lib, obj], work, 120)
    rc, out, err = run(link_command(test, work), work, timeout)
    if rc != 0:
        return {"hw": [fn], "src": src, "outcome": "HWFAIL",
                "reason": "link: " + err.decode(errors="replace").strip()[-300:]}
    rc, out, err = run([os.path.join(work, "prog")], BUILD, timeout)
    res = {"hw": [fn], "src": src, "units": nunits}
    if rc == "timeout":
        res.update(outcome="HWTIMEOUT")
    elif rc == ref["rc"] and out == ref["out"]:
        res.update(outcome="PASS")
    elif isinstance(rc, int) and rc < 0:
        res.update(outcome="CRASH", reason=f"signal {-rc}; " + err.decode(errors="replace")[-300:])
    else:
        res.update(outcome="MISMATCH",
                   reason=f"exit {rc} vs {ref['rc']}; stdout {len(out)} vs {len(ref['out'])} bytes")
    return res
