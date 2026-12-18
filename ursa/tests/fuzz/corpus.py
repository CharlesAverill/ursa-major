"""The differential-fuzzing corpus: real C programs, compiled by CompCert,
from application domains that use heterogeneous (CPU + accelerator)
computation.  Repositories are fetched at pinned commits (fuzz.py --fetch)
into ursa/tests/fuzz/corpora/ (not committed: see each project's license).
"""

import glob
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
CORPORA = os.environ.get("URSA_CORPORA", os.path.join(HERE, "corpora"))

REPOS = {
    # Crypto
    "crypto-algorithms": ("https://github.com/B-Con/crypto-algorithms.git",
                          "cfbde48414baacf51fc7c74f275190881f037d32"),
    "tiny-AES-c": ("https://github.com/kokke/tiny-AES-c.git",
                   "23856752fbd139da0b8ca6e471a13d5bcc99a08d"),
    "Monocypher": ("https://github.com/LoupVaillant/Monocypher.git",
                   "cb85237e5c149221c2c527ac22d4b6ca523b80d6"),
    # Embedded / real-time: flight control (ROSACE), space (DEBIE),
    # automotive, signal processing, multimedia, crypto kernels
    "tacle-bench": ("https://github.com/tacle/tacle-bench.git",
                    "c6a0d73e47bbd2bc86e34637156fb26dd4d5cf08"),
    # CompCert's own benchmark suite (known to compile with CompCert)
    "CompCert-small-tests": ("https://github.com/AbsInt/CompCert-small-tests.git",
                             "91aefeacc7f310aba81709029ee05d2e91f715bb"),
}


class Program:
    def __init__(self, name, domain, repo, srcs, incs=(), cflags=(), ldflags=(),
                 args=(), rundir=None, desc=""):
        self.name, self.domain, self.repo = name, domain, repo
        self.srcs, self.incs = list(srcs), list(incs)
        # -fall: all of CompCert's optional C features (struct passing,
        # bit fields, long double, ...), as real-world code needs them.
        self.cflags = ["-fall"] + list(cflags)
        self.ldflags, self.args = list(ldflags), list(args)
        self.rundir, self.desc = rundir, desc


# Small, fast subset run by `dune test` (one per domain).
SMOKE = {"crypto/sha256", "crypto/tiny-aes", "flight/rosace-th1",
         "dsp/fir2dim", "kernel/bsort", "compcert/fib"}

CRYPTO_ALGOS = ["aes", "arcfour", "base64", "blowfish", "des", "md2", "md5",
                "rot-13", "sha1", "sha256"]

# TACLeBench programs by domain.  (The multi-threaded "parallel" programs
# are split per thread by TACLeBench; each thread is a separate program.)
TACLE_DOMAINS = {
    "kernel/md5": "crypto", "kernel/sha": "crypto",
    "sequential/rijndael_enc": "crypto", "sequential/rijndael_dec": "crypto",
    "sequential/ndes": "crypto",
    "sequential/adpcm_dec": "dsp", "sequential/adpcm_enc": "dsp",
    "sequential/g723_enc": "dsp", "sequential/gsm_dec": "dsp",
    "sequential/gsm_enc": "dsp", "sequential/audiobeam": "dsp",
    "kernel/fft": "dsp", "kernel/fir2dim": "dsp", "kernel/iir": "dsp",
    "kernel/lms": "dsp", "kernel/filterbank": "dsp", "sequential/fmref": "dsp",
    "sequential/cjpeg_transupp": "multimedia", "sequential/cjpeg_wrbmp": "multimedia",
    "sequential/h264_dec": "multimedia", "sequential/mpeg2": "multimedia",
    "sequential/epic": "multimedia", "sequential/susan": "multimedia",
    "sequential/huff_dec": "multimedia", "sequential/huff_enc": "multimedia",
    "kernel/jfdctint": "multimedia",
    "app/powerwindow": "automotive", "app/lift": "automotive",
    "sequential/statemate": "automotive",
    "sequential/dijkstra": "networking", "sequential/petrinet": "control",
    "sequential/ammunition": "general", "sequential/anagram": "general",
}


def included_c_files(files):
    inc = set()
    for f in files:
        try:
            text = open(f, errors="replace").read()
        except OSError:
            continue
        for m in re.finditer(r'#\s*include\s*"([^"]+\.c)"', text):
            inc.add(os.path.normpath(os.path.join(os.path.dirname(f), m.group(1))))
    return inc


def c_sources(repo, d, exclude=()):
    base = os.path.join(CORPORA, repo)
    files = sorted(glob.glob(os.path.join(base, d, "*.c")))
    files = [f for f in files if os.path.basename(f) not in exclude]
    inc = included_c_files(files)
    return [os.path.relpath(f, base) for f in files if os.path.normpath(f) not in inc]


def programs():
    ps = []
    # --- crypto ---
    for a in CRYPTO_ALGOS:
        ps.append(Program(f"crypto/{a}", "crypto", "crypto-algorithms",
                          [f"{a}.c", f"{a}_test.c"], incs=["."],
                          desc=f"Brad Conte's crypto-algorithms: {a} (with its test vectors)"))
    ps.append(Program("crypto/tiny-aes", "crypto", "tiny-AES-c", ["aes.c", "test.c"],
                      incs=["."], cflags=["-DCBC=1", "-DECB=1", "-DCTR=1", "-DAES128=1"],
                      desc="tiny-AES-c: AES-128 ECB/CBC/CTR test vectors"))
    ps.append(Program("crypto/monocypher", "crypto", "Monocypher",
                      ["src/monocypher.c", "src/optional/monocypher-ed25519.c",
                       "tests/utils.c", "tests/tis-ci.c"],
                      incs=["src", "src/optional", "tests"],
                      desc="Monocypher: ChaCha20, Poly1305, BLAKE2b, X25519, EdDSA, Argon2 (TIS-CI vectors)"))
    # --- TACLeBench ---
    tb = os.path.join(CORPORA, "tacle-bench", "bench")
    for sub in ("kernel", "sequential", "app"):
        for d in sorted(glob.glob(os.path.join(tb, sub, "*"))):
            if not os.path.isdir(d):
                continue
            key = f"{sub}/{os.path.basename(d)}"
            dom = TACLE_DOMAINS.get(key, "kernel")
            rel = os.path.relpath(d, os.path.join(CORPORA, "tacle-bench"))
            incs = [rel] + [os.path.relpath(x, os.path.join(CORPORA, "tacle-bench"))
                            for x in glob.glob(os.path.join(d, "*")) if os.path.isdir(x)]
            ps.append(Program(f"{dom}/{os.path.basename(d)}", dom, "tacle-bench",
                              c_sources("tacle-bench", rel), incs=incs, ldflags=["-lm"],
                              desc=f"TACLeBench {key}"))
    # Flight control: ROSACE (ONERA) longitudinal flight controller, 5 threads
    for t in range(1, 6):
        rel = f"bench/parallel/rosace/thread{t}"
        ps.append(Program(f"flight/rosace-th{t}", "flight", "tacle-bench",
                          c_sources("tacle-bench", rel), incs=[rel], ldflags=["-lm"],
                          # tentative definitions in headers; wcclibm.h #defines int32_t
                          cflags=["-fcommon"] + (["-Wp,-include,stdint.h"] if t == 1 else []),
                          desc=f"ROSACE flight controller (ONERA), thread {t}"))
    # Space: DEBIE-1 (ESA/SSF) instrument software, x86 harness
    rel = "bench/parallel/DEBIE/code"
    ps.append(Program("space/debie", "space", "tacle-bench",
                      c_sources("tacle-bench", rel) + c_sources("tacle-bench", rel + "/harness")
                      + c_sources("tacle-bench", rel + "/arch/x86"),
                      incs=[rel, rel + "/harness", rel + "/arch/x86"], ldflags=["-lm"],
                      desc="DEBIE-1 space debris detector on-board software (ESA), test harness"))
    # --- CompCert's own benchmarks ---
    for n in ["fib", "integr", "qsort", "fft", "fftsp", "fftw", "sha1", "sha3", "aes",
              "almabench", "lists", "binarytrees", "fannkuch", "knucleotide", "mandelbrot",
              "nbody", "nsieve", "nsievebits", "spectral", "vmach", "bisect", "chomp",
              "perlin", "siphash24"]:
        dom = "crypto" if n in ("sha1", "sha3", "aes", "siphash24") else "compcert"
        ps.append(Program(f"compcert/{n}", dom, "CompCert-small-tests", [f"c/{n}.c"],
                          ldflags=["-lm"], rundir="c", desc=f"CompCert test suite: c/{n}.c"))
    return ps
