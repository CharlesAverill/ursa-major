#!/usr/bin/env python3
"""Primitives where constant time is hard, end to end (docs/constant-time.md,
"On real code"): the verdict, the output against published test vectors, the
clock cycles, and the clock and area on an ECP5-85k.

  ct_hard.py run NAME...      verdict, vectors, cycles
  ct_hard.py pnr NAME...      Yosys, then nextpnr with each seed (12 minutes)

NAME: x25519-mono, x25519-bear, aes-bear, mlkem-dec.  The environment is that
of ct_study.py; pnr needs OSS_CAD.  The setting is `big` of ct_study.py, or
HARD_FLAGS after it.
"""
import json
import os
import re
import subprocess
import sys

import ct_study as s

OUT = os.environ.get("HARD_OUT", os.path.join(s.HERE, "results", "ct_hard.json"))
WORK = os.environ.get("HARD_WORK", "/tmp/ct-hard")
EXTRA = os.environ.get("HARD_FLAGS", "").split()
SEEDS = [1, 9, 5, 3, 7, 11]

HEX = """
#include <stdio.h>
static void hex(unsigned char* d, const char* h) { unsigned x; for (; *h; h += 2) { sscanf(h, "%2x", &x); *d++ = x; } }
static int bad = 0;
static void expect(const unsigned char* a, const char* h, int n) {
  unsigned char b[64]; int i, d = 0; hex(b, h); for (i = 0; i < n; i++) d |= a[i] ^ b[i];
  printf("%s\\n", d ? "WRONG" : "right"); bad |= d;
}
"""
# RFC 7748, 5.2: two vectors, and the first iteration of the iterated test
V25519 = [("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4", "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
           "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
          ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d", "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
           "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"),
          ("0900000000000000000000000000000000000000000000000000000000000000",) * 2 +
          ("422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079",)]


def x25519(call):
    return "int main(void) {\n  unsigned char k[32], u[32], r[32];\n" + "".join(
        '  hex(k, "%s"); hex(u, "%s"); %s; expect(r, "%s", 32);\n' % (k, u, call, r) for k, u, r in V25519) + "  return bad;\n}\n"


# FIPS 197, C.1 (AES-128), in both blocks of the bitsliced state
AES = """int main(void) {
  unsigned char k[16], p[16], b[32]; uint32_t c[60], sk[120], q[8]; unsigned nr; int i;
  hex(k, "000102030405060708090a0b0c0d0e0f"); hex(p, "00112233445566778899aabbccddeeff");
  nr = br_aes_ct_keysched(c, k, 16); br_aes_ct_skey_expand(sk, nr, c);
  for (i = 0; i < 4; i++) q[2 * i] = q[2 * i + 1] = br_dec32le(p + 4 * i);
  br_aes_ct_ortho(q); br_aes_ct_bitslice_encrypt(nr, sk, q); br_aes_ct_ortho(q);
  for (i = 0; i < 4; i++) { br_enc32le(b + 4 * i, q[2 * i]); br_enc32le(b + 16 + 4 * i, q[2 * i + 1]); }
  expect(b, "69c4e0d86a7b0430d8cdb78070b4c55a", 16); expect(b + 16, "69c4e0d86a7b0430d8cdb78070b4c55a", 16);
  return bad;
}
"""
# no published vector for the inner function: encryption, then decryption
KEM = """int main(void) {
  static unsigned char pk[KYBER_INDCPA_PUBLICKEYBYTES], sk[KYBER_INDCPA_SECRETKEYBYTES], c[KYBER_INDCPA_BYTES], m[32], n[32], r[32]; int k, i;
  for (k = 0; k < 3; k++) {
    for (i = 0; i < 32; i++) { m[i] = R64(); r[i] = R64(); }
    indcpa_keypair_derand(pk, sk, r); indcpa_enc(c, m, pk, r); indcpa_dec(n, c, sk);
    printf("%s\\n", memcmp(m, n, 32) ? "WRONG" : "right"); bad |= memcmp(m, n, 32);
  }
  return bad;
}
"""
NAMES = {
    "x25519-mono": ("mono/x25519", x25519("crypto_x25519(r, k, u)")),
    # BearSSL: the scalar is big-endian, and the result replaces the point
    "x25519-bear": ("bear/c25519_mul", x25519("{ int i; unsigned char e[32]; for (i = 0; i < 32; i++) e[i] = k[31 - i]; "
                                              "memcpy(r, u, 32); api_mul(r, 32, e, 32, BR_EC_curve25519); }")),
    "aes-bear": ("bear/aes_ct_encrypt", AES),
    "mlkem-dec": ("kyber/indcpa_dec", KEM),
}


def put(name, **kw):
    r = json.load(open(OUT)) if os.path.exists(OUT) else {}
    r.setdefault(name + " ".join([""] + EXTRA), {}).update(kw)
    json.dump(r, open(OUT, "w"), indent=1, sort_keys=True)
    print(name, kw, flush=True)


def build(name, verilog):
    case, main = NAMES[name]
    c = next(c for c in s.CASES if c["name"] == case)
    w = os.path.join(WORK, name + ("-v" if verilog else ""))
    os.makedirs(w, exist_ok=True)
    open(w + "/t.c", "w").write(s.source(c, HEX + main, "big"))
    cmd = s.command(c, "big", EXTRA)
    if verilog:
        cmd.remove("-fno-hardware-verilog")
    return c, w, cmd


def run(name):
    c, w, cmd = build(name, False)
    rc, out = s.sh(cmd + ["-S", "-fhw-constant-time=%s:public=%s" % (c["fn"], c["pub"]), "t.c", "-o", "t.s"], w)
    m = re.search(r"constant time: (.*)", out)
    put(name, unit=c["fn"], flags=" ".join(s.SETTINGS["big"].split() + EXTRA), verdict=m.group(1) if m else out[-300:])
    libs = [os.path.join(s.LIBS, c["root"] + ".a")] if os.path.exists(os.path.join(s.LIBS, c["root"] + ".a")) else []
    rc, out = s.sh(cmd + ["t.c", "-o", "t"] + libs + ["-Wl,-z,muldefs"], w)
    if rc != 0:
        return put(name, error=out[-300:])
    rc, out = s.sh(["./t"], w, env=dict(os.environ, URSA_STATS=w + "/stats.json"), timeout=3000)
    u = json.load(open(w + "/stats.json"))["units"][0]
    put(name, vectors=out.split(), exit=rc, calls=u["starts"], upcalls=u["upcalls"], cycles=(u["cycles"] - u["mem_stall_cycles"]) // u["starts"],
        loads=u["mem_loads"] // u["starts"], stores=u["mem_stores"] // u["starts"])


def pnr(name):
    c, w, cmd = build(name, True)
    oss = os.environ["OSS_CAD"] + "/bin/"
    if os.environ.get("HARD_NETLIST"):      # synthesized before
        return route(name, w, oss)
    rc, out = s.sh(cmd + ["-S", "t.c", "-o", "t.s"], w)
    if rc != 0:
        return put(name, error=out[-300:])
    top = next(f for f in os.listdir(w + "/t.ursa") if f.endswith("_top.v"))
    mod = re.findall(r"^module *(\w+)", open(w + "/t.ursa/" + top).read(), re.M)[-1]
    rc, out = s.sh([oss + "yosys", "-p", "read_verilog -defer -sv %s; hierarchy -top %s; synth_ecp5 -top %s -json %s/syn.json; stat" % (top, mod, mod, w)],
                   w + "/t.ursa", timeout=7200, mem_gb=64)      # 8 GB for aes-bear
    cells = {k: int(n) for k, n in re.findall(r"^ +(LUT4|TRELLIS_FF|MULT18X18D|CCU2C|PFUMX) +(\d+) *$", out[out.rfind("Number of cells"):], re.M)}
    cells.update({k: int(n) for n, k in re.findall(r"^ +(\d+) +(LUT4|TRELLIS_FF|MULT18X18D|CCU2C|PFUMX) *$", out[-3000:], re.M)})
    put(name, yosys=cells or str(rc) + out[-200:])
    if rc == 0:
        route(name, w, oss)


def route(name, w, oss):
    seeds = {}
    for seed in SEEDS:
        try:
            p = subprocess.run([oss + "nextpnr-ecp5", "--85k", "--package", "CABGA381", "--out-of-context", "--json", w + "/syn.json", "--router", "router2",
                                "--freq", "100", "--timing-allow-fail", "--seed", str(seed)], capture_output=True, text=True, timeout=720).stderr
            mhz = re.findall(r"Max frequency for clock.*?: *([\d.]+) MHz", p)
            seeds[seed] = {"mhz": float(mhz[-1]) if mhz else None, "area": re.findall(r"Total (?:LUT4s|DFFs): *\d+", p),
                           "dsp": re.findall(r"MULT18X18D: *\d+", p), "error": re.findall(r"ERROR: .*", p)[:1]}
        except subprocess.TimeoutExpired:
            seeds[seed] = "not routed in 12 minutes"
        put(name, pnr=seeds)
        if isinstance(seeds[seed], dict) and seeds[seed]["error"]:
            break


if __name__ == "__main__":
    for x in sys.argv[2:]:
        {"run": run, "pnr": pnr}[sys.argv[1]](x)
