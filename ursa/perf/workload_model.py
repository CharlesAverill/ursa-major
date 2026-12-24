#!/usr/bin/env python3
"""Which kernels with memory traffic could beat a Cortex-A53?  A model on paper.

A unit loads one 64-bit word at a time and its clock stops meanwhile; after
each store the CPU is answered and reads the status again.  All numbers are
estimates.  usage: workload_model.py [clock in MHz]"""
import sys
F = float(sys.argv[1]) if len(sys.argv) > 1 else 60.0   # MHz, of the SHA-3 units
CPU = 1.33e3        # MHz
BUS = 150.0         # ns per access of the CPU to the unit
ADAPTER = 6         # cycles of a load besides the latency, measured (sha3log.py cycles)
LAT = (2, 10, 20, 40)

# name, bytes, loads, stores, unit cycles without stalls, A53 cycles, source of the last
K = [
    ("SHA3-256 of a buffer",          136, 17, 0, 48, 1768, "p: OpenSSL keccak1600-armv8.pl, 13 c/B"),
    ("SHA3-512 of a buffer",           72,  9, 0, 48, 1768, "the same permutation"),
    ("Keccak duplex, read and write", 136, 17, 17, 48, 1768, "the same permutation"),
    ("Ascon-Hash256 of a buffer",       8,  1, 0,  6,  140, "e: 12 rounds of 23 instructions"),
    ("SM4-CBC-MAC",                    16,  2, 0, 16,  320, "e: 32 rounds of 20 instructions"),
    ("CRC-64, any polynomial",          8,  1, 0,  1,   16, "e: slicing by 8"),
    ("content-defined chunking",        8,  1, 0,  2,   16, "e: gear hash, 2 c/B"),
    ("PRESENT-80 CBC-MAC",              8,  1, 0,  8,  390, "e: 31 rounds of 25 instructions"),
    ("3DES CBC-MAC",                    8,  1, 0, 12,  700, "e: 48 rounds of 29 instructions"),
    ("3DES CBC, read and write",        8,  1, 1, 12,  700, "the same"),
] + [("SHA3 log, a 32-byte record per %d hashes" % k, 32, 4, 0, 48 * k, 1768 * k, "13 c/B, k permutations")
     for k in (1, 4, 16, 64)]

print("Clock %.0f MHz.  A load at latency L costs as much time as this many A53 cycles per byte," % F)
print("so a kernel with fewer loses, however fast its logic:",
      ", ".join("L=%d: %.0f" % (l, (l + ADAPTER) / F * CPU / 8) for l in LAT))
print("\n| kernel | A53 c/B | speedup, L=" + " | L=".join(map(str, LAT)) + " | A53 cycles from |\n|" + "---|" * (3 + len(LAT)))
for n, b, ld, st, cyc, sw, src in K:
    s = [sw / CPU * 1e3 / ((cyc + (ld + st) * (l + ADAPTER)) / F * 1e3 + st * BUS) for l in LAT]
    print("| %s | %.0f | %s | %s |" % (n, sw / b, " | ".join("%.2f" % x for x in s), src))
print("\np: published; e: our estimate, instructions at two per cycle.")
