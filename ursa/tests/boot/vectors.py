#!/usr/bin/env python3
"""test.h from test case A.2 of RFC 9858:  vectors.py rfc9858.txt > test.h"""
import re, sys
t = open(sys.argv[1]).read(); t = t[t.index("A.2.  Test Vector for SHAKE256/192\n\n   ---"):t.index("A.3.  Test Vector for SHA-256/256\n\n   ---")]
def part(a, b): return t[t.index(a):t.index(b)]
def bytes_of(s):
    out = ""
    for l in s.splitlines():
        l = l.split("#")[0].split("|")[0]
        m = re.match(r"\s*(?:(?:levels|LMS type|LM-OTS type|I|K|C|q|Nspk|y\[\d+\]|path\[\d+\]|Message)\s+)?([0-9a-f]{2,32})\s*$", l)
        if m: out += m[1]
    return bytes.fromhex(out)
key = bytes_of(part("LMS type    00000014                         # LMS_SHAKE_N24_H5\n   LM-OTS type 00000010                         # LMOTS_SHAKE_N24_W8\n   I", "Figure 6"))
image = bytes_of(part("Message  ", "Figure 7")); sig = bytes_of(part("q           ", "Figure 8"))
assert (len(key), len(sig)) == (48, 4 + 4 + 24 + 26 * 24 + 4 + 5 * 24), (len(key), len(sig))
flip = lambda b, k: b[:k] + bytes([b[k] ^ 1]) + b[k + 1:]
tests = [("the image of the RFC", key, sig, image, 1), ("one bit of the image changed", key, sig, flip(image, 3), 0),
         ("one bit of a chain changed", key, flip(sig, 100), image, 0), ("one bit of the path changed", key, flip(sig, 700), image, 0),
         ("another key", flip(key, 30), sig, image, 0), ("another leaf", key, flip(sig, 3), image, 0)]
print("/* made by vectors.py from RFC 9858, A.2 */\n#include <stdint.h>")
arr = lambda n, b: print("static const uint8_t %s[] = {%s};" % (n, ", ".join("0x%02x" % x for x in b)))
for i, (n, k, s, m, g) in enumerate(tests): arr("key%d" % i, k); arr("sig%d" % i, s); arr("image%d" % i, m)
print("enum { TESTS = %d };\nstatic const struct { const char *name; const uint8_t *key, *sig; uint32_t sig_len; const uint8_t *image; uint32_t len; int good; } tests[] = {" % len(tests))
for i, (n, k, s, m, g) in enumerate(tests): print('  {"%s", key%d, sig%d, sizeof sig%d, image%d, sizeof image%d, %d},' % (n, i, i, i, i, i, g))
print("};")
