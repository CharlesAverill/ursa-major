"""The tables of ct_study.py, as Markdown."""
import collections

import ct_study as s

ASIS = ["inline", "fast", "chain16", "branches1", "nochain"]     # flags only
SOURCE = ["libc", "novol", "novol1", "big"]                      # and small changes of the source
ORDER = {"accepted": 0, "assumed": 0, "no leak": 1, "rejected": 2, "error": 3, "timeout": 3}


def pick(x, sets):
    vs = [(ORDER[x[k]["verdict"]], sets.index(k), k) for k in sets if k in x]
    return min(vs)[2] if vs else None


def stage(x):
    """The first stage at which the unit is accepted, or the last verdict."""
    for name, sets in (("flags", ASIS), ("source", SOURCE), ("mem", ["mem"])):
        k = pick(x, sets)
        if k and x[k]["verdict"] in ("accepted", "assumed"):
            return name, k
    k = pick(x, SOURCE + ASIS + ["mem"])
    return x[k]["verdict"], k


def report(res):
    count = collections.defaultdict(collections.Counter)
    rows = []
    for c in s.CASES:
        r = res.get(c["name"], {})
        x = r.get("check", {})
        if not x:
            continue
        st, k = stage(x)
        first = x[pick(x, ASIS)]["verdict"]
        count[c["label"]]["n"] += 1
        count[c["label"]]["asis:" + first] += 1
        count[c["label"]][st] += 1
        sm = " ".join("%s:%s/%s,%s-%s" % (q, v.get("traces"), v.get("addresses"), *v.get("cycles", "??")) for q, v in r.get("sample", {}).items() if "error" not in v)
        rows.append("| %s | %s | %s | %s | %s (%s) | %s |" % (c["name"], c["label"], c["view"], first, st, k, sm))
    print("| function | label | source | flags only | at last (setting) | runs: traces/address traces, cycles |\n|---|---|---|---|---|---|")
    print("\n".join(rows))
    for l, n in count.items():
        print(l, dict(n))
