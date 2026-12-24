"""The tables of ct_study.py, as Markdown (docs/constant-time.md, "On real code")."""
import collections

import ct_study as s

# Settings of the compiler; the same after small changes of the source.  The
# first of each is the one that counts, unless another accepts the unit.
FLAGS = ["inline", "fast", "chain16", "branches1", "nochain"]
SOURCE = ["big", "libc", "novol", "novol1"]


def pick(x, sets):
    return next((k for k in sets if x[k]["verdict"] == "accepted"), sets[0])


def stages(x):
    a = pick(x, FLAGS)
    b = a if x[a]["verdict"] == "accepted" else pick(x, SOURCE)
    c = "mem" if x[b]["verdict"] != "accepted" and "mem" in x and x["mem"]["verdict"] in ("assumed", "no leak") else b
    return a, b, c


def report(res):
    count = collections.defaultdict(collections.Counter)
    ran = collections.Counter()
    print("| function | label | source | flags only | source changed | and mem= | runs: traces/address traces, cycles |")
    print("|---|---|---|---|---|---|---|")
    for c in s.CASES:
        x = res[c["name"]]["check"]
        st = stages(x)
        for name, k in zip(("flags", "source", "mem"), st):
            count[c["label"], name][x[k]["verdict"]] += 1
        runs = {k: v for k, v in res[c["name"]].get("sample", {}).items() if "error" not in v}
        v = runs.get(st[2])
        if x[st[2]]["verdict"] in ("accepted", "assumed"):      # in any setting with this verdict
            v = v or next((v for k, v in runs.items() if k in x and x[k]["verdict"] == x[st[2]]["verdict"]), None)
            ran["not run" if not v else "one trace" if v["traces"] == v["addresses"] == 1 else "VARIES"] += 1
        print("| %s | %s | %s | %s | %s |" % (c["name"], c["label"], c["view"], " | ".join("%s (%s)" % (x[k]["verdict"], k) for k in st),
                                              "" if not v else "%s/%s, %s-%s" % (v["traces"], v["addresses"], *v["cycles"])))
    print()
    for k, n in count.items():
        print(*k, dict(n))
    print("accepted units, run in the setting in which they were accepted:", dict(ran))
