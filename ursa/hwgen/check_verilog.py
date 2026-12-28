#!/usr/bin/env python3
"""Is the Verilog that ursa-hwgen printed the circuit of the theorems?

usage: check_verilog.py DIR [-t SECONDS]
  DIR: what `ursa-hwgen -designs prog.kir -o DIR` wrote.  For each NAME_core.design, NAME_ctl.design and
  NAME_poll.design, compares the module of that name in NAME_top.v with it.  Then follows each wire between them and
  to the pins back to its source, and compares it with the one in the theorems.
  Needs yosys and yosys-abc.  Exit status 0: all of them are the same; 1: one differs, or can't be read;
  2: for some there was no answer in time (large products), and the others are the same.

The theorems are about a design's rule (KIR), and about the netlist that Kôika's proved
compiler makes of it.  Kôika's printer writes that netlist as Verilog, and is
trusted.  This is a second way from the rule to a circuit: each operator of the
rule becomes one wire with its width, as KIR.eval_kexpr says.  Yosys then proves,
for all values of the registers and inputs, that both have the same next value of each
register, the same value after a reset, and the same outputs; and that each
load on a port is one of the rule.  It knows nothing of Kôika.  An error in the
printer gets past it only if this script, or yosys, makes the same one."""
import argparse, concurrent.futures, glob, json, os, re, subprocess, sys, tempfile, threading
# expressions of big units are deep; the stack size is that of new threads only
sys.setrecursionlimit(200000); threading.stack_size(512 * 2 ** 20)

DATA = 64
CTL, DAT, BASE = 512, 513, 100000

def parse(text):
    stack, cur = [], []
    for t in re.findall(r"\(|\)|[^\s()]+", text):
        if t == "(": stack.append(cur); cur = []
        elif t == ")": x = cur; cur = stack.pop(); cur.append(x)
        else: cur.append(t)
    return cur[0]

class Ref:
    """The rule as wires; [regs]: name -> width."""
    def __init__(self, d):
        f = {x[0]: x[1:] for x in d[1:]}
        self.pcw, self.rule = int(f["pcwidth"][0]), f["rule"][0]
        self.regs = {"cmd": 2, "status": 2, "pc": self.pcw, "ret": DATA, **{"x" + r: DATA for r in f["regs"]}}
        self.loads = [int(c) for c in f["loads"]]
        self.lines, self.memo, self.requests = [], {}, []

    def wire(self, w, text):
        k = (w, text)
        if k not in self.memo:
            self.memo[k] = "w%d" % len(self.memo)
            self.lines.append("  wire [%d:0] %s = %s;" % (w - 1, self.memo[k], text))
        return self.memo[k], w

    def reg(self, r):
        return r if isinstance(r, str) else "x" + r[1]

    def ex(self, e):
        op, a = e[0], e[1:]
        if op == "const":
            w = int(a[0]); return self.wire(w, "%d'd%d" % (w, int(a[1]) % 2 ** w))
        if op == "read":
            r = self.reg(a[0]); return self.wire(self.regs[r], "q_" + r)
        if op in ("sext", "zext"):
            n = int(a[0]); x, w = self.ex(a[1])
            if n <= w: return self.wire(n, "%s[%d:0]" % (x, n - 1))
            fill = "%s[%d]" % (x, w - 1) if op == "sext" else "1'b0"
            return self.wire(n, "{{%d{%s}}, %s}" % (n - w, fill, x))
        if op == "slice":
            o, n = int(a[0]), int(a[1]); x, w = self.ex(a[2])
            wide, _ = self.wire(w + o + n, "{%d'd0, %s}" % (o + n, x))
            return self.wire(n, "%s[%d:%d]" % (wide, o + n - 1, o))
        if op == "not":
            x, w = self.ex(a[0]); return self.wire(w, "~" + x)
        if op == "mux":
            (c, _), (x, w), (y, v) = map(self.ex, a); assert w == v
            return self.wire(w, "(|%s) ? %s : %s" % (c, x, y))
        if op == "ext":
            (x, _), (y, _) = self.ex(a[1]), self.ex(a[2]); return self.request(int(a[0]), x, y)
        (x, w), (y, v) = self.ex(a[0]), self.ex(a[1])
        if op in OPS2:
            assert w == v, op; return self.wire(w, "%s %s %s" % (x, OPS2[op], y))
        if op in ("lsl", "lsr"): return self.wire(w, "%s %s %s" % (x, "<<" if op == "lsl" else ">>", y))
        if op == "asr": return self.wire(w, "$signed(%s) >>> %s" % (x, y))
        if op == "mulfull":
            p, _ = self.wire(w + v, "{%d'd0, %s}" % (v, x)); q, _ = self.wire(w + v, "{%d'd0, %s}" % (w, y))
            return self.wire(w + v, "%s * %s" % (p, q))
        if op == "concat": return self.wire(w + v, "{%s, %s}" % (x, y))
        if op in CMP:
            assert w == v, op; c, s = CMP[op]
            return self.wire(1, "$signed(%s) %s $signed(%s)" % (x, c, y) if s else "%s %s %s" % (x, c, y))
        raise SystemExit("unknown operator " + op)

    def request(self, f, x, y):
        k = (f, x, y)
        if k not in self.requests: self.requests.append(k)
        return "answer%d" % self.requests.index(k), DATA

    def act(self, a, st):
        """[st]: register -> wire of its next value; the reads see the registers."""
        if a[0] == "skip": return st
        if a[0] == "write":
            r = self.reg(a[1]); x, w = self.ex(a[2]); n = self.regs[r]
            v, _ = self.wire(n, x if n == w else "%s[%d:0]" % (x, n - 1) if n < w else "{%d'd0, %s}" % (n - w, x))
            return {**st, r: v}
        if a[0] == "seq": return self.act(a[2], self.act(a[1], st))
        c, _ = self.ex(a[1]); s1, s2 = self.act(a[2], st), self.act(a[3], st)
        return {r: s1[r] if s1[r] == s2[r] else self.wire(self.regs[r], "(|%s) ? %s : %s" % (c, s1[r], s2[r]))[0] for r in st}

OPS2 = {"and": "&", "or": "|", "xor": "^", "plus": "+", "minus": "-", "mul": "*"}
CMP = {"eq": ("==", 0), "ne": ("!=", 0), "ltu": ("<", 0), "leu": ("<=", 0), "gtu": (">", 0), "geu": (">=", 0),
       "lts": ("<", 1), "les": ("<=", 1), "gts": (">", 1), "ges": (">=", 1)}

def yosys(script):
    return subprocess.run(["yosys", "-q", "-p", script], capture_output=True, text=True)

def check(design, top, timeout):
    mod = os.path.basename(design)[:-len(".design")]
    ref = Ref(parse(open(design).read()))
    with tempfile.TemporaryDirectory() as t:
        # the printed module, with its registers cut: their values are inputs, the next ones outputs
        p = yosys("read_verilog -defer -sv %s; hierarchy -top %s; proc; expose -evert-dff; write_json %s/g.json; write_rtlil %s/g.il" % (top, mod, t, t))
        if p.returncode: return "yosys can't read the module: " + p.stderr[-300:]
        m = json.load(open(t + "/g.json"))["modules"][mod]
        ports, nets = m["ports"], {n: tuple(x["bits"]) for n, x in m["netnames"].items()}
        bits = lambda n: tuple(ports[n]["bits"])
        cut = {n[:-2] for n in ports if n.endswith(".q")}
        inst = {r: next((g for g in cut if bits(g + ".q") == nets.get(r)), None) for r in ref.regs}
        # yosys cuts a register once more for each other name of it or of a part; nothing uses the
        # value of such a copy.  Here it can be anything: if it were used, the proof would fail.
        copies = sorted(cut - set(inst.values()))
        st = ref.act(ref.rule, {r: "q_" + r for r in ref.regs})
        v, a = ["module chk(input RST_N"], []
        wires, conn = [], [".CLK(1'b0)", ".RST_N(RST_N)"]
        def inp(n, w): v.append(", input [%d:0] %s" % (w - 1, n))
        for r, w in ref.regs.items():
            inp("q_" + r, w); g = inst[r]
            if g is None: return "register %s is not in the Verilog" % r
            assert len(ports[g + ".q"]["bits"]) == w, r
            wires.append("  wire [%d:0] d_%s;" % (w - 1, r))
            conn += [".\\%s.q (q_%s)" % (g, r), ".\\%s.d (d_%s)" % (g, r)]
            init = {"pc": 1}.get(r, 0)      # KoikaUnit.kinit
            a.append(("register " + r, "d_%s == (RST_N ? %s : %d'd%d)" % (r, st[r], w, init)))
        for i, g in enumerate(copies):
            inp("copy%d" % i, len(bits(g + ".q"))); conn.append(".\\%s.q (copy%d)" % (g, i))
        for n, x in ports.items():
            w = len(x["bits"])
            if n in ("CLK", "RST_N") or re.search(r"\.[qdcr]$", n): continue
            if x["direction"] == "input": inp("p_" + n, w)
            else: wires.append("  wire [%d:0] p_%s;" % (w - 1, n))
            conn.append(".%s(p_%s)" % (n, n))
        def out_code(c): c -= BASE; return 32 <= c < 64 or c >= 64 and c % 3 == 0
        shown = {"o_cmd": "cmd", "o_status": "status", "o_pc": "pc", "o_ret": "ret"}
        for n, x in ports.items():
            if x["direction"] != "output" or re.search(r"\.[qdcr]$", n): continue
            if re.fullmatch(r"o_(cmd|status|pc|ret|x\d+)", n): a.append(("output " + n, "p_%s == q_%s" % (n, shown.get(n, n[2:]))))
            elif n == "bus_rd": a.append(("output bus_rd", "p_bus_rd == q_%s" % list(ref.regs)[-1]))
        body, assumes = [], []
        nq = len(ref.loads)
        for j, (f, x, y) in enumerate(ref.requests):
            if f in (CTL, DAT): body.append("  wire [63:0] answer%d = %s;" % (j, "p_bus_ctl" if f == CTL else "p_bus_dat"))
            elif f >= BASE:
                if out_code(f):
                    body.append("  wire [63:0] answer%d = 64'd0;" % j)
                    if "o_%d" % f not in ports: return "output %d is not in the Verilog" % f
                    a.append(("output %d" % f, "p_o_%d == %s" % (f, x)))
                else:
                    if "i_%d" % f not in ports: inp("p_i_%d" % f, 64)       # an input that has no use
                    body.append("  wire [63:0] answer%d = p_i_%d;" % (j, f))
            else:       # a load: the answer of the port that has the same address
                inp("other%d" % j, 64); t2 = "other%d" % j
                for k in range(nq):
                    if ref.loads[k] == f: t2 = "(p_q%d_arg == {%s, %s}) ? p_q%d_out : (%s)" % (k, x, y, k, t2)
                body.append("  wire [63:0] answer%d = %s;" % (j, t2))
        for k in range(nq):
            same = ["p_q%d_arg == {%s, %s}" % (k, x, y) for f, x, y in ref.requests if f == ref.loads[k]]
            a.append(("load q%d is one of the design" % k, " || ".join("(%s)" % s for s in same) or "1'b0"))
            assumes += ["p_q%d_arg != p_q%d_arg || p_q%d_out == p_q%d_out" % (k, l, k, l) for l in range(k) if ref.loads[k] == ref.loads[l]]
        v.append(");\n" + "\n".join(wires + ["  %s gate(%s);" % (mod, ",\n    ".join(conn))]))
        # the answers use wires of the rule and the other way round: Verilog takes any order
        v += body + ref.lines
        v += ["  wire ok%d = %s; // %s" % (i, c, n) for i, (n, c) in enumerate(a)]
        v += ["  assign wrong = {%s} & {%d{%s}};" % (", ".join("!ok%d" % i for i in range(len(a))), len(a), " && ".join("(%s)" % c for c in assumes) or "1'b1"), "endmodule\n"]
        v[0] += ", output [%d:0] wrong" % (len(a) - 1)
        text = "\n".join(v)
        open(t + "/chk.v", "w").write(text)
        if os.environ.get("KEEP"): open(os.environ["KEEP"], "w").write(text)
        # one output for each condition, which has to be 0 for all inputs
        p = yosys("read_rtlil %s/g.il; read_verilog -sv %s/chk.v; hierarchy -check -top chk; proc; flatten; opt -full; opt_merge -share_all; "
                  "opt_clean; write_json %s/flat.json" % (t, t, t))
        if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:]
        products = free_products(t, len(a))
        r = decide(t, "read_json %s/free.json; read_verilog -sv %s/top.v; hierarchy -check -top top; proc; flatten; opt -full; opt_clean" % (t, t), timeout)
        if r is None or not products: return r
        # with products as unknowns they differ: that can be because of the products
        r = decide(t, "read_json %s/flat.json" % t, timeout)
        return r if r is None or r == "DIFFERENT" else r + ", and different if products of different operands are"

def free_products(t, n):
    """Takes the multipliers out of flat.json: free.json, where each product is an input, and top.v,
    which says that products of the same operands are the same.  A product of w bits depends on the
    low w bits of its operands only.  Returns how many there were."""
    j = json.load(open(t + "/flat.json")); m = j["modules"]["chk"]; ports, ms = m["ports"], []
    for name in [c for c, x in m["cells"].items() if x["type"] == "$mul"]:
        x = m["cells"].pop(name); k = len(ms); num = lambda q: int(x["parameters"][q], 2); w = num("Y_WIDTH")
        for q in "AB":
            b = x["connections"][q]; fill = b[-1] if num("A_SIGNED") and num("B_SIGNED") else "0"
            ports["m%d_%s" % (k, q)] = {"direction": "output", "bits": (b + [fill] * w)[:w]}
        ports["m%d_Y" % k] = {"direction": "input", "bits": x["connections"]["Y"]}
        ms.append(w)
    json.dump(j, open(t + "/free.json", "w"))
    v = ["module top(" + ", ".join("input [%d:0] \\%s " % (len(x["bits"]) - 1, q) for q, x in ports.items() if x["direction"] == "input") + ", output [%d:0] bad);" % (n - 1)]
    v += ["  wire [%d:0] \\%s ;" % (len(x["bits"]) - 1, q) for q, x in ports.items() if x["direction"] == "output"]
    v.append("  chk chk(" + ", ".join(".\\%s (\\%s )" % (q, q) for q in ports) + ");")
    same = ["1'b1"]
    for a in range(len(ms)):
        for b in range(a):
            w = min(ms[a], ms[b]) - 1; lo = lambda k, q: "m%d_%s[%d:0]" % (k, q, w)
            eq = lambda q, r: "(%s == %s)" % (lo(a, q), lo(b, r))
            same.append("(!(%s && %s || %s && %s) || %s)" % (eq("A", "A"), eq("B", "B"), eq("A", "B"), eq("B", "A"), eq("Y", "Y")))
    v += ["  assign bad = wrong & {%d{%s}};" % (n, " && ".join(same)), "endmodule"]
    open(t + "/top.v", "w").write("\n".join(v))
    return len(ms)

def decide(t, read, timeout):
    p = yosys(read + "; techmap; opt -fast; aigmap; opt_clean; write_aiger %s/m.aig" % t)
    if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:]
    try:
        q = subprocess.run(["yosys-abc", "-c", "&read %s/m.aig; &fraig -x; &put; orpos; iprove; dsat" % t], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "not decided in %d s" % timeout
    out = q.stdout + q.stderr
    if "UNSATISFIABLE" in out: return None
    return "DIFFERENT" if "SATISFIABLE" in out else "not decided\n" + out[-1500:]

def wires(poll):
    """What feeds each input of the circuits in NAME_top, and each pin: UrsaWrapperWires.net_cycle, with inputs_of for the
    wrapper's inputs, bus_next for the memory's bus, and wrapper_gets and poll_pins of UrsaBoardPollNet for the poller.
    A source: (signal, lowest bit, bits); the bits above are 0."""
    o = lambda j, w=64: ("ctl.o_%d" % (BASE + 32 + j), 0, w)
    p = lambda j, w=64: ("poll.o_%d" % (BASE + 32 + j), 0, w)
    pin, addr = (lambda n: (n, 0, 1)), (lambda n: (n, 3, 16))
    err = lambda n: (n, 1, 1)
    ar = [p(0), p(1), p(2)] if poll else [pin("s_arvalid"), addr("s_araddr"), pin("s_rready")]
    i = [("core.o_cmd", 0, 2), ("core.o_status", 0, 2), ("core.o_pc", 0, None), ("core.o_ret", 0, 64),
         pin("m_arready"), pin("m_rvalid"), ("m_rdata", 0, 64), err("m_rresp"), pin("m_awready"), pin("m_wready"), pin("m_bvalid"), err("m_bresp"),
         pin("s_awvalid"), pin("s_wvalid"), addr("s_awaddr"), ("s_wdata", 0, 64), pin("s_bready")] + ar + [("core.bus_rd", 0, 64)]
    t = {"ctl.i_%d" % (BASE + c): x for c, x in enumerate(i)}
    t.update({"core.bus_ctl": o(0), "core.bus_dat": o(1), "m_araddr": o(2), "m_awaddr": o(2), "m_wdata": o(3), "m_wstrb": o(4, 8),
              "m_rready": o(5, 1), "m_bready": o(6, 1), "m_arvalid": o(7, 1), "m_awvalid": o(8, 1), "m_wvalid": o(9, 1),
              "s_awready": o(10, 1), "s_wready": o(10, 1), "s_bvalid": o(12, 1), "s_bresp": None})
    if poll:
        t.update({"poll.i_%d" % (BASE + c): x for c, x in enumerate([pin("s_arvalid"), addr("s_araddr"), pin("s_rready"), o(13, 1), o(15), o(11, 1)])})
    t.update({"s_arready": p(3, 1), "s_rvalid": p(4, 1), "s_rdata": p(5)} if poll else {"s_arready": o(11, 1), "s_rvalid": o(13, 1), "s_rdata": o(15)})
    return t

def check_top(top):
    """NAME_top has wires only: is each one that of the theorems?  The circuits in it are boxes here."""
    text = open(top).read(); name = os.path.basename(top)[:-2]; at = text.index("\nmodule %s(" % name)
    boxes = ["(* blackbox *) " + m[0] + "\nendmodule\n" for m in re.finditer(r"^module (\w+)_(core|ctl|poll)\(.*?\);$", text[:at], re.M | re.S)]
    with tempfile.TemporaryDirectory() as t:
        open(t + "/top.v", "w").write("\n".join(boxes) + text[at:])
        p = yosys("read_verilog -sv %s/top.v; hierarchy -check -top %s; proc; opt_clean; write_json %s/top.json" % (t, name, t))
        if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:]
        mods = json.load(open(t + "/top.json"))["modules"]
    m = mods[name]; src, use = {}, {}
    logic = [c for c, x in m["cells"].items() if c not in ("core", "ctl", "poll")]
    if logic: return "DIFFERENT: more than wires: " + ", ".join(logic[:5])
    for c, x in m["cells"].items():
        if x["type"] != name[:-3] + c: return "DIFFERENT: %s is a %s" % (c, x["type"])
        for q, d in mods[x["type"]]["ports"].items():
            b = x["connections"].get(q, ["not connected"] * len(d["bits"]))
            if d["direction"] == "input": use[c + "." + q] = b
            else: src.update({y: (c + "." + q, k) for k, y in enumerate(b)})
    for q, d in m["ports"].items():
        if d["direction"] == "output": use[q] = d["bits"]
        else: src.update({y: (q, k) for k, y in enumerate(d["bits"])})
    want = wires("poll" in m["cells"])
    for u, bits in use.items():
        q = u.split(".")[-1]
        if q in ("CLK", "RST_N"): f = (q, 0, 1)
        elif u.startswith("core.q"): f = ("ctl.o_%d" % (BASE + 66 + 3 * int(q[1:-4])), 0, 64)
        elif u == "s_rresp": f = None
        elif u in want: f = want[u]
        elif u.startswith("ctl.i_"):
            k, r = divmod(int(q[2:]) - BASE - 64, 3)
            f = ("core.q%d_arg" % k, 64, 64) if r == 0 else ("core.o_x%d" % k, 0, 64) if r == 1 else ("?", 0, 0)
        else: return "DIFFERENT: %s is not in the theorems" % u
        got = [src.get(b, b) for b in bits]
        exp = [(f[0], f[1] + k) if f and (f[2] is None or k < f[2]) else "0" for k in range(len(bits))]
        if u == "s_rresp": exp = ["0", ("ctl.o_%d" % (BASE + 32 + 14), 0)]        # SLVERR after an error of the memory
        if f and f[2] is None: exp = [e if e in src.values() else "0" for e in exp]      # the pc: as wide as it is
        if got != exp: k = [a == b for a, b in zip(got, exp)].index(False); return "DIFFERENT: %s[%d] is %s, not %s" % (u, k, got[k], exp[k])
    lost = [u for u in want if "." not in u and u not in use]
    return "DIFFERENT: no " + ", ".join(lost) if lost else None

def main():
    a = argparse.ArgumentParser(); a.add_argument("dir"); a.add_argument("-t", type=int, default=600); a = a.parse_args()
    ds, bad = sorted(glob.glob(a.dir + "/*.design")), 0
    if not ds: sys.exit("no .design files in %s: ursa-hwgen -designs" % a.dir)
    for top in sorted({re.sub(r"_(core|ctl|poll)\.design$", "_top.v", d) for d in ds}):
        why = check_top(top)
        if why is not None: bad = 1
        print("%s: %s" % (os.path.basename(top)[:-2], "same" if why is None else why), flush=True)
    for d in ds:
        top = re.sub(r"_(core|ctl|poll)\.design$", "_top.v", d)
        with concurrent.futures.ThreadPoolExecutor(1) as ex: why = ex.submit(check, d, top, a.t).result()
        if why is not None: bad = 2 if why.startswith("not decided") and bad != 1 else 1
        print("%s: %s" % (os.path.basename(d)[:-7], "same" if why is None else why), flush=True)
    sys.exit(bad)

if __name__ == "__main__":
    main()
