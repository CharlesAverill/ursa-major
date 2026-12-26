#!/usr/bin/env python3
"""Is the Verilog that ursa-hwgen printed the circuit of the theorems?

usage: check_verilog.py DIR [-t SECONDS]
  DIR: what `ursa-hwgen -designs prog.kir -o DIR` wrote.  For each NAME_core.design, NAME_ctl.design and
  NAME_poll.design, compares the module of that name in NAME_top.v with it.
  Needs yosys.  Exit status 0: all of them are the same.

The theorems are about a design's rule (KIR), and about the netlist that Kôika's proved
compiler makes of it.  Kôika's printer writes that netlist as Verilog, and is
trusted.  This is a second way from the rule to a circuit: each operator of the
rule becomes one wire with its width, as KIR.eval_kexpr says.  Yosys then proves,
for all values of the registers and inputs, that both have the same next value of each
register, the same value after a reset, and the same outputs; and that each
load on a port is one of the rule.  It knows nothing of Kôika.  An error in the
printer gets past it only if this script, or yosys, makes the same one."""
import argparse, glob, json, os, re, subprocess, sys, tempfile

DATA = 64
CTL, DAT, BASE = 512, 513, 100000

def parse(text):
    stack, cur = [], []
    for t in re.findall(r"\(|\)|[^\s()]+", text):
        if t == "(": stack.append(cur); cur = []
        elif t == ")": x = cur; cur = stack.pop(); cur.append(x)
        else: cur.append(t)
    return cur[0]

def has_ext(e): return isinstance(e, list) and (e[0] == "ext" or any(map(has_ext, e[1:])))

class Ref:
    """The rule as wires; [regs]: name -> width."""
    def __init__(self, d):
        f = {x[0]: x[1:] for x in d[1:]}
        self.pcw, self.rule = int(f["pcwidth"][0]), f["rule"][0]
        self.regs = {"cmd": 2, "status": 2, "pc": self.pcw, "ret": DATA, **{"x" + r: DATA for r in f["regs"]}}
        self.loads = [int(c) for c in f["loads"]]
        self.lines, self.memo, self.requests, self.path = [], {}, [], "1'b1"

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
            (c, _), here = self.ex(a[0]), self.path
            yes, no = self.gates(a[0], c)
            self.path = yes; x, w = self.ex(a[1])
            self.path = no; y, v = self.ex(a[2])
            self.path = here; assert w == v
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
        k = (f, x, y, self.path)
        if k not in self.requests: self.requests.append(k)
        return "answer%d" % self.requests.index(k), DATA

    def gates(self, e, c):
        """A load that is not reached has address 0, but for conditions that need an answer (KIRopt.gand)."""
        return [self.path if has_ext(e) else self.wire(1, "%s & %s(|%s)" % (self.path, n, c))[0] for n in ("", "~")]

    def act(self, a, st):
        """[st]: register -> wire of its next value; the reads see the registers."""
        if a[0] == "skip": return st
        if a[0] == "write":
            r = self.reg(a[1]); x, w = self.ex(a[2]); n = self.regs[r]
            v, _ = self.wire(n, x if n == w else "%s[%d:0]" % (x, n - 1) if n < w else "{%d'd0, %s}" % (n - w, x))
            return {**st, r: v}
        if a[0] == "seq": return self.act(a[2], self.act(a[1], st))
        c, _ = self.ex(a[1]); here = self.path
        yes, no = self.gates(a[1], c)
        self.path = yes; s1 = self.act(a[2], st)
        self.path = no; s2 = self.act(a[3], st)
        self.path = here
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
        for j, (f, x, y, path) in enumerate(ref.requests):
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
            same = ["p_q%d_arg == (%s ? {%s, %s} : 128'd0)" % (k, c, x, y) for f, x, y, c in ref.requests if f == ref.loads[k]]
            a.append(("load q%d is one of the design" % k, " || ".join("(%s)" % s for s in same) or "1'b0"))
            assumes += ["p_q%d_arg != p_q%d_arg || p_q%d_out == p_q%d_out" % (k, l, k, l) for l in range(k) if ref.loads[k] == ref.loads[l]]
        v.append(");\n" + "\n".join(wires + ["  %s gate(%s);" % (mod, ",\n    ".join(conn))]))
        # the answers use wires of the rule and the other way round: Verilog takes any order
        v += body + ref.lines
        v += ["  always @* assume (%s);" % c for c in assumes]
        v += ["  always @* assert (%s); // %s" % (c, n) for n, c in a] + ["endmodule\n"]
        open(t + "/chk.v", "w").write("\n".join(v))
        if os.environ.get("KEEP"): open(os.environ["KEEP"], "w").write("\n".join(v))
        p = yosys("read_rtlil %s/g.il; read_verilog -formal -sv %s/chk.v; hierarchy -check -top chk; proc; flatten; chformal -lower; opt -full; opt_merge -share_all; "
                  "opt_clean; sat -verify -prove-asserts -set-assumes -timeout %d -show-inputs chk" % (t, t, timeout))
        if p.returncode == 0: return None
        out = p.stdout + p.stderr
        if re.search(r"time ?out|interrupted", out, re.I): return "not decided in %d s" % timeout
        return ("DIFFERENT\n" if "proof did fail" in out else "yosys could not check it\n") + out[-3000:]

def main():
    a = argparse.ArgumentParser(); a.add_argument("dir"); a.add_argument("-t", type=int, default=600); a = a.parse_args()
    ds, bad = sorted(glob.glob(a.dir + "/*.design")), 0
    if not ds: sys.exit("no .design files in %s: ursa-hwgen -designs" % a.dir)
    for d in ds:
        top = re.sub(r"_(core|ctl|poll)\.design$", "_top.v", d)
        why = check(d, top, a.t); bad += why is not None
        print("%s: %s" % (os.path.basename(d)[:-7], "same" if why is None else why), flush=True)
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
