#!/usr/bin/env python3
"""Is the Verilog that ursa-hwgen printed the circuit of the theorems?

usage: check_verilog.py DIR [-t SECONDS]
  DIR: what `ursa-hwgen -designs prog.kir -o DIR` wrote.  For each NAME_core.design, NAME_ctl.design,
  NAME_poll.design and NAME_ask.design, compares the module of that name in NAME_top.v with it.  Then follows each wire between them and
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
import argparse, concurrent.futures, glob, json, os, re, shutil, subprocess, sys, tempfile, threading, time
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

PART = 4000         # lines of Verilog for each part of a question
MEM = 0             # the most memory of a tool, in bytes, if not 0
class TooBig(Exception): pass

def resident(pid):
    """the memory in use by a process and those that it started (yosys is a script in some packages)"""
    try:
        kb = int(re.search(r"VmRSS:\s*(\d+)", open("/proc/%d/status" % pid).read())[1])
        kids = [int(k) for t in os.listdir("/proc/%d/task" % pid) for k in open("/proc/%d/task/%s/children" % (pid, t)).read().split()]
    except (OSError, TypeError): return 0
    return kb * 1024 + sum(resident(k) for k in kids)

def tool(cmd, timeout):
    """Runs it.  Not with a limit of the address space: then the tools can't start their threads, and say that memory is out."""
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True); t = time.time()
    try:
        while True:
            try:
                out, err = p.communicate(timeout=1); return subprocess.CompletedProcess(cmd, p.returncode, out, err)
            except subprocess.TimeoutExpired:
                if timeout and time.time() - t > timeout: raise
                if MEM and resident(p.pid) > MEM: raise TooBig()
    finally:
        if p.poll() is None: os.killpg(p.pid, 9); p.wait()

def yosys(script): return tool(["yosys", "-q", "-p", script], YOSYS_LIMIT)
YOSYS_LIMIT = 0     # seconds for each step of yosys, if not 0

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
        nq = len(ref.loads)
        top = lambda ps, lines: "\n".join([ps + ");\n" + "\n".join(wires + ["  %s gate(%s);" % (mod, ",\n    ".join(conn))])] + lines + ref.lines)
        loads = [(j, f, x, y) for j, (f, x, y) in enumerate(ref.requests) if f not in (CTL, DAT) and f < BASE]
        for j, (f, x, y) in enumerate(ref.requests):
            if f < BASE or out_code(f): continue
            if "i_%d" % f not in ports: inp("p_i_%d" % f, 64)       # an input that has no use
        fixed = []
        for j, (f, x, y) in enumerate(ref.requests):
            if f in (CTL, DAT): fixed.append("  wire [63:0] answer%d = %s;" % (j, "p_bus_ctl" if f == CTL else "p_bus_dat"))
            elif f >= BASE:
                if out_code(f):
                    fixed.append("  wire [63:0] answer%d = 64'd0;" % j)
                    if "o_%d" % f not in ports: return "output %d is not in the Verilog" % f
                    a.append(("output %d" % f, "p_o_%d == %s" % (f, x)))
                else: fixed.append("  wire [63:0] answer%d = p_i_%d;" % (j, f))
        # A load of the rule gets the answer of the port with the same address, and a port has the address of a
        # load.  Which: every pair is a lot of wide comparisons, so first only the pairs that a simulation finds.  This is
        # sound for any choice: a load that finds no port gets any answer.  If a port still can have another address, it is
        # compared with every load the next time.
        every = {j: [k for k in range(nq) if ref.loads[k] == f] for j, f, x, y in loads}
        # The same simulation compares the two modules: a difference is one, and needs no proof.  The proof can be without an answer
        # for the circuits that are too big (SHA-512 was "not decided" until 2027-01-01, and its Verilog was wrong).
        few, differs = pairs(t, top, v, fixed, loads, ref, nq, a)
        if differs: return "DIFFERENT"
        if nq * len(loads) <= 64: few = None
        chosen, rounds, all_ports, todo = few or every, 0, False, None
        while True:
            body, w, b = list(fixed), list(v), list(a)
            for j, f, x, y in loads:
                w.append(", input [63:0] other%d" % j); body.append("  wire [63:0] else%d_0 = other%d;" % (j, j))
                for n, k in enumerate(chosen[j]):
                    body.append("  wire [63:0] else%d_%d = (p_q%d_arg == {%s, %s}) ? p_q%d_out : else%d_%d;" % (j, n + 1, k, x, y, k, j, n))
                body.append("  wire [63:0] answer%d = else%d_%d;" % (j, j, len(chosen[j])))
            for k in range(nq):
                same = ["p_q%d_arg == {%s, %s}" % (k, x, y) for j, f, x, y in loads if k in chosen[j]]
                b.append(("load q%d is one of the design" % k, "|{%s}" % ", ".join(same) if same else "1'b0"))
            # two ports with the same address give the same: said of those that one load can get its answer from
            pairs_of = sorted({(k, l) for x in (every if all_ports else chosen).values() for k in x for l in x if l < k})
            assumes = ["(p_q%d_arg != p_q%d_arg || p_q%d_out == p_q%d_out)" % (k, l, k, l) for k, l in pairs_of]
            # the answers use wires of the rule and the other way round: Verilog takes any order
            lines = body + ["  wire ok%d = %s; // %s" % (i, c, n) for i, (n, c) in enumerate(b)]
            lines += ["  wire real_memory = &{1'b1%s};" % "".join(", " + c for c in assumes),
                      "  assign wrong = {%s} & {%d{real_memory}};" % (", ".join("!ok%d" % i for i in reversed(range(len(b)))), len(b))]
            r, still = prove(t, top("".join(w) + ", output [%d:0] wrong" % (len(b) - 1), lines) + "\nendmodule\n", len(b), timeout, counters(ref), chosen is every, todo)
            if r is None or chosen is every: return r
            # what is 0 for any answers of a load that finds no port stays so: the next question is about the others
            if still is not None: todo = still
            still = [b[i][0] for i in still or []]; loose = {int(m[1]) for n in still for m in [re.match(r"load q(\d+) ", n)] if m}
            free = loose | set(range(nq)) - {k for x in chosen.values() for k in x}       # first with the loads that have no port yet
            more = {j: x or [k for k in every[j] if k in free] for j, x in chosen.items()}
            if more == chosen: more = {j: sorted(set(x) | {k for k in loose if k in every[j]}) for j, x in chosen.items()}
            rounds += 1
            if more != chosen and rounds < 6: chosen = more
            elif not all_ports: all_ports = True
            elif nq * len(loads) > 3000: return "not decided: open are " + ", ".join(still)[:200]      # with every pair it is too big
            else: chosen = every

def counters(ref):
    """the program counters that the rule asks for"""
    return sorted({int(m[1]) for l in ref.lines for m in [re.search(r"= %d'd(\d+);" % ref.pcw, l)] if m} | {1})

def states(regs, pcs):
    """a testbench's loop: random registers, often 0, small, or the same as another one"""
    n = max(600, min(12 * len(pcs), 4000))
    run = "  integer i, k; reg [31:0] r; reg [63:0] last; reg [31:0] pcs[0:%d];\n  initial begin last = 0;\n" % (len(pcs) - 1)
    run += "".join("    pcs[%d] = %d;\n" % x for x in enumerate(pcs)) + "    for (i = 0; i < %d; i = i + 1) begin\n" % n
    for q in regs: run += "    r = $random; case (r[2:0]) 0: %s = 0; 1: %s = r[7:3]; 2: %s = last; default: %s = {$random, $random}; endcase last = %s;\n" % ((q,) * 5)
    return run + "    q_pc = pcs[i %% %d]; r = $random; if (r[2:0] != 0) q_status = 1;\n    #1;\n" % len(pcs)

def pairs(t, top, v, fixed, loads, ref, nq, goals):
    """{load: ports}: which ports have the address of a load, in a simulation with random registers; and if one of the goals is false in it,
    with a memory that gives each load its answer."""
    if not shutil.which("iverilog"): return None, False
    # the memory: any function of the address
    mem = "  function [63:0] mem(input [127:0] a); reg [63:0] h; begin h = (a[127:64] ^ (a[63:0] * 64'h9E3779B97F4A7C15)) * 64'hD6E8FEB86659FD93; mem = h ^ (h >> 31); end endfunction\n"
    body = fixed + ["  wire [63:0] answer%d = mem({%s, %s});" % (j, x, y) for j, f, x, y in loads]
    body += ["  assign p_q%d_out = mem(p_q%d_arg);" % (k, k) for k in range(nq)]
    body += ["  assign port[%d] = p_q%d_arg;" % (k, k) for k in range(nq)] + ["  assign load[%d] = {%s, %s};" % (n, x, y) for n, (j, f, x, y) in enumerate(loads)]
    body.append("  wire same = &{1'b1%s};" % "".join(", " + c for _, c in goals))
    ins = [re.fullmatch(r"(?:, )?input (\[\d+:0\]) (\S+)", x) for x in v[1:]]
    outs = ["p_q%d_out" % k for k in range(nq)]
    decl = "module tb;\n  reg RST_N = 1;\n" + "".join("  %s %s %s;\n" % ("wire" if m[2] in outs else "reg", m[1], m[2]) for m in ins)
    decl += "  wire [127:0] port[0:%d], load[0:%d];\n" % (max(nq, 1) - 1, max(len(loads), 1) - 1) + mem
    regs = [m for m in ins if m[2] not in outs]
    run = states([m[2] for m in regs], counters(ref))
    run += "    if (!same) $display(\"d 0 0 0\");\n"
    run += "    for (k = 0; k < %d; k = k + 1) $display(\"p %%0d %%0d %%h\", i, k, port[k]);\n    for (k = 0; k < %d; k = k + 1) $display(\"l %%0d %%0d %%h\", i, k, load[k]);\n  end end\nendmodule\n" % (nq, len(loads))
    p = yosys("read_rtlil %s/g.il; write_verilog -noattr %s/gate.v" % (t, t))
    if p.returncode: return None, False
    # iverilog wants declarations before their use
    named = [(m[1], m[2]) if m else (None, l) for l in top("", body).split("\n")[1:] for m in [re.match(r"(  wire \[\d+:0\] \w+) = (.*)", l)]]
    text = decl + "".join(d + ";\n" for d, _ in named if d) + "\n".join("  assign %s = %s" % (d.split()[-1], e) if d else e for d, e in named)
    open(t + "/tb.v", "w").write(text + "\n" + run)
    p = tool(["iverilog", "-g2012", "-o", t + "/tb", t + "/tb.v", t + "/gate.v"], 600)
    if p.returncode: return None, False
    p = tool(["vvp", "-n", t + "/tb"], 600)
    at_port, at_load, size, seen = {}, {}, [f for j, f, x, y in loads], {}
    for l in p.stdout.splitlines():
        side, i, n, z = l.split(); i, n = int(i), int(n)
        if side == "d": return None, True
        if side == "p": seen.setdefault((i, ref.loads[n], z), []).append(n)
        else:
            same = seen.get((i, size[n], z), [])
            if len(same) > 8: continue          # nearly all addresses are 0 in this state: it says nothing, and they are many
            for k in same: at_port.setdefault(k, {}).setdefault(n, set()).add(i); at_load.setdefault(n, {}).setdefault(k, set()).add(i)
    chosen = {j: set() for j, f, x, y in loads}
    def cover(seen, put):        # the fewest partners, greedily, that explain each cycle
        left = set().union(*seen.values())
        while left:
            b = max(seen, key=lambda q: len(seen[q] & left)); put(b); left -= seen[b]
    for k, seen in at_port.items(): cover(seen, lambda n: chosen[loads[n][0]].add(k))
    for n, seen in at_load.items(): cover(seen, lambda k: chosen[loads[n][0]].add(k))
    return {j: sorted(x) for j, x in chosen.items()}, False

def prove(t, text, n, timeout, pcs, last, todo):
    """None if each of the n outputs of chk is 0 for all inputs (of those in todo, if it is given), or why not; and the outputs that are left"""
    open(t + "/chk.v", "w").write(text)
    if os.environ.get("KEEP"): open(os.environ["KEEP"], "w").write(text)
    p = yosys("read_rtlil %s/g.il; read_verilog -sv %s/chk.v; hierarchy -check -top chk; proc; flatten; opt -full; opt_merge -share_all; "
              "opt_clean; write_json %s/flat.json" % (t, t, t))
    if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:], None
    # a big circuit in parts, some of the outputs at a time: yosys needs a lot of memory for single gates
    left = list(range(n)) if todo is None else todo
    for keep in (False, True):          # products with a constant are free at first; then they stay, as additions
        m = text.count("\n") // PART + 1; parts = [left[k::m] for k in range(min(m, len(left)))]
        products, constants = free_products(t, n, pcs, parts, keep); why, left = None, []
        for k, part in enumerate(parts):
            r = decide(t, "read_json %s/free.json; read_verilog -sv %s/top%d.v; hierarchy -check -top top; proc; flatten; opt -full; opt_clean" % (t, t, k), timeout)
            o = None if r is None else still_open(t, timeout)
            if r is None or o == []: continue
            why = why or r; left += [part[i] for i in (range(len(part)) if o is None else o)]
        if why is None or not constants: break
    if why is None or not products or not last: return why, left
    # with products as unknowns they differ: that can be because of the products
    m = json.load(open(t + "/flat.json")); w = m["modules"]["chk"]["ports"]["wrong"]; w["bits"] = [w["bits"][i] for i in left]
    m["modules"]["chk"]["netnames"].pop("wrong", None); json.dump(m, open(t + "/some.json", "w"))
    r = decide(t, "read_json %s/some.json; opt_clean" % t, timeout)
    return r if r is None or r == "DIFFERENT" else r + ", and different if products of different operands are", left

def free_products(t, n, pcs, parts, keep):
    """Takes the multipliers out of flat.json: free.json, where each product is an input, and top0.v, top1.v..
    for some of the n outputs each,
    which says that products of the same operands are the same.  A product of w bits depends on the
    low w bits of its operands only.  If there are many, it says so only of those that have the same operands
    in a simulation, which is sound: the others can be anything.  Returns how many there were, and if some
    have a constant operand; with keep, those stay."""
    j = json.load(open(t + "/flat.json")); m = j["modules"]["chk"]; ports, ms = m["ports"], []
    constant = lambda x: any(all(isinstance(b, str) for b in x["connections"][q]) for q in "AB")
    constants = any(x["type"] == "$mul" and constant(x) for x in m["cells"].values())
    for name in [c for c, x in m["cells"].items() if x["type"] == "$mul" and not (keep and constant(x))]:
        x = m["cells"].pop(name); k = len(ms); num = lambda q: int(x["parameters"][q], 2); w = num("Y_WIDTH")
        for q in "AB":
            b = x["connections"][q]; fill = b[-1] if num("A_SIGNED") and num("B_SIGNED") else "0"
            ports["m%d_%s" % (k, q)] = {"direction": "output", "bits": (b + [fill] * w)[:w]}
        ports["m%d_Y" % k] = {"direction": "input", "bits": x["connections"]["Y"]}
        ms.append(w)
    json.dump(j, open(t + "/free.json", "w"))
    v = ["module top(" + ", ".join("input [%d:0] \\%s " % (len(x["bits"]) - 1, q) for q, x in ports.items() if x["direction"] == "input") + ", output [%d:0] bad);"]
    v += ["  wire [%d:0] \\%s ;" % (len(x["bits"]) - 1, q) for q, x in ports.items() if x["direction"] == "output"]
    v.append("  chk chk(" + ", ".join(".\\%s (\\%s )" % (q, q) for q in ports) + ");")
    same = ["1'b1"]
    every = [(a, b) for a in range(len(ms)) for b in range(a)]
    found = alike(t, ports, ms, pcs) if len(ms) > 24 else None
    if found is not None: every = found
    for a, b in every:
        w = min(ms[a], ms[b]) - 1; lo = lambda k, q: "m%d_%s[%d:0]" % (k, q, w)
        eq = lambda q, r: "(%s == %s)" % (lo(a, q), lo(b, r))
        same.append("(!(%s && %s || %s && %s) || %s)" % (eq("A", "A"), eq("B", "B"), eq("A", "B"), eq("B", "A"), eq("Y", "Y")))
    for k, part in enumerate(parts):
        bits = "{%s}" % ", ".join("wrong[%d]" % i for i in reversed(part))
        open(t + "/top%d.v" % k, "w").write("\n".join([v[0] % (len(part) - 1)] + v[1:] + ["  wire same = &{%s};" % ", ".join(same), "  assign bad = %s & {%d{same}};" % (bits, len(part)), "endmodule"]))
    return len(ms), constants

def alike(t, ports, ms, pcs):
    """pairs of products that have the same operands in each state of a simulation, with the true products"""
    if not shutil.which("iverilog"): return None
    p = yosys("read_json %s/free.json; write_verilog -noattr %s/free.v" % (t, t))
    if p.returncode: return None
    width = lambda q: len(ports[q]["bits"])
    ins = [q for q, x in ports.items() if x["direction"] == "input" and not re.fullmatch(r"m\d+_Y", q)]
    tb = "module tb;\n" + "".join("  reg [%d:0] %s = 0;\n" % (width(q) - 1, q) for q in ins)
    for k, w in enumerate(ms): tb += "  wire [%d:0] m%d_A, m%d_B, m%d_Y; assign m%d_Y = m%d_A * m%d_B;\n" % ((w - 1,) + (k,) * 6)
    tb += "  wire [%d:0] wrong;\n  chk chk(%s);\n" % (width("wrong") - 1, ", ".join(".%s(%s)" % (q, q) for q in ports))
    run = states([q for q in ins if q != "RST_N"], pcs).replace("last = 0;\n", "last = 0; RST_N = 1;\n", 1)
    run += "".join("    $display(\"%d %%h %%h\", m%d_A, m%d_B);\n" % (k, k, k) for k in range(len(ms))) + "  end end\nendmodule\n"
    open(t + "/tb2.v", "w").write(tb + run)
    p = tool(["iverilog", "-g2012", "-o", t + "/tb2", t + "/tb2.v", t + "/free.v"], 600)
    if p.returncode: return None
    p = tool(["vvp", "-n", t + "/tb2"], 600); seen, first, found = [[] for _ in ms], {}, []
    for l in p.stdout.splitlines(): k, x, y = l.split(); seen[int(k)].append(tuple(sorted((x, y))))
    for k, x in enumerate(seen):
        x = (ms[k], hash(tuple(x)))
        if x in first: found.append((k, first[x]))
        else: first[x] = k
    return found

def still_open(t, timeout):
    """the outputs of the last question that are not found to be 0 quickly; None if there is no answer.  An empty list is a proof."""
    try: p = tool(["yosys-abc", "-c", "&read %s/m.aig; &fraig -x; &put; write_aiger -s %s/o.aig" % (t, t)], min(300, timeout))
    except (subprocess.TimeoutExpired, TooBig): return None
    if p.returncode or not os.path.exists(t + "/o.aig"): return None
    with open(t + "/o.aig", "rb") as f: h = f.readline().split(); return [i for i in range(int(h[3]) + int(h[4])) if int(f.readline().split()[0]) != 0]

def decide(t, read, timeout):
    for f in ("m.aig", "o.aig"):
        if os.path.exists(t + "/" + f): os.remove(t + "/" + f)
    p = yosys(read + "; techmap; opt -fast; aigmap; opt_clean; write_aiger %s/m.aig" % t)
    if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:]
    try:
        q = tool(["yosys-abc", "-c", "&read %s/m.aig; &fraig -x; &put; orpos; iprove; dsat" % t], timeout)
    except subprocess.TimeoutExpired:
        return "not decided in %d s" % timeout
    out = q.stdout + q.stderr
    if "UNSATISFIABLE" in out: return None
    return "DIFFERENT" if "SATISFIABLE" in out else "not decided\n" + out[-1500:]

def wires(poll, ask):
    """What feeds each input of the circuits in NAME_top, and each pin: UrsaWrapperWires.net_cycle, with inputs_of for the
    wrapper's inputs, bus_next for the memory's bus, wrapper_gets and poll_pins of UrsaBoardPollNet for the poller,
    and wrapper_in and ask_pins of UrsaAheadWires for the circuit that asks ahead.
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
    if ask:
        a = lambda j, w=64: ("ask.o_%d" % (BASE + 32 + j), 0, w)
        t.update({"ask.i_%d" % (BASE + c): x for c, x in enumerate([o(7, 1), o(5, 1), o(0), pin("m_arready"), pin("m_rvalid"), pin("s_awvalid"), ("m_rdata", 0, 64)])})
        t.update({"m_araddr": a(0), "m_arvalid": a(1, 1), "m_rready": a(2, 1), "ctl.i_%d" % (BASE + 4): a(3), "ctl.i_%d" % (BASE + 5): a(4), "ctl.i_%d" % (BASE + 12): a(5), "ctl.i_%d" % (BASE + 6): a(6)})
    t.update({"s_arready": p(3, 1), "s_rvalid": p(4, 1), "s_rdata": p(5)} if poll else {"s_arready": o(11, 1), "s_rvalid": o(13, 1), "s_rdata": o(15)})
    return t

def check_top(top):
    """NAME_top has wires only: is each one that of the theorems?  The circuits in it are boxes here."""
    text = open(top).read(); name = os.path.basename(top)[:-2]; at = text.index("\nmodule %s(" % name)
    boxes = ["(* blackbox *) " + m[0] + "\nendmodule\n" for m in re.finditer(r"^module (\w+)_(core|ctl|poll|ask)\(.*?\);$", text[:at], re.M | re.S)]
    with tempfile.TemporaryDirectory() as t:
        open(t + "/top.v", "w").write("\n".join(boxes) + text[at:])
        p = yosys("read_verilog -sv %s/top.v; hierarchy -check -top %s; proc; opt_clean; write_json %s/top.json" % (t, name, t))
        if p.returncode: return "yosys could not read it\n" + (p.stdout + p.stderr)[-2000:]
        mods = json.load(open(t + "/top.json"))["modules"]
    m = mods[name]; src, use = {}, {}
    logic = [c for c, x in m["cells"].items() if c not in ("core", "ctl", "poll", "ask")]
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
    want = wires("poll" in m["cells"], "ask" in m["cells"])
    for u, bits in use.items():
        q = u.split(".")[-1]
        if q in ("CLK", "RST_N"): f = (q, 0, 1)
        elif u.startswith("core.q"): f = ("ctl.o_%d" % (BASE + 66 + 3 * int(q[1:-4])), 0, 64)
        elif u == "s_rresp": f = None
        elif u in want: f = want[u]
        elif u.startswith(("ctl.i_", "ask.i_")):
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
    for top in sorted({re.sub(r"_(core|ctl|poll|ask)\.design$", "_top.v", d) for d in ds}):
        why = check_top(top)
        if why is not None: bad = 1
        print("%s: %s" % (os.path.basename(top)[:-2], "same" if why is None else why), flush=True)
    for d in ds:
        top = re.sub(r"_(core|ctl|poll|ask)\.design$", "_top.v", d)
        with concurrent.futures.ThreadPoolExecutor(1) as ex: why = ex.submit(check, d, top, a.t).result()
        if why is not None: bad = 2 if why.startswith("not decided") and bad != 1 else 1
        print("%s: %s" % (os.path.basename(d)[:-7], "same" if why is None else why), flush=True)
    sys.exit(bad)

if __name__ == "__main__":
    main()
