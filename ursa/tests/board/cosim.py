#!/usr/bin/env python3
"""The board wrapper's Verilog against the state machine of the proofs.

cosim.py gen WRAPPER.v SEED HOLD > tb.v     a test bench: a memory that accepts
    and answers when it likes, and a CPU that calls the unit of loads.c once.
    It prints the wrapper's registers and wires in every clock cycle.
cosim.py check WRAPPER.v trace HOLD REREAD > Cosim.v    a Rocq file that
    computes, for every cycle, what UrsaAdapterFsm.step makes of the
    registers and compares it with those of the next one; for a wrapper with
    one answer, also what UrsaOneAnswer.step1 makes.  It prints how many
    cycles differ (0), and how many there were in each state.
cosim.py same < f.kir > g.kir    each load E becomes E | E, and the one after it
    (E odd ? E : E): the same function, that makes the same request twice or
    more in a cycle.  ccomp makes no such circuit: it puts a loaded value in a
    register, and uses that.
"""
import collections, os, re, sys

def same(t):
    out, i, n = '', 0, 0
    while (j := t.find('(ext ', i)) >= 0:
        k, d = j, 0
        while True:                 # the end of this expression
            d += (t[k] == '(') - (t[k] == ')')
            k += 1
            if d == 0: break
        e = t[j:k]
        out += t[i:j] + ('(or %s %s)' % (e, e) if n % 2 == 0 else '(mux (eq (slice 0 1 %s) (const 1 1)) %s %s)' % (e, e, e))
        i, n = k, n + 1
    return out + t[i:]

if sys.argv[1] == 'same':
    sys.stdout.write(same(sys.stdin.read()))
    sys.exit()
src = open(sys.argv[2]).read()
top = src[src.index('_top('):]
name = re.search(r'module (\w+_top)\(', src)[1]
sizes = [int(x) for x in re.findall(r"// a load of (\d) bytes", top)]
nq = len(sizes)
xs = re.findall(r'wire\[63:0\] x(\d+);', top)
SAME, NONE = ('-D' + x in os.environ.get('DEFS', '') for x in ('SAME', 'NONE'))
P, N = 1024, 8                      # the arguments: an address, a number; their registers:
RP, RN = re.search(r'\(params (\d+) (\d+)\)', open('loads.kir').read()).groups()
# The registers of the wrapper's circuit: register n of UrsaWrapper is x<n+1>.
REG = lambda n: 'u.ctl.x%d' % (n + 1)
BUSY, CUR, ADDR, WDAT, SIZE, SECOND, LOW, _, _, _, ANSWER = map(REG, range(11))
WAITING, READING, IDX, HELD = map(REG, range(16, 20))
FIELDS = ('u.ctl.pc %s %s %s %s %s %s %s marv mawv mwv %s %s %s %s' % (BUSY, CUR, ADDR, WDAT, SIZE, SECOND, LOW, WAITING, READING, IDX, HELD) +
 ''' u.cmd u.status u.pc u.ret u.w_ctl u.w_dat u.w_ctl[0] marr mrv mrd mawr mwr mbv (awv&&!bv) aw[18:3] wd (arv&&!rv) ar[18:3] ''' + READING).split()
F0 = len(FIELDS)
ONE = re.search(r'reg\[63:0\] x11 ', src[src.index('_ctl('):]) is not None    # one register for all answers (wrap, [single])

def gen(seed, hold):
    row = FIELDS + ['u.x' + x for x in xs] + [t % k for k in range(nq) for t in ('u.q%d[127:64]', REG(64 + 3 * k).replace('%', '%%') + '%.0s', 'u.lat%d')] + ONE * [ANSWER]
    print('''`timescale 1ns/1ps
module tb;
reg CLK=0,RST_N=0; reg[18:0] aw=0,ar=0; reg awv=0,arv=0; reg[63:0] wd=0; wire bv,rv,awr,arr; wire[63:0] rd;
wire[63:0] maw,mar,mwd; wire[7:0] ms; wire mawv,mwv,marv,mbr,mrr;
reg rgo,bgo,marr,mawr,mwr; reg prd=0,paw=0,pw=0; reg[63:0] prda,pawa,pwd; reg[7:0] pws;
reg[7:0] mem[0:4095]; wire mrv=prd&&rgo, mbv=paw&&pw&&bgo; wire[63:0] mrd;
genvar g; generate for(g=0;g<8;g=g+1) assign mrd[8*g+:8]=mem[(prda+g)&4095]; endgenerate
%s u(.CLK(CLK),.RST_N(RST_N),.s_awaddr(aw),.s_awvalid(awv),.s_awready(awr),.s_wdata(wd),.s_wstrb(8'hff),.s_wvalid(awv),
 .s_bvalid(bv),.s_bready(1'b1),.s_araddr(ar),.s_arvalid(arv),.s_arready(arr),.s_rdata(rd),.s_rvalid(rv),.s_rready(1'b1),
 .m_awaddr(maw),.m_awvalid(mawv),.m_awready(mawr),.m_wdata(mwd),.m_wstrb(ms),.m_wvalid(mwv),.m_wready(mwr),
 .m_bresp(2'b0),.m_bvalid(mbv),.m_bready(mbr),
 .m_araddr(mar),.m_arvalid(marv),.m_arready(marr),.m_rdata(mrd),.m_rresp(2'b0),.m_rvalid(mrv),.m_rready(mrr));
integer i; integer seed=%d; reg[63:0] got;
always #5 CLK=~CLK;
task rnd; begin rgo=$random(seed); bgo=$random(seed); marr=$random(seed); mawr=$random(seed); mwr=$random(seed); end endtask
always @(negedge CLK) if (RST_N) begin rnd; #1
 $display("ROW%s",%s);
 $display("BUS %%0d %%0d %%0d %%0d",mar,maw,mwd,ms); end
always @(posedge CLK) if (RST_N) begin
 if (mrv&&mrr) prd<=0;
 if (mbv&&mbr) begin paw<=0; pw<=0; for(i=0;i<8;i=i+1) if(pws[i]) mem[(pawa+i)&4095]<=pwd[8*i+:8]; end
 if (marv&&marr) begin prd<=1; prda<=mar; end
 if (mawv&&mawr) begin paw<=1; pawa<=maw; end if (mwv&&mwr) begin pw<=1; pwd<=mwd; pws<=ms; end end
task put(input integer r,input [63:0] v); begin @(posedge CLK); #1 aw=r*8; wd=v; awv=1; @(negedge CLK); #2
 while(!awr) begin @(negedge CLK); #2; end @(posedge CLK); #1 awv=0; @(posedge CLK); end endtask
task get(input integer r); begin @(posedge CLK); #1 ar=r*8; arv=1; @(negedge CLK); #2
 while(!arr) begin @(negedge CLK); #2; end @(posedge CLK); #1 arv=0; @(negedge CLK); #2
 while(!rv) begin @(negedge CLK); #2; end got=rd; @(posedge CLK); end endtask
initial begin for(i=0;i<4096;i=i+1) mem[i]=i*7;
 rnd; repeat(3) @(posedge CLK); #1 RST_N=1; put(16+%s,%d); put(16+%s,%d); put(0,1); got=1;
 while(got!=3) get(1); get(3); $display("RET %%0d",got); $finish; end
endmodule''' % (name, seed, ' %0d' * len(row), ','.join(row), RP, P, RN, N))

def software():                     # loads.c
    if NONE:
        s = P
        for i in range(4 * N): s = (s * 3 + (s >> 5 ^ i)) % 2**64
        return s
    mem = [(i * 7) & 255 for i in range(4096)]
    R = lambda a, n: int.from_bytes(bytes(mem[a:a+n]), 'little', signed=True)
    def W(a, n, x): mem[a:a+n] = list((x % 2**(8*n)).to_bytes(n, 'little'))
    s = 0
    for i in range(N):
        t = R(P+i+5, 4) if i & 1 else R(P+i+1, 2)
        s ^= t
        s += R(P+i, 8) + R(P+2*i+1, 2) + R(P+3*i, 4) + R(P+i, 1)
        if SAME:
            x = R(P+8*i+3, 8)
            s += x; t ^= x
            if x & 1: t += x
            s += t
        W(P+40+9*i, 8, s); W(P+7*i+3, 2, i); W(P+5*i+2, 4, s); W(P+i, 1, 3)
    return s % 2**64

def check(trace, hold, reread):
    num = lambda t: 0 if 'x' in t.lower() else int(t)
    rows, bus, ret = [], [], None
    for l in open(trace):
        t = l.split()
        if t[0] == 'ROW': rows.append([num(x) for x in t[1:]])
        if t[0] == 'BUS': bus.append([num(x) for x in t[1:]])
        if t[0] == 'RET': ret = int(t[1])
    # which requests the unit makes in one clock cycle of it
    qs = [[r[F0 + len(xs) + 3 * k] for k in range(nq)] for r in rows if r[21]]
    qs = [[a for a in q if a] for q in qs]
    print('   %d requests in the design, %s; clock cycles of the unit by the number of loads in them: %s; with the same address twice: %d' % (
        nq, 'one answer kept' if ONE else 'an answer kept for each',
        dict(sorted(collections.Counter(map(len, qs)).items())), sum(len(set(q)) < len(q) for q in qs)), file=sys.stderr)
    if ret != software(): sys.exit('cosim: the unit returns %s, the program %d' % (ret, software()))
    st = [(n, r, z, t) for n, z, r, t in re.findall(r"\(store (\d+) (\d+) (\d+) (\d+)\)", open('loads.kir').read())]
    ch = {'1': 'Mint8unsigned', '2': 'Mint16unsigned', '4': 'Mint32', '8': 'Mint64'}
    L = lambda rs: '[%s]' % ';\n'.join('[' + ';'.join(map(str, r)) + ']' for r in rs)
    x = ' '.join('if Pos.eqb p %s%%positive then g r %d else' % (x, F0 + k) for k, x in enumerate(xs))
    q = F0 + len(xs)
    one = '''
From compcert.ursa Require Import UrsaOneAnswer.
Definition one_of (r: list Z) : sys1 uview := let s := sys_of r in let a := s_r uview s in
 mksys1 uview (s_u uview s) (mkregs1 (r_fsm a) (r_done a) (g r %d) (r_busy a) (r_cur a) (r_addr a) (r_wdat a) (r_size a) (r_second a) (r_low a) (r_arv a) (r_awv a) (r_wv a)) (s_c uview s) (s_b uview s) (s_m uview s).
Definition regs1_l (r: regs1) := (o_fsm r, map (o_done r) (seq 0 %d), [o_answer r], o_busy r, Z.of_nat (o_cur r), o_addr r, o_wdat r, o_size r, o_second r, o_low r, (o_arv r, o_awv r, o_wv r)).
Definition chk1 (r n: list Z) : list bool :=
 [ dec eqr (regs1_l (s1_r uview (step1 uview (fun _ _ _ u => u) V stores %s %s (inp_of r) (one_of r)))) (regs1_l (s1_r uview (one_of n)));
   dec eqr (regs_l (s_r uview (full uview V (one_of r)))) (regs_l (s_r uview (sys_of r))) ].''' % (q + 3 * nq, nq, hold, reread) if ONE else '''
Definition chk1 (r n: list Z) : list bool := nil.'''
    print('''From compcert Require Import Coqlib AST.
From compcert.ursa Require Import KIR UrsaAdapterData UrsaAdapterFsm.
Local Open Scope Z_scope. Import ListNotations.
Definition stores : list (positive*(memory_chunk*positive*positive)) := [%s].
Definition codes : list Z := [%s].
Definition rows : list (list Z) := %s.
Definition buses : list (list Z) := %s.
Definition g (r: list Z) (k: nat) := nth k r 0.
Definition b (r: list Z) k := negb (Z.eqb (g r k) 0).
Definition fs (z: Z) := if Z.eqb z 1 then IDLE else if Z.eqb z 2 then READ else if Z.eqb z 3 then WRITE else if Z.eqb z 4 then NEXT else RESUME.
Definition sys_of (r: list Z) : sys uview :=
 {| s_u := mkview (g r 15) (g r 16) (g r 17) (g r 18) (fun p => %s 0) (combine codes (map (fun k => g r (%d + 3 * k)%%nat) (seq 0 %d)));
    s_r := mkregs (fs (g r 0)) (fun k => b r (%d + 3*k+1)%%nat) (fun k => g r (%d+3*k+2)%%nat) (b r 1) (Z.to_nat (g r 2)) (g r 3) (g r 4) (g r 5) (b r 6) (g r 7) (b r 8) (b r 9) (b r 10);
    s_c := mkcregs (b r 11) (b r 12) (g r 13) (g r 14); s_b := mkslave (Some 0) (Some 0) (Some (0,0));
    s_m := fun z => (g r 24 / 256 ^ (z mod 8)) mod 256 |}.
Definition inp_of (r: list Z) : inputs := mkinputs (b r 22) (b r 23) (b r 25) (b r 26) (b r 27) (b r 28) (g r 29) (g r 30) (b r 31) (g r 32).
Definition regs_l (r: regs) := (r_fsm r, map (r_done r) (seq 0 %d), map (r_lat r) (seq 0 %d), r_busy r, Z.of_nat (r_cur r), r_addr r, r_wdat r, r_size r, r_second r, r_low r, (r_arv r, r_awv r, r_wv r)).
Definition creg_l (c: cregs) := (c_waiting c, c_reading c, c_idx c, c_held c).
Definition V := fun u: uview => u.
Definition dec {A} (d: forall x y: A, {x=y}+{x<>y}) (x y: A) : bool := if d x y then true else false.
Definition eqr : forall x y : state * list bool * list Z * bool * Z * Z * Z * Z * bool * Z * (bool*bool*bool), {x=y}+{x<>y}. repeat decide equality. Defined.
Definition eqc : forall x y : bool*bool*Z*Z, {x=y}+{x<>y}. repeat decide equality. Defined.
Definition next (r: list Z) := step uview (fun _ _ _ u => u) V stores %s %s (inp_of r) (sys_of r).
%s
Definition chk (r u n: list Z) : list bool :=
 let s := sys_of r in let i := inp_of r in let a := s_r uview s in let q := %s in
 [ dec eqr (regs_l (s_r uview (next r))) (regs_l (s_r uview (sys_of n))); dec eqc (creg_l (s_c uview (next r))) (creg_l (s_c uview (sys_of n)));
   Z.eqb (w_ctl uview V q i s) (g r 19); Z.eqb (w_dat uview V stores i s) (g r 20); Bool.eqb (ce uview V q s && negb (we uview i s)) (b r 21);
   Z.eqb (word uview s) (g u 0); Z.eqb (word uview s) (g u 1);
   Z.eqb (w_wdata (r_addr a) (r_wdat a) (r_second a)) (g u 2); Z.eqb (w_wstrb (r_addr a) (r_size a) (r_second a)) (g u 3) ] ++ chk1 r n.
Fixpoint go (k: nat) (rs bs: list (list Z)) := match rs, bs with
 | r :: ((n :: _) as rs'), u :: bs' => (if forallb (fun x => x) (chk r u n) then nil else [(k, chk r u n)]) ++ go (S k) rs' bs' | _, _ => nil end.
Definition bad := go 0 rows buses.
Eval vm_compute in (List.length bad, firstn 3 bad).
Eval vm_compute in (List.length rows, map (fun f => List.length (filter (fun r => dec state_eq (fs (g r 0)) f) rows)) [IDLE;READ;WRITE;NEXT;RESUME],
  List.length (filter (fun r => b r 21) rows), List.length (filter (fun r => b r 33) rows)).
Goal List.length bad = O. Proof. vm_compute. reflexivity. Qed.''' % (
        '; '.join('(%s%%positive,(%s,%s%%positive,%s%%positive))' % (n, ch[z], r, s) for n, r, z, s in st),
        ';'.join(str(256 + z) for z in sizes), L(rows), L(bus), x, q, nq, q, q, nq, nq, hold, reread, one, reread))

if sys.argv[1] == 'gen': gen(int(sys.argv[3]), sys.argv[4])
else: check(sys.argv[3], sys.argv[4], sys.argv[5])
