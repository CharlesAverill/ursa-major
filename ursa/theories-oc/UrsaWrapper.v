(** * Ursa Major: the board wrapper, as a design

    [NAME_top] stands between a unit, the CPU's AXI4-Lite bus and the
    memory's.  What it does is [UrsaAdapterFsm.step] (and
    [UrsaOneAnswer.step1] for a unit that makes at most one load in a
    cycle).  Here is that machine as a KIR design, [wrap].  Its Verilog
    comes out of Kôika's compiler and printer, as the units' does
    (KoikaPackage), and UrsaWrapperNet proves that its netlist does
    [step].

    Everything outside is an external function of the design:
    - an input is the answer to a request with a code of its own ([I_..]).
      Its operands are 0 and mean nothing;
    - an output is the operand of a request ([O_..]).  A request has to be
      used, so its answer goes to a register that nothing reads; hwgen
      gives 0 as the answer, and synthesis removes the register.
    ursa-hwgen (board.ml) puts wires in place of these requests.

    Not in [step], and here: the registers of the slave side's responses
    ([R_bvalid], [R_rvalid], [R_rdata]: [front], in UrsaWrapperNet), a unit
    that also runs when the CPU does not wait ([waits = false]), and
    [R_fault]: the memory has answered with an error.  The theorems are
    about a memory without errors, and [waits = true].

    Floating point is not here: boardfp.ml has a wrapper for that. *)

Require Import Coqlib AST Memdata.
Require Import KIR KIRwf.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Names *)

(** The registers: numbers below 64 are fixed, and there are three for
    each load.  [KRpc], of 3 bits, holds the state. *)
Definition rg (n: nat) : kreg := KRpseudo (Pos.of_succ_nat n).

Notation R_busy := 0%nat.    Notation R_cur := 1%nat.      Notation R_addr := 2%nat.
Notation R_wdat := 3%nat.    Notation R_size := 4%nat.     Notation R_second := 5%nat.
Notation R_low := 6%nat.     Notation R_arv := 7%nat.      Notation R_awv := 8%nat.
Notation R_wv := 9%nat.      Notation R_answer := 10%nat.
Notation R_waiting := 16%nat. Notation R_reading := 17%nat. Notation R_idx := 18%nat.
Notation R_held := 19%nat.   Notation R_fault := 20%nat.   Notation R_bvalid := 21%nat.
Notation R_rvalid := 22%nat. Notation R_rdata := 23%nat.
Definition R_out (j: nat) : nat := (32 + j)%nat.
Definition R_done (k: nat) : nat := (64 + 3 * k)%nat.
Definition R_lat (k: nat) : nat := (65 + 3 * k)%nat.
Definition R_olat (k: nat) : nat := (66 + 3 * k)%nat.

(** The inputs.  All the codes have six digits: Kôika's printer names an
    instance by the code and a counter, "1" "11" and "11" "1" alike. *)
Notation I_cmd := 100000.      Notation I_status := 100001.   Notation I_pc := 100002.
Notation I_ret := 100003.      Notation I_arready := 100004.  Notation I_rvalid := 100005.
Notation I_rdata := 100006.    Notation I_rerr := 100007.     Notation I_awready := 100008.
Notation I_wready := 100009.   Notation I_bvalid := 100010.   Notation I_berr := 100011.
Notation I_awvalid := 100012.  Notation I_wvalid := 100013.   Notation I_awidx := 100014.
Notation I_wdata := 100015.    Notation I_bready := 100016.   Notation I_arvalid := 100017.
Notation I_aridx := 100018.    Notation I_rready := 100019.   Notation I_bus := 100020.
Definition I_req (k: nat) : Z := 100064 + 3 * Z.of_nat k.     (**r the address of load [k] *)
Definition I_x (p: positive) : Z := 100065 + 3 * Zpos p.      (**r register [p] of the unit *)

(** The outputs. *)
Definition O_ (j: nat) : Z := 100032 + Z.of_nat j.
Definition O_lat (k: nat) : Z := 100066 + 3 * Z.of_nat k.     (**r the answer to load [k] *)

(** ** Expressions *)

Definition cst (w: nat) (v: Z) : kexpr := KEconst w v.
Definition inp (c: Z) : kexpr := KEext c (cst 64 0) (cst 64 0).
Definition rd (n: nat) : kexpr := KEread (rg n).
Definition cut (o w: nat) (e: kexpr) : kexpr := KEunop (KSlice o w) e.
Definition zx (e: kexpr) : kexpr := KEunop (KZExt 64) e.
Definition inb (c: Z) : kexpr := cut 0 1 (inp c).
Definition rdb (n: nat) : kexpr := cut 0 1 (rd n).
Definition cat (a b: kexpr) : kexpr := KEbinop KConcat a b.
Definition andE (a b: kexpr) : kexpr := KEbinop KAnd a b.
Definition orE (a b: kexpr) : kexpr := KEbinop KOr a b.
Definition notE (a: kexpr) : kexpr := KEunop KNot a.
Definition isE (w: nat) (e: kexpr) (v: Z) : kexpr := KEbinop KEq e (cst w v).

(** ** Actions *)

Definition wr1 (n: nat) (e: kexpr) : kaction := KAwrite (rg n) e.
Definition acts (l: list kaction) : kaction := fold_right KAseq KAskip l.
Definition loads (f: nat -> kaction) (n: nat) : kaction := acts (map f (seq 0 n)).

(** After a reset, [KRpc] is 1 ([kinit]). *)
Notation F_IDLE := 1.  Notation F_READ := 2.  Notation F_WRITE := 3.  Notation F_NEXT := 4.  Notation F_RESUME := 5.

Section WRAP.

Variable codes: list Z.            (**r of the loads: 256 + the size *)
Variable stores: list (positive * (memory_chunk * positive * positive)).
Variable hold: Z.                  (**r the longest that a read of the status waits *)
Variable reread waits single: bool.

Definition nq : nat := length codes.

(** ** The wires, with the names of UrsaAdapterFsm *)

Definition fsmE (f: Z) : kexpr := isE 3 (KEread KRpc) f.
Definition wrE : kexpr := andE (fsmE F_IDLE) (andE (inb I_awvalid) (andE (inb I_wvalid) (notE (rdb R_bvalid)))).
Definition statE (v: Z) : kexpr := isE 2 (cut 0 2 (inp I_status)) v.
Definition postedE : kexpr := andE (rdb R_busy) (statE 0).
Definition needE (k: nat) : kexpr := andE (KEbinop KNe (inp (I_req k)) (cst 64 0)) (notE (rdb (R_done k))).
Definition someE (f: nat -> kexpr) : kexpr := fold_right (fun k e => orE (f k) e) (cst 1 0) (seq 0 nq).
Definition stoppedE : kexpr := andE (isE 2 (cut 0 2 (inp I_cmd)) 0) (andE (notE (statE 1)) (andE (notE postedE) (fsmE F_IDLE))).
Definition partialE : kexpr := someE (fun k => rdb (R_done k)).
Definition held0E : kexpr := isE 16 (cut 0 16 (rd R_held)) 0.
Definition latchE : kexpr :=
  andE (rdb R_waiting)
    (orE (notE (isE 64 (rd R_idx) 1)) (orE stoppedE
      (orE (andE (fsmE F_IDLE) (orE (rdb R_fault) (andE held0E (andE (notE postedE) (notE partialE)))))
           (if reread then fsmE F_RESUME else cst 1 0)))).
Definition runE : kexpr := if waits then andE (rdb R_waiting) (andE (isE 64 (rd R_idx) 1) (notE latchE)) else cst 1 1.
Definition ceE : kexpr := andE (fsmE F_IDLE) (andE (notE (someE needE)) (andE (notE postedE) runE)).
Definition weE : kexpr := orE wrE (orE (fsmE F_NEXT) (fsmE F_RESUME)).
Definition widxE : kexpr := KEmux (fsmE F_NEXT) (cst 31 2) (KEmux wrE (cut 0 31 (inp I_awidx)) (cst 31 0)).
(** {ridx, widx, we, ce && !we} *)
Definition ctlE : kexpr := cat (cut 0 31 (rd R_idx)) (cat widxE (cat weE (andE ceE (notE weE)))).

(** [case (pc)] *)
Fixpoint caseE (dflt: kexpr) (f: memory_chunk * positive * positive -> kexpr) (l: list (positive * (memory_chunk * positive * positive))) : kexpr :=
  match l with nil => dflt | (n, s) :: l => KEmux (isE 64 (inp I_pc) (Zpos n)) (f s) (caseE dflt f l) end.
Definition stdataE : kexpr := caseE (cst 64 0) (fun s => inp (I_x (snd (fst s)))) stores.
Definition stsizeE : kexpr := caseE (cst 4 0) (fun s => cst 4 (size_chunk (fst (fst s)))) stores.
Definition stnextE : kexpr := caseE (inp I_pc) (fun s => cst 64 (Zpos (snd s))) stores.
Definition datE : kexpr := KEmux (fsmE F_NEXT) stnextE (KEmux (fsmE F_RESUME) (cst 64 2) (inp I_wdata)).

(** The datapath (UrsaAdapterData). *)
Definition offE : kexpr := cut 0 3 (rd R_addr).
Definition sizeE : kexpr := cut 0 4 (rd R_size).
Definition shE : kexpr := cat offE (cst 3 0).                                    (* 8 * off *)
Definition twoE : kexpr := KEbinop (KGt false) (KEbinop KPlus (cat (cst 1 0) offE) sizeE) (cst 4 8).
Definition againE : kexpr := andE twoE (notE (rdb R_second)).
Definition halfE (n: nat) (e: kexpr) : kexpr := KEmux (rdb R_second) (cut n n e) (cut 0 n e).
Definition wordE : kexpr := KEbinop KPlus (cat (cut 3 61 (rd R_addr)) (cst 3 0)) (KEmux (rdb R_second) (cst 64 8) (cst 64 0)).
Definition wdataE : kexpr := halfE 64 (KEbinop KLsl (cat (cst 64 0) (rd R_wdat)) shE).
Definition wstrbE : kexpr := halfE 8 (KEbinop KLsl (KEbinop KMinus (KEbinop KLsl (cst 16 1) sizeE) (cst 16 1)) offE).
Definition shiftedE : kexpr :=
  cut 0 64 (KEbinop KLsr (KEmux (rdb R_second) (cat (inp I_rdata) (rd R_low)) (cat (cst 64 0) (inp I_rdata))) shE).
(** For 8 bytes, 1 << 64 is 0, and the mask is all ones. *)
Definition loadedE : kexpr := andE shiftedE (KEbinop KMinus (KEbinop KLsl (cst 64 1) (cat sizeE (cst 3 0))) (cst 64 1)).

(** ** The request to serve *)

(** The first that needs it; if only one can, all of them or-ed. *)
Fixpoint firstE (f: nat -> Z -> kexpr) (k: nat) (l: list Z) : kexpr :=
  match l with
  | nil => cst 64 0
  | c :: nil => f k c
  | c :: l => KEmux (needE k) (f k c) (firstE f (S k) l)
  end.
Fixpoint anyE (f: nat -> Z -> kexpr) (k: nat) (l: list Z) : kexpr :=
  match l with nil => cst 64 0 | c :: l => orE (f k c) (anyE f (S k) l) end.
Definition ifneed (f: nat -> Z -> kexpr) (k: nat) (c: Z) : kexpr := KEmux (needE k) (f k c) (cst 64 0).
Definition curF (k: nat) (_: Z) : kexpr := cst 64 (Z.of_nat k).
Definition addrF (k: nat) (_: Z) : kexpr := inp (I_req k).
Definition sizeF (_: nat) (c: Z) : kexpr := cst 64 (c - 256).
Definition pick (gate: bool) (f: nat -> Z -> kexpr) : kexpr :=
  if single then anyE (if gate then ifneed f else f) 0 codes else firstE f 0 codes.

(** ** The registers *)

Definition st_ (f: Z) : kaction := KAwrite KRpc (cst 3 f).
Definition set (n: nat) (e: kexpr) : kaction := wr1 n (zx e).
Definition on : kexpr := cst 1 1.
Definition off : kexpr := cst 1 0.
Definition clear : kaction :=
  KAseq (loads (fun k => set (R_done k) off) nq)
        (if single then wr1 R_answer (cst 64 0) else loads (fun k => wr1 (R_lat k) (cst 64 0)) nq).
(** The answer of the bus is that of the load. *)
Definition answered : kaction :=
  if single then KAseq (wr1 R_answer loadedE) (loads (fun k => set (R_done k) (orE (rdb (R_done k)) (needE k))) nq)
  else loads (fun k => let c := isE 64 (rd R_cur) (Z.of_nat k) in
    KAseq (set (R_done k) (orE c (rdb (R_done k)))) (wr1 (R_lat k) (KEmux c loadedE (rd (R_lat k))))) nq.
(** A valid signal goes down when it is taken. *)
Definition taken (n: nat) (i: Z) : kaction := set n (andE (rdb n) (notE (inb i))).

Definition idleA : kaction :=
  KAif wrE clear
    (KAif postedE
       (acts [st_ F_WRITE; wr1 R_addr (inp I_ret); wr1 R_wdat stdataE; set R_size stsizeE; set R_second off; set R_awv on; set R_wv on])
       (KAif runE
          (KAif (someE needE)
             (acts [st_ F_READ; wr1 R_cur (pick true curF); wr1 R_addr (pick false addrF); wr1 R_size (pick true sizeF); set R_second off; set R_arv on])
             (KAseq (set R_busy (statE 1)) clear))
          KAskip)).
Definition readA : kaction :=
  KAif (inb I_rvalid)
    (KAif againE
       (acts [wr1 R_low (inp I_rdata); set R_second on; set R_arv on])
       (acts [st_ F_IDLE; taken R_arv I_arready; answered]))
    (taken R_arv I_arready).
Definition writeA : kaction :=
  KAif (inb I_bvalid)
    (KAif againE
       (acts [set R_second on; set R_awv on; set R_wv on])
       (acts [st_ F_NEXT; taken R_awv I_awready; taken R_wv I_wready]))
    (acts [taken R_awv I_awready; taken R_wv I_wready]).
Definition resumeA : kaction := KAseq (st_ F_IDLE) (KAseq (set R_busy off) clear).
Definition mainA : kaction :=
  KAif (fsmE F_IDLE) idleA (KAif (fsmE F_READ) readA (KAif (fsmE F_WRITE) writeA
    (KAif (fsmE F_NEXT) (st_ F_RESUME) (KAif (fsmE F_RESUME) resumeA (st_ F_IDLE))))).

(** The side of the CPU. *)
Definition acceptE : kexpr := andE (inb I_arvalid) (andE (notE (rdb R_rvalid)) (andE (notE (rdb R_reading)) (notE (rdb R_waiting)))).
Definition held16 : kexpr := cut 0 16 (rd R_held).
Definition frontA : kaction := acts [
  set R_waiting (orE acceptE (andE (notE latchE) (rdb R_waiting)));
  set R_reading latchE;
  wr1 R_idx (KEmux acceptE (inp I_aridx) (rd R_idx));
  set R_held (KEmux acceptE (cst 16 hold) (KEmux (orE latchE held0E) held16 (KEbinop KMinus held16 (cst 16 1))));
  set R_fault (orE (rdb R_fault) (orE (andE (fsmE F_READ) (andE (inb I_rvalid) (inb I_rerr))) (andE (fsmE F_WRITE) (andE (inb I_bvalid) (inb I_berr)))));
  set R_bvalid (orE wrE (andE (rdb R_bvalid) (notE (inb I_bready))));
  set R_rvalid (orE (rdb R_reading) (andE (rdb R_rvalid) (notE (inb I_rready))));
  wr1 R_rdata (KEmux (rdb R_reading) (inp I_bus) (rd R_rdata)) ].

(** ** The outputs *)

Definition outs : list kexpr := [
  ctlE; datE;                                                            (* 0, 1: the unit's port *)
  wordE; wdataE; zx wstrbE;                                              (* 2-4: the memory's address, data and strobes *)
  zx (fsmE F_READ); zx (fsmE F_WRITE);                                   (* 5, 6: m_rready, m_bready *)
  rd R_arv; rd R_awv; rd R_wv;                                           (* 7-9: m_arvalid, m_awvalid, m_wvalid *)
  zx wrE;                                                                (* 10: s_awready, s_wready *)
  zx (andE (notE (rdb R_rvalid)) (andE (notE (rdb R_reading)) (notE (rdb R_waiting))));    (* 11: s_arready *)
  rd R_bvalid; rd R_rvalid; rd R_fault; rd R_rdata ].                    (* 12-15: s_bvalid, s_rvalid, s_rresp[1], s_rdata *)

(** The low bytes of the answer, if there is one. *)
Definition latE (k: nat) : kexpr :=
  if single then KEmux (rdb (R_done k)) (zx (cut 0 (Z.to_nat (8 * (nth k codes 0 - 256))) (rd R_answer))) (cst 64 0) else rd (R_lat k).
Definition outA (r: nat) (c: Z) (e: kexpr) : kaction := wr1 r (KEext c e (cst 64 0)).
Definition outsA : kaction :=
  KAseq (acts (map (fun j => outA (R_out j) (O_ j) (nth j outs (cst 64 0))) (seq 0 (length outs))))
        (loads (fun k => outA (R_olat k) (O_lat k) (latE k)) nq).

Definition wrap : kdesign :=
  {| kd_name := xH; kd_pc_width := 3; kd_entry := xH;
     kd_regs := map (fun n => Pos.of_succ_nat n)
       ([R_busy; R_cur; R_addr; R_wdat; R_size; R_second; R_low; R_arv; R_awv; R_wv]
        ++ (if single then [R_answer] else map R_lat (seq 0 nq))
        ++ [R_waiting; R_reading; R_idx; R_held; R_fault; R_bvalid; R_rvalid; R_rdata]
        ++ map R_out (seq 0 (length outs)) ++ map R_done (seq 0 nq) ++ map R_olat (seq 0 nq));
     kd_rule := KAseq mainA (KAseq frontA outsA);
     kd_upcalls := nil; kd_stores := nil; kd_port := nil |}.

(** ** What ursa-hwgen checks *)

(** On no path is a register written twice.  The registers that are. *)
Fixpoint once (a: kaction) : option (list kreg) :=
  match a with
  | KAskip => Some nil
  | KAwrite r _ => Some [r]
  | KAseq a b =>
      match once a, once b with
      | Some l1, Some l2 => if forallb (fun r => if in_dec kreg_eq r l2 then false else true) l1 then Some (l1 ++ l2) else None
      | _, _ => None
      end
  | KAif _ a b => match once a, once b with Some l1, Some l2 => Some (l1 ++ l2) | _, _ => None end
  end.

(** The numbers fit their wires. *)
Definition fits : bool :=
  Z.ltb (Z.of_nat nq) (2 ^ 16) && Z.leb 0 hold && Z.ltb hold (2 ^ 16)
  && forallb (fun c => existsb (Z.eqb c) [257; 258; 260; 264]) codes
  && forallb (fun s => Z.ltb (Zpos (fst s)) (2 ^ 64) && Z.ltb (Zpos (snd (snd s))) (2 ^ 64)
                         && Z.ltb (Zpos (snd (fst (snd s)))) (2 ^ 16)) stores.

Definition wrap_ok : bool :=
  kd_wf wrap && match once (kd_rule wrap) with Some _ => true | None => false end && fits.

End WRAP.
