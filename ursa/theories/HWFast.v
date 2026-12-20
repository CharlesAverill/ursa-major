(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Fast hardware units (prototype, not yet proved; ccomp -fhw-fast).  *)
(*                                                                     *)
(*  RTLtoKIR executes one RTL instruction per cycle and hands every    *)
(*  memory access to the CPU (an upcall).  This translation differs    *)
(*  in two ways:                                                       *)
(*                                                                     *)
(*  - Chaining.  A cycle executes a whole chain of operations: the     *)
(*    unit's state is the *head* of a block, and the block's           *)
(*    operations are composed symbolically (register reads are         *)
(*    replaced by the expressions that computed them) into one         *)
(*    combinational circuit per register written, bounded by a depth   *)
(*    budget.  A block ends at a branch (whose condition is computed   *)
(*    in the same cycle), a memory access or an upcall, and goes on    *)
(*    through merge points.  The pc register only holds block heads.   *)
(*                                                                     *)
(*  - Memory ports.  The unit performs its loads and stores itself,    *)
(*    through request registers serviced by a memory adapter (the      *)
(*    simulator's bus, or an AXI master on a board):                   *)
(*      lreq laddr lsize   a load of 1, 2, 4 or 8 bytes (lreq = 1)     *)
(*      rdata resp         the loaded bytes, zero-extended; resp = 1   *)
(*      sreq saddr sdata ssize   a store (sreq = 1)                    *)
(*    The adapter resets [lreq]/[sreq] when it takes a request.  A     *)
(*    store is posted (the block goes on); a load is issued at the     *)
(*    end of a block, whose successor -- the load's own state -- waits *)
(*    for [resp], then chains on from the loaded value.  These are     *)
(*    pseudo-registers above the function's own, so KIR and its        *)
(*    proved translation to Koika are unchanged.                       *)
(*                                                                     *)
(*  The CPU side is the stub of HWStub, built for the upcalls of this  *)
(*  translation (calls, builtins, and the operations without a         *)
(*  hardware implementation).                                          *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib Maps AST Integers Op Registers RTL Memdata.
Require Import KIR KIRwf RTLtoKIR.

Local Open Scope Z_scope.

(** * Options *)

Record options : Type := mkoptions {
  o_depth: nat;      (**r combinational depth budget of a cycle; 0: no chaining *)
  o_branches: nat;   (**r branches a cycle can go through (if-conversion) *)
  o_memport: bool    (**r the unit has memory ports *)
}.

(** * Memory port registers *)

(** A load port and a store port: a cycle can post a store and issue a
    load (the adapter performs the store first: in a block, a load
    issue comes last). *)
Record mport : Type := mkmport {
  mp_lreq: reg; mp_laddr: reg; mp_lsize: reg; mp_rdata: reg; mp_resp: reg;
  mp_sreq: reg; mp_saddr: reg; mp_sdata: reg; mp_ssize: reg
}.

Definition mport_of (f: function) : mport :=
  let b := Pos.succ (max_reg_function f) in
  mkmport b (Pos.add b 1) (Pos.add b 2) (Pos.add b 3) (Pos.add b 4)
          (Pos.add b 5) (Pos.add b 6) (Pos.add b 7) (Pos.add b 8).

Definition mport_regs (mp: mport) : list reg :=
  mp_lreq mp :: mp_laddr mp :: mp_lsize mp :: mp_rdata mp :: mp_resp mp ::
  mp_sreq mp :: mp_saddr mp :: mp_sdata mp :: mp_ssize mp :: nil.

Definition chunk_size (c: memory_chunk) : Z := size_chunk c.

(** The register representation of a loaded value, from its bytes
    (zero-extended to 64 bits). *)
Definition load_ext (c: memory_chunk) (e: kexpr) : kexpr :=
  match c with
  | Mint8signed => z64 (KEunop (KSExt 32) (KEunop (KSlice 0 8) e))
  | Mint16signed => z64 (KEunop (KSExt 32) (KEunop (KSlice 0 16) e))
  | _ => e
  end.

(** * Symbolic composition *)

Definition W (pcw: nat) (r: kreg) : nat :=
  match r with
  | KRcmd | KRstatus => ctl_width
  | KRpc => pcw
  | KRret | KRpseudo _ => data_width
  end.

Fixpoint subst (env: PTree.t kexpr) (e: kexpr) : kexpr :=
  match e with
  | KEread (KRpseudo r) => match env!r with Some e' => e' | None => e end
  | KEread _ | KEconst _ _ => e
  | KEunop op e1 => KEunop op (subst env e1)
  | KEbinop op e1 e2 => KEbinop op (subst env e1) (subst env e2)
  | KEmux c e1 e2 => KEmux (subst env c) (subst env e1) (subst env e2)
  end.

(** Combinational depth: operators and multiplexers count, slices and
    extensions (wires) do not; a multiplication counts as 4. *)
Fixpoint edepth (e: kexpr) : nat :=
  match e with
  | KEread _ | KEconst _ _ => 0
  | KEunop KNot e1 => S (edepth e1)
  | KEunop _ e1 => edepth e1
  | KEbinop (KMul | KMulFull) e1 e2 => 4 + Nat.max (edepth e1) (edepth e2)
  | KEbinop (KConcat) e1 e2 => Nat.max (edepth e1) (edepth e2)
  | KEbinop _ e1 e2 => S (Nat.max (edepth e1) (edepth e2))
  | KEmux c e1 e2 => S (Nat.max (edepth c) (Nat.max (edepth e1) (edepth e2)))
  end.

Fixpoint esize (e: kexpr) : nat :=
  match e with
  | KEread _ | KEconst _ _ => 1
  | KEunop _ e1 => S (esize e1)
  | KEbinop _ e1 e2 => S (esize e1 + esize e2)
  | KEmux c e1 e2 => S (esize c + esize e1 + esize e2)
  end.

(** No expression grows past this size (duplication by substitution). *)
Definition size_max : nat := 400.

Section TRANSL.

Variable opts: options.
Variable f: function.
Variable pcw: nat.
Let mp := mport_of f.

(** [cd] is the depth of the branch conditions that guard the current
    point of the block: a register written there goes through their
    multiplexer. *)
Definition fits (first: bool) (cd: nat) (e: kexpr) : bool :=
  first || (Nat.leb (Nat.max cd (edepth e)) (o_depth opts) && Nat.leb (esize e) size_max).

(** A value stored in a 64-bit register, zero-extended to 64 bits (a
    wire: free in hardware, and every pending value then reads as a
    register would). *)
Definition w64 (e: kexpr) : kexpr := KEunop (KZExt data_width) e.

Definition mem_addr (a: addressing) (args: list reg) : option kexpr :=
  if o_memport opts then tr_addressing64 a args else None.

(** The instructions that the unit hands to the CPU. *)
Definition fast_upcall (i: instruction) : bool :=
  match i with
  | Iload _ a args _ _ | Istore _ a args _ _ =>
      match mem_addr a args with Some _ => false | None => true end
  | _ => needs_upcall i
  end.

Definition wr (r: reg) (e: kexpr) : kaction := KAwrite (KRpseudo r) e.

Definition flush (env: PTree.t kexpr) (a: kaction) : kaction :=
  PTree.fold (fun acc r e => KAseq (wr r e) acc) env a.

Definition goto (n: node) : kaction := set_pc pcw n.

(** [chain fuel first env cd nb smem n]: the rest of a block, from [n].
    [env] maps the registers written so far in this cycle to their new
    value (expressions over the registers at the beginning of the
    cycle); [cd] is the depth of the guarding branch conditions, [nb]
    the number of branches the cycle can still go through; [smem]
    records that the cycle has posted its store.  Returns the action
    and the heads it can jump to. *)
Fixpoint chain (fuel: nat) (first: bool) (env: PTree.t kexpr) (cd nb: nat) (smem: bool) (n: node)
  : kaction * list node :=
  let stop := (flush env (goto n), n :: nil) in
  match fuel with
  | O => stop
  | S fuel' =>
  (* a block goes on through merge points (their logic is duplicated
     into the predecessors) and, [nb] times, through branches (both
     sides, in an [if]); it ends at a memory load, an upcall, a
     jump table, or when the depth budget is spent *)
  match f.(fn_code)!n with
  | None => stop
  | Some i =>
  if fast_upcall i then
    (* hand [n] to the CPU, in this very cycle *)
    (flush env (KAseq (goto n) (set_status st_upcall)), nil)
  else
  match i with
  | Inop s => chain fuel' false env cd nb smem s
  | Iop op args res s =>
      match tr_operation op args with
      | Some e =>
          let e' := w64 (subst env e) in
          if fits first cd e' then chain fuel' false (PTree.set res e' env) cd nb smem s else stop
      | None => stop
      end
  | Icond c args s1 s2 =>
      match tr_condition c args with
      | Some e =>
          let e' := subst env e in
          if negb (fits first cd e') then stop else
          match nb with
          | S nb' =>
              let cd' := S (Nat.max cd (edepth e')) in
              let (a1, x1) := chain fuel' false env cd' nb' smem s1 in
              let (a2, x2) := chain fuel' false env cd' nb' smem s2 in
              (KAif e' a1 a2, x1 ++ x2)
          | O =>
              (flush env (KAwrite KRpc (KEmux e' (pc_const pcw s1) (pc_const pcw s2))), s1 :: s2 :: nil)
          end
      | None => stop
      end
  | Ijumptable r tbl =>
      (flush env (KAwrite KRpc (jumptable pcw (lo32 (subst env (rd r))) tbl 0)), tbl)
  | Ireturn o =>
      let e := match o with Some r => subst env (rd r) | None => KEconst 64 0 end in
      (* [pc] names the return, as in the one-step unit *)
      (flush env (KAseq (goto n) (KAseq (KAwrite KRret e) (set_status st_done))), nil)
  | Istore ch a args src s =>
      match mem_addr a args with
      | Some ea =>
          let ea' := subst env ea in
          let d := subst env (rd src) in
          if smem || negb (fits first cd ea') || negb (fits first cd d) then stop else
          let req := KAseq (wr (mp_sreq mp) (KEconst 64 1))
                     (KAseq (wr (mp_saddr mp) ea')
                     (KAseq (wr (mp_sdata mp) d)
                            (wr (mp_ssize mp) (KEconst 64 (chunk_size ch))))) in
          let (a', exits) := chain fuel' false env cd nb true s in
          (KAseq req a', exits)
      | None => stop
      end
  | Iload ch a args dst s =>
      (* only reached when not first: issue the load, wait in its state *)
      match mem_addr a args with
      | Some ea =>
          let ea' := subst env ea in
          if negb (fits first cd ea') then stop else
          (flush env (KAseq (wr (mp_lreq mp) (KEconst 64 1))
                     (KAseq (wr (mp_laddr mp) ea')
                     (KAseq (wr (mp_lsize mp) (KEconst 64 (chunk_size ch))) (goto n)))),
           n :: nil)
      | None => stop
      end
  | _ => stop
  end
  end
  end.

Definition cmp_reg (r: reg) (op: kbinop) (k: Z) : kexpr := bin op (rd r) (KEconst 64 k).

(** The state of head [n]. *)
Definition block (fuel: nat) (n: node) : kaction * list node :=
  let nb := o_branches opts in
  match f.(fn_code)!n with
  | Some (Iload ch a args dst s) =>
      match mem_addr a args with
      | Some ea =>
          (* the load's state: complete it and chain on, or issue it, or wait *)
          let (a', exits) :=
            chain fuel false (PTree.set dst (load_ext ch (rd (mp_rdata mp))) (PTree.empty _)) O nb false s in
          (KAif (cmp_reg (mp_resp mp) KNe 0)
                (KAseq (wr (mp_resp mp) (KEconst 64 0)) a')
                (KAif (cmp_reg (mp_lreq mp) KEq 0)
                      (KAseq (wr (mp_lreq mp) (KEconst 64 1))
                      (KAseq (wr (mp_laddr mp) ea)
                             (wr (mp_lsize mp) (KEconst 64 (chunk_size ch)))))
                      KAskip),
           exits)
      | None => chain fuel true (PTree.empty _) O nb false n
      end
  | _ => chain fuel true (PTree.empty _) O nb false n
  end.

(** Worklist: the states (block heads) reachable from the start. *)
Fixpoint states (fuel blockfuel: nat) (todo: list node) (acc: PTree.t kaction) : PTree.t kaction :=
  match fuel with
  | O => acc
  | S fuel' =>
      match todo with
      | nil => acc
      | n :: todo' =>
          match acc!n with
          | Some _ => states fuel' blockfuel todo' acc
          | None =>
              let (a, exits) := block blockfuel n in
              states fuel' blockfuel (exits ++ todo') (PTree.set n a acc)
          end
      end
  end.

End TRANSL.

(** Where the stub resumes the unit: the successors of the upcalls. *)
Definition upcall_succs (opts: options) (f: function) (pcw: nat) : list node :=
  PTree.fold (fun l n i => if fast_upcall opts i then successors_instr i ++ l else l)
             f.(fn_code) nil.

Definition fast_upcall_nodes (opts: options) (f: function) (pcw: nat) : list node :=
  PTree.fold (fun l n i => if fast_upcall opts i then n :: l else l) f.(fn_code) nil.

(** * Dispatch on the state *)

Definition leaf (pcw: nat) (n: node) (a rest: kaction) : kaction :=
  KAif (bin KEq (KEread KRpc) (pc_const pcw n)) a rest.

Fixpoint dispatch (pcw: nat) (fuel: nat) (lo hi: Z) (l: list (node * kaction)) : kaction :=
  match l with
  | nil => KAskip
  | (n, a) :: nil => leaf pcw n a KAskip
  | _ =>
      match fuel with
      | O => List.fold_right (fun na acc => leaf pcw (fst na) (snd na) acc) KAskip l
      | S fuel' =>
          let mid := (lo + hi) / 2 in
          KAif (bin (KLt false) (KEread KRpc) (KEconst pcw mid))
               (dispatch pcw fuel' lo mid (List.filter (fun na => Z.ltb (Zpos (fst na)) mid) l))
               (dispatch pcw fuel' mid hi (List.filter (fun na => negb (Z.ltb (Zpos (fst na)) mid)) l))
      end
  end.

Definition fast_rule (pcw: nat) (entry: node) (sts: PTree.t kaction) : kaction :=
  KAif (bin KEq (KEread KRstatus) (KEconst ctl_width st_busy))
       (dispatch pcw (S pcw) 0 (two_power_nat pcw) (PTree.elements sts))
       (KAif (cmd_is cmd_start)
             (KAseq (set_pc pcw entry) (KAseq (set_status st_busy) clear_cmd))
             (KAif (cmd_is cmd_resume)
                   (KAseq (set_status st_busy) clear_cmd)
                   KAskip)).

(** * Whole function *)

(** The prologue placed by HWAddr: the base addresses (stack frame,
    globals), which the unit cannot compute.  The stub computes them
    before START (HWStub.transl_stub_pro), and the unit starts after
    them. *)
Fixpoint prologue (c: code) (fuel: nat) (n: node) : list (reg * operation) * node :=
  match fuel with
  | O => (nil, n)
  | S fuel' =>
      match c!n with
      | Some (Iop (Oleal (Ainstack ofs)) nil r s) =>
          let (l, e) := prologue c fuel' s in ((r, Oleal (Ainstack ofs)) :: l, e)
      | Some (Iop (Oleal (Aglobal id ofs)) nil r s) =>
          let (l, e) := prologue c fuel' s in ((r, Oleal (Aglobal id ofs)) :: l, e)
      | _ => (nil, n)
      end
  end.

Definition prologue_of (f: function) : list (reg * operation) * node :=
  prologue f.(fn_code) (List.length (PTree.elements f.(fn_code))) f.(fn_entrypoint).

(** The unit starts after the prologue. *)
Definition fast_entry (f0: function) : node := snd (prologue_of f0).

(** The function without its prologue (the stub executes it). *)
Definition fast_fn (f0: function) : function :=
  mkfunction f0.(fn_sig) f0.(fn_params) f0.(fn_stacksize) f0.(fn_code) (fast_entry f0).

(** The fuel of a block: the number of instructions, plus one. *)
Definition block_fuel (f0: function) : nat := S (List.length (PTree.elements f0.(fn_code))).

(** The heads the unit must have: the entry, and where the stub resumes
    the unit after an upcall. *)
Definition fast_todo (opts: options) (f0: function) : list node :=
  fast_entry f0 :: upcall_succs opts (fast_fn f0) (pc_width f0).

Definition fast_states (opts: options) (f0: function) : PTree.t kaction :=
  let nsucc := PTree.fold (fun k _ i => k + S (List.length (successors_instr i)))%nat f0.(fn_code) O in
  let todo := fast_todo opts f0 in
  states opts (fast_fn f0) (pc_width f0) (nsucc + List.length todo + 1) (block_fuel f0) todo (PTree.empty _).

Definition transl_function (opts: options) (id: ident) (f0: function) : kdesign :=
  let pcw := pc_width f0 in
  {| kd_name := id;
     kd_pc_width := pcw;
     kd_regs := used_regs f0 ++ (if o_memport opts then mport_regs (mport_of f0) else nil);
     kd_entry := fast_entry f0;
     kd_rule := fast_rule pcw (fast_entry f0) (fast_states opts f0);
     kd_upcalls := fast_upcall_nodes opts (fast_fn f0) pcw |}.

(** * Validation

    The worklist of [states] is bounded by fuel.  The compiler checks
    that the states are closed: the heads [fast_todo] are states, and so
    is every exit of every state's block (and states are nodes of the
    function, so that they fit the [pc] register).  A unit whose state
    set were not closed would be refused; this never happens. *)
Definition fast_check (opts: options) (f0: function) : bool :=
  let sts := fast_states opts f0 in
  let has (n: node) := match sts!n with Some _ => true | None => false end in
  List.forallb has (fast_todo opts f0) &&
  PTree_Properties.for_all sts
    (fun n _ => Pos.leb n (max_pc_function f0) &&
                List.forallb has (snd (block opts (fast_fn f0) (pc_width f0) (block_fuel f0) n))).
