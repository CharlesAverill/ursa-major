(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  CPU-side driver stubs for hardware functions, generated in RTL.    *)
(*                                                                     *)
(*  The stub of a hardware function [f] has the same signature,        *)
(*  parameters, and stack-frame size as [f], and *the same register    *)
(*  numbering*.  It:                                                   *)
(*   1. writes the parameters into the unit's register file (MMIO),    *)
(*   2. issues START,                                                  *)
(*   3. polls [status]:                                                *)
(*      - DONE   : reads [ret] and returns it;                         *)
(*      - UPCALL : reads [pc], and for the instruction [i] at [pc]:     *)
(*                 reads the registers used by [i] from the unit,      *)
(*                 executes [i] itself (same op / chunk / callee /     *)
(*                 builtin, same addressing mode, in its own stack     *)
(*                 frame, which plays the role of [f]'s frame),        *)
(*                 writes the registers defined by [i] and the next    *)
(*                 [pc] back to the unit, and issues RESUME.           *)
(*                 A tail call is executed as a call followed by a     *)
(*                 return of its result (the unit is abandoned).       *)
(*                                                                     *)
(*  So every event of the original function (external calls, volatile *)
(*  accesses, ...) is produced by the very same RTL instruction, run   *)
(*  on the CPU, at the moment the hardware reaches it ("greedy"        *)
(*  event forwarding, see docs/design.md section 4).                   *)
(*                                                                     *)
(*  MMIO accesses are calls to the external functions                  *)
(*      __ursa_mmio_read_<t>(int unit, int index) : t                   *)
(*      __ursa_mmio_write_<t>(int unit, int index, t value) : void      *)
(*  for t in {i32, i64, f32, f64}.  On real hardware these are inlined *)
(*  volatile accesses; in simulation they are served by the bus shim.  *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import RTLtyping.
Require Import KIR.
Require Import RTLtoKIR.
Require Import KIRwf.
Require Import Liveness.

Local Open Scope Z_scope.
Local Open Scope error_monad_scope.

(** * MMIO access functions *)

(** Kinds of MMIO transfers. *)
Inductive mmio_kind : Type := MK_i32 | MK_i64 | MK_f32 | MK_f64.

Definition mmio_kind_of_typ (t: typ) : mmio_kind :=
  match t with
  | Tint | Tany32 => MK_i32
  | Tlong | Tany64 => MK_i64
  | Tsingle => MK_f32
  | Tfloat => MK_f64
  end.

Definition xtype_of_kind (k: mmio_kind) : xtype :=
  match k with
  | MK_i32 => Xint
  | MK_i64 => Xlong
  | MK_f32 => Xsingle
  | MK_f64 => Xfloat
  end.

Definition mmio_read_sig (k: mmio_kind) : signature :=
  mksignature (Xint :: Xint :: nil) (xtype_of_kind k) cc_default.
Definition mmio_write_sig (k: mmio_kind) : signature :=
  mksignature (Xint :: Xint :: xtype_of_kind k :: nil) Xvoid cc_default.

Definition mmio_kind_suffix (k: mmio_kind) : String.string :=
  match k with
  | MK_i32 => "i32" | MK_i64 => "i64" | MK_f32 => "f32" | MK_f64 => "f64"
  end.

Definition mmio_read_name (k: mmio_kind) : String.string :=
  String.append "__ursa_mmio_read_" (mmio_kind_suffix k).
Definition mmio_write_name (k: mmio_kind) : String.string :=
  String.append "__ursa_mmio_write_" (mmio_kind_suffix k).

(** Identifiers of the MMIO functions; realized at extraction by interning
    the names above. *)
Parameter mmio_read_ident : mmio_kind -> ident.
Parameter mmio_write_ident : mmio_kind -> ident.

(** The MMIO unit number of the hardware function [id].  Implemented
    outside Rocq as a hash of the source file and function name, so that
    units compiled separately do not collide (the simulated bus also
    checks this at start-up). *)
Parameter unit_id_of : ident -> Z.

Definition all_mmio_kinds := MK_i32 :: MK_i64 :: MK_f32 :: MK_f64 :: nil.

Definition mmio_decls : list (ident * globdef fundef unit) :=
  List.flat_map
    (fun k =>
       (mmio_read_ident k, Gfun (External (EF_external (mmio_read_name k) (mmio_read_sig k))))
       :: (mmio_write_ident k, Gfun (External (EF_external (mmio_write_name k) (mmio_write_sig k))))
       :: nil)
    all_mmio_kinds.

(** * A small state monad for building RTL code backwards *)

Record bstate : Type := mkbstate {
  b_nextnode: positive;
  b_code: code
}.

Definition bm (A: Type) := bstate -> A * bstate.

Definition bret {A: Type} (x: A) : bm A := fun s => (x, s).
Definition bbind {A B: Type} (m: bm A) (k: A -> bm B) : bm B :=
  fun s => let (x, s') := m s in k x s'.

Declare Scope bm_scope.
Notation "'bdo' X <- A ; B" := (bbind A (fun X => B))
   (at level 10, X name, A at level 100, B at level 200) : bm_scope.


Definition emit (i: instruction) : bm node :=
  fun s => (s.(b_nextnode),
            mkbstate (Pos.succ s.(b_nextnode)) (PTree.set s.(b_nextnode) i s.(b_code))).

Definition reserve : bm node :=
  fun s => (s.(b_nextnode), mkbstate (Pos.succ s.(b_nextnode)) s.(b_code)).

Definition fill (n: node) (i: instruction) : bm unit :=
  fun s => (tt, mkbstate s.(b_nextnode) (PTree.set n i s.(b_code))).

Local Open Scope bm_scope.

Fixpoint bfold_right {A: Type} (f: A -> node -> bm node) (l: list A) (k: node) : bm node :=
  match l with
  | nil => bret k
  | x :: l' => bdo k' <- bfold_right f l' k; f x k'
  end.

(** * Stub generation *)

(** * Registers to preserve around a call upcall

    A call may re-enter the unit; the stub then keeps the unit's live
    registers on the CPU (see [service]).  We use CompCert's backward
    dataflow solver with a *strict* liveness: unlike [Liveness.transfer],
    an operation or load whose result is dead still reads its arguments
    (the hardware executes it; a dead load is even an upcall that
    dereferences its address). *)

(** Strict liveness = [Liveness.analyze] on a copy of [f] where every
    operation and load is replaced by a builtin with the same arguments
    and result ([Liveness.transfer] treats builtins as always reading
    their arguments and killing their results). *)
Definition strictify (i: instruction) : instruction :=
  match i with
  | Iop _ args res s | Iload _ _ args res s =>
      Ibuiltin (EF_debug 1%positive 1%positive nil) (List.map (@BA reg) args) (BR res) s
  | _ => i
  end.

Definition strict_function (f: function) : function :=
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
             (PTree.map1 strictify f.(fn_code)) f.(fn_entrypoint).

(** Registers live after node [n] (saved around a call at [n]). *)
Definition live_after (live: PMap.t Regset.t) (n: node) : list reg :=
  Regset.elements live!!n.

(** Registers live at the entry of the function: the stub sends them all
    (not only the parameters) before START, so that the unit's registers
    agree with the function's initial registers -- including registers
    that are read before being written, which hold [Vundef]. *)
Definition live_at_entry (f: function) (live: PMap.t Regset.t) : list reg :=
  Regset.elements (Liveness.transfer (strict_function f) f.(fn_entrypoint)
                     live!!(f.(fn_entrypoint))).

Section STUB.

Variable unit_id: Z.          (**r the hardware unit (we use the ident of [f]) *)
Variable env: regenv.         (**r register types of [f] *)
(** Scratch registers, all above [max_reg_function f]. *)
Variables r_unit r_idx r_tmp r_status r_pc r_ret r_void: reg.

Definition mmio_read (k: mmio_kind) (idx: Z) (dst: reg) (succ: node) : bm node :=
  bdo n2 <- emit (Icall (mmio_read_sig k) (inr (mmio_read_ident k)) (r_unit :: r_idx :: nil) dst succ);
  bdo n1 <- emit (Iop (Ointconst (Int.repr idx)) nil r_idx n2);
  emit (Iop (Ointconst (Int.repr unit_id)) nil r_unit n1).

Definition mmio_write (k: mmio_kind) (idx: Z) (src: reg) (succ: node) : bm node :=
  bdo n2 <- emit (Icall (mmio_write_sig k) (inr (mmio_write_ident k)) (r_unit :: r_idx :: src :: nil) r_void succ);
  bdo n1 <- emit (Iop (Ointconst (Int.repr idx)) nil r_idx n2);
  emit (Iop (Ointconst (Int.repr unit_id)) nil r_unit n1).

Definition mmio_write_const (idx: Z) (v: Z) (succ: node) : bm node :=
  bdo n1 <- mmio_write MK_i64 idx r_tmp succ;
  emit (Iop (Olongconst (Int64.repr v)) nil r_tmp n1).

Definition read_reg (r: reg) (succ: node) : bm node :=
  mmio_read (mmio_kind_of_typ (env r)) (kreg_index (KRpseudo r)) r succ.

Definition write_reg (r: reg) (succ: node) : bm node :=
  mmio_write (mmio_kind_of_typ (env r)) (kreg_index (KRpseudo r)) r succ.

Definition resume_at (pc: node) (loop: node) : bm node :=
  bdo n1 <- mmio_write_const (kreg_index KRcmd) cmd_resume loop;
  mmio_write_const (kreg_index KRpc) (Zpos pc) n1.

Definition nodup_regs (l: list reg) : list reg := nodup peq l.

(** After executing instruction [i] on the CPU: write back its results,
    set the unit's [pc] to [succ], resume. *)
Definition writeback (defs: list reg) (succ: node) (loop: node) : bm node :=
  bdo k <- resume_at succ loop;
  bfold_right write_reg defs k.

Definition ret_kind (sg: signature) : option mmio_kind :=
  match sg.(sig_res) with
  | Xvoid => None
  | x => Some (mmio_kind_of_typ (proj_xtype x))
  end.

(** Service the upcall for instruction [i] at node [n]. Returns the entry
    node of the service code.

    Calls may re-enter the unit: directly (recursion), or indirectly
    (through other functions, callbacks, ...).  The unit has a single
    register file, so around a call the stub keeps the unit's context
    [saved] (its registers live after the call) in its own pseudo-registers -- which
    have the same numbers -- i.e. on the CPU stack, and writes it back
    afterwards. *)
(** Execute [i] on the CPU, whose operands the stub's registers hold,
    write back its results and resume the unit. *)
Definition service_exec (sg: signature) (saved: list reg) (i: instruction) (loop: node) : bm node :=
    match i with
    | Iop op args res s =>
        bdo k <- writeback (res :: nil) s loop; emit (Iop op args res k)
    | Iload chunk addr args dst s =>
        bdo k <- writeback (dst :: nil) s loop; emit (Iload chunk addr args dst k)
    | Istore chunk addr args src s =>
        bdo k <- writeback nil s loop; emit (Istore chunk addr args src k)
    | Icall sig ros args res s =>
        bdo k <- writeback (res :: List.filter (fun r => negb (Pos.eqb r res)) saved) s loop;
        emit (Icall sig ros args res k)
    | Ibuiltin ef args res s =>
        bdo k <- writeback (params_of_builtin_res res) s loop; emit (Ibuiltin ef args res k)
    | Icond c args s1 s2 =>
        bdo k1 <- writeback nil s1 loop;
        bdo k2 <- writeback nil s2 loop;
        emit (Icond c args k1 k2)
    | Itailcall sig ros args =>
        (* the stub makes the tail call itself: its frame is released and
           the callee returns directly to the stub's caller, exactly as in
           the original function (the unit is left in state UPCALL) *)
        emit (Itailcall sig ros args)
    | Inop s => resume_at s loop
    | Ijumptable r tbl => emit (Ijumptable r tbl)  (* not reached: native *)
    | Ireturn o => emit (Ireturn o)                (* not reached: native *)
    end.

(** The registers that the service of [i] reads from the unit. *)
Definition service_reads (saved: list reg) (i: instruction) : list reg :=
  (* the call's result register is not read: it is written back from the
     result of the call *)
  nodup_regs (instr_uses i ++
              match i with
              | Icall _ _ _ res _ => List.filter (fun r => negb (Pos.eqb r res)) saved
              | _ => nil
              end).

(** The registers that the service of [i] writes back. *)
Definition service_defs (saved: list reg) (i: instruction) : list reg :=
  match i with
  | Iop _ _ res _ => res :: nil
  | Iload _ _ _ dst _ => dst :: nil
  | Icall _ _ _ res _ => res :: List.filter (fun r => negb (Pos.eqb r res)) saved
  | Ibuiltin _ _ res _ => params_of_builtin_res res
  | _ => nil
  end.

Definition service (sg: signature) (saved: list reg) (i: instruction) (loop: node) : bm node :=
  bdo exec <- service_exec sg saved i loop;
  bfold_right read_reg (service_reads saved i) exec.

Definition dispatch (sg: signature) (saved: node -> list reg) (c: code) (upcalls: list node) (loop: node) : bm node :=
  bfold_right
    (fun n next =>
       match c!n with
       | Some i =>
           bdo site <- service sg (saved n) i loop;
           emit (Icond (Ccompluimm Ceq (Int64.repr (Zpos n))) (r_pc :: nil) site next)
       | None => bret next
       end)
    upcalls loop.

(** The registers whose values the stub keeps itself, among [cand]: those
    that no instruction of the unit (at a node not in [upcalls]) defines.
    The stub starts with the function's registers and executes every
    instruction that defines them, so its copies are current: it writes
    them back to the unit after a call, but never reads them. *)
Definition ndefs (i: instruction) : list reg :=
  match i with
  | Iop _ _ r _ | Iload _ _ _ r _ | Icall _ _ _ r _ | Ibuiltin _ _ (BR r) _ => r :: nil
  | _ => nil
  end.

Definition stub_keep (f: function) (upcalls: list node) (cand: list reg) : PTree.t unit :=
  let m := max_reg_function f in
  let ups := List.fold_left (fun t n => PTree.set n tt t) upcalls (PTree.empty unit) in
  PTree.fold (fun k n i =>
                match ups!n with
                | Some _ => k
                | None => List.fold_left (fun k r => PTree.remove r k) (ndefs i) k
                end) f.(fn_code)
    (List.fold_left (fun k r => if Pos.leb r m then PTree.set r tt k else k) cand (PTree.empty unit)).

Definition kept (keep: PTree.t unit) (r: reg) : bool :=
  match keep!r with Some _ => true | None => false end.

Definition service_keep (keep: PTree.t unit) (sg: signature) (saved: list reg) (i: instruction) (loop: node) : bm node :=
  bdo exec <- service_exec sg saved i loop;
  bfold_right read_reg (List.filter (fun r => negb (kept keep r)) (service_reads saved i)) exec.

Definition dispatch_keep (keep: PTree.t unit) (sg: signature) (saved: node -> list reg) (c: code)
                         (upcalls: list node) (loop: node) : bm node :=
  bfold_right
    (fun n next =>
       match c!n with
       | Some i =>
           bdo site <- service_keep keep sg (saved n) i loop;
           emit (Icond (Ccompluimm Ceq (Int64.repr (Zpos n))) (r_pc :: nil) site next)
       | None => bret next
       end)
    upcalls loop.

Definition stub_code (f: function) (live: PMap.t Regset.t) (upcalls: list node) : bm node :=
  bdo loop <- reserve;
  (* DONE: read [ret] and return *)
  bdo n_done <-
    match ret_kind f.(fn_sig) with
    | None => emit (Ireturn None)
    | Some k => bdo n <- emit (Ireturn (Some r_ret)); mmio_read k (kreg_index KRret) r_ret n
    end;
  (* UPCALL: read [pc] and dispatch *)
  bdo n_disp <- dispatch f.(fn_sig) (live_after live) f.(fn_code) upcalls loop;
  bdo n_upcall <- mmio_read MK_i64 (kreg_index KRpc) r_pc n_disp;
  bdo n_isup <- emit (Icond (Ccompluimm Ceq (Int64.repr st_upcall)) (r_status :: nil) n_upcall loop);
  bdo n_isdone <- emit (Icond (Ccompluimm Ceq (Int64.repr st_done)) (r_status :: nil) n_done n_isup);
  bdo n_poll <- mmio_read MK_i64 (kreg_index KRstatus) r_status n_isdone;
  bdo _ <- fill loop (Inop n_poll);
  (* entry: send the parameters and every register live at entry, START *)
  bdo n_start <- mmio_write_const (kreg_index KRcmd) cmd_start loop;
  bfold_right write_reg (nodup_regs (f.(fn_params) ++ live_at_entry f live)) n_start.

(** The stub of a fast unit (HWFast.v, not yet proved): the unit starts
    after the function's prologue [pro] (base addresses, which only the
    CPU knows): the stub computes them itself before START and sends
    them with the registers live at entry. *)
Definition stub_code_pro (f: function) (live: PMap.t Regset.t) (upcalls: list node)
                         (pro: list (reg * operation)) (keep: PTree.t unit) : bm node :=
  bdo loop <- reserve;
  (* DONE: read [ret] and return *)
  bdo n_done <-
    match ret_kind f.(fn_sig) with
    | None => emit (Ireturn None)
    | Some k => bdo n <- emit (Ireturn (Some r_ret)); mmio_read k (kreg_index KRret) r_ret n
    end;
  (* UPCALL: read [pc] and dispatch *)
  (* every register live across a call is written back after it: the
     environment may change the unit's registers while the call runs *)
  bdo n_disp <- dispatch_keep keep f.(fn_sig) (live_after live) f.(fn_code) upcalls loop;
  bdo n_upcall <- mmio_read MK_i64 (kreg_index KRpc) r_pc n_disp;
  bdo n_isup <- emit (Icond (Ccompluimm Ceq (Int64.repr st_upcall)) (r_status :: nil) n_upcall loop);
  bdo n_isdone <- emit (Icond (Ccompluimm Ceq (Int64.repr st_done)) (r_status :: nil) n_done n_isup);
  bdo n_poll <- mmio_read MK_i64 (kreg_index KRstatus) r_status n_isdone;
  bdo _ <- fill loop (Inop n_poll);
  (* entry: send the parameters and every register live at entry, START *)
  bdo n_start <- mmio_write_const (kreg_index KRcmd) cmd_start loop;
  bdo n_send <- bfold_right write_reg (nodup_regs (f.(fn_params) ++ live_at_entry f live ++ map fst pro)) n_start;
  bfold_right (fun ro k => emit (Iop (snd ro) nil (fst ro) k)) pro n_send.

End STUB.

Local Close Scope bm_scope.

(** Encodings used by the stub must be exact: program points travel as
    64-bit integers ([pc]) and register indices [16 + r] as 32-bit
    integers. *)
Definition stub_bounds_ok_with (mpc: positive) (f: function) : bool :=
  Z.ltb (Zpos mpc) (two_p 62) &&
  Z.ltb (Zpos (max_reg_function f)) (two_p 30) &&
  (* builtins whose result is split in two registers do not occur in RTL
     (they appear in later languages); RTL's semantics leaves those
     registers unchanged while liveness treats them as written *)
  (* every successor is a node number of the function, so that it fits
     the hardware program counter *)
  PTree_Properties.for_all f.(fn_code)
    (fun _ i => match i with
                | Ibuiltin _ _ (BR_splitlong _ _) _ => false
                | _ => forallb (fun s => Pos.leb s mpc) (successors_instr i)
                end) &&
  (* so does the entry point *)
  Pos.leb f.(fn_entrypoint) mpc.

(** [max_pc_function] once, not once per instruction. *)
Definition stub_bounds_ok (f: function) : bool := stub_bounds_ok_with (max_pc_function f) f.

(** The stubs move a register with the transfer of its (principal) type:
    the type must be exact, not [Tany32]/[Tany64], for the value to cross
    the bus unchanged. *)
Definition typ_exact (t: typ) : bool :=
  match t with Tany32 | Tany64 => false | _ => true end.

Fixpoint regs_exact (env: RTLtyping.regenv) (n: nat) : bool :=
  match n with
  | O => true
  | S k => typ_exact (env (Pos.of_succ_nat k)) && regs_exact env k
  end.

Definition types_exact (f: function) (env: RTLtyping.regenv) : bool :=
  regs_exact env (Pos.to_nat (max_reg_function f)) && typ_exact (proj_sig_res f.(fn_sig)).

(** The registers that the unit has.  The compiler checks that those that
    the stub reads are among them. *)
Definition in_used (f: function) : reg -> bool :=
  let t := List.fold_left (fun t r => PTree.set r tt t) (used_regs f) (PTree.empty unit) in
  fun r => match t!r with Some _ => true | None => false end.

Lemma in_used_ok f r: in_used f r = true -> In r (used_regs f).
Proof.
  unfold in_used. generalize (used_regs f). intros l.
  assert (G: forall l t, (List.fold_left (fun t r => PTree.set r tt t) l t)!r <> None -> In r l \/ t!r <> None).
  { induction l0 as [|x l0 IH]; cbn [fold_left]; intros t N; [auto|]. destruct (IH _ N) as [I|I]; [cbn; auto|].
    rewrite PTree.gsspec in I. destruct (peq r x); [subst; cbn; auto | auto]. }
  intros E. destruct (G l (PTree.empty unit)) as [I|I]; [intros N; rewrite N in E; discriminate | exact I | rewrite PTree.gempty in I; congruence].
Qed.

Definition transl_stub (id: ident) (f: function) (upcalls: list node) : res function :=
  if negb (stub_bounds_ok f) then Error (msg "function too large for a hardware unit") else
  if negb (kd_wf (transl_function id f)) then Error (msg "ill-sized hardware design (internal error)") else
  do env <- RTLtyping.type_function f;
  if negb (types_exact f env) then Error (msg "hardware function with an untyped register") else
  match Liveness.analyze (strict_function f) with
  | None => Error (msg "liveness analysis failed")
  | Some live =>
  let m := max_reg_function f in
  let used := in_used f in
  if negb (List.forallb (fun r => Pos.leb r m && used r)
             (live_at_entry f live ++ List.concat (List.map (live_after live) upcalls)))
  then Error (msg "liveness: register out of range") else
  let r1 := Pos.succ m in
  let r2 := Pos.succ r1 in
  let r3 := Pos.succ r2 in
  let r4 := Pos.succ r3 in
  let r5 := Pos.succ r4 in
  let r6 := Pos.succ r5 in
  let r7 := Pos.succ r6 in
  let (entry, s) := stub_code (unit_id_of id) env r1 r2 r3 r4 r5 r6 r7 f live upcalls
                              (mkbstate 1%positive (PTree.empty instruction)) in
  OK (mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize) s.(b_code) entry)
  end.

(** The registers that the stub keeps if it can ([stub_keep]; any choice
    is correct): all of them.  Those that qualify are mostly base
    addresses (the prologue's), parameters, and values that the CPU
    loads. *)
Definition keep_cand (f: function) (pro: list (reg * operation)) : list reg := used_regs f.

(** The stub of a fast unit [d] (HWFast.v), whose prologue is [pro]. *)
Definition transl_stub_pro (id: ident) (f: function) (d: kdesign) (pro: list (reg * operation)) : res function :=
  if negb (stub_bounds_ok f) then Error (msg "function too large for a hardware unit") else
  if negb (kd_wf d) then Error (msg "ill-sized hardware design (internal error)") else
  do env <- RTLtyping.type_function f;
  if negb (types_exact f env) then Error (msg "hardware function with an untyped register") else
  match Liveness.analyze (strict_function f) with
  | None => Error (msg "liveness analysis failed")
  | Some live =>
  let m := max_reg_function f in
  let used := in_used f in
  if negb (List.forallb (fun r => Pos.leb r m && used r)
             (live_at_entry f live ++ map fst pro ++ List.concat (List.map (live_after live) d.(kd_upcalls))))
  then Error (msg "liveness: register out of range") else
  let r1 := Pos.succ m in
  let r2 := Pos.succ r1 in
  let r3 := Pos.succ r2 in
  let r4 := Pos.succ r3 in
  let r5 := Pos.succ r4 in
  let r6 := Pos.succ r5 in
  let r7 := Pos.succ r6 in
  let (entry, s) := stub_code_pro (unit_id_of id) env r1 r2 r3 r4 r5 r6 r7 f live d.(kd_upcalls) pro
                              (stub_keep f d.(kd_upcalls) (keep_cand f pro))
                              (mkbstate 1%positive (PTree.empty instruction)) in
  OK (mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize) s.(b_code) entry)
  end.
