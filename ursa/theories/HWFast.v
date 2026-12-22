(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  Fast hardware units (ccomp -fhw-fast).  Proved in a configuration: *)
(*  UrsaFastEnd.ursa_fast_correct.                                     *)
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
Require Errors RTLtyping.

Local Open Scope Z_scope.

(** * Options *)

Record options : Type := mkoptions {
  o_depth: nat;      (**r combinational depth budget of a cycle; 0: no chaining *)
  o_branches: nat;   (**r branches a cycle can go through (if-conversion) *)
  o_memport: bool;   (**r the unit has memory ports *)
  o_lports: nat;     (**r load ports (loads in flight at once); >= 1 with [o_memport] *)
  o_fports: nat;     (**r floating-point unit ports (0: float operations are upcalls) *)
  o_narrow: bool;    (**r 32-bit registers for 32-bit values *)
  o_sports: nat;     (**r store ports (stores per cycle); >= 1 with [o_memport] *)
  o_partition: nat;  (**r frames of up to this many slots become registers (0: off) *)
  o_hwinline: bool;  (**r callees are inlined into hardware functions (HWInline) *)
  o_ext: bool        (**r loads and floating-point operations are requests to the adapter,
                          answered within the cycle ([KEext]) *)
}.

(** * Memory port registers *)

(** A load port and a store port: a cycle can post a store and issue a
    load (the adapter performs the store first: in a block, a load
    issue comes last). *)
Record mport : Type := mkmport {
  mp_lreq: reg; mp_laddr: reg; mp_lsize: reg; mp_rdata: reg; mp_resp: reg;
  mp_sreq: reg; mp_saddr: reg; mp_sdata: reg; mp_ssize: reg
}.

(** The largest register of [f].  The same as [max_reg_function], under
    a name of its own so that the extracted compiler can compute it once
    per function (extraction memoizes it, by physical equality); the
    port numbers below are computed from it at every step of [chain]. *)
Definition mrf (f: function) : positive := max_reg_function f.

(** The same for [max_pc_function], which the check uses for every state. *)
Definition mpf (f: function) : positive := max_pc_function f.

(** [memo1 g] and [memo2 g] are [g].  Extraction caches the last result
    (the function argument compared by physical equality, the options by
    structural equality): the state set of a function is used by its
    translation and by the check, each several times. *)
Definition memo1 {A B: Type} (g: A -> B) : A -> B := g.
Definition memo2 {A B C: Type} (g: A -> B -> C) : A -> B -> C := g.

Definition mport_of (f: function) : mport :=
  let b := Pos.succ (mrf f) in
  mkmport b (Pos.add b 1) (Pos.add b 2) (Pos.add b 3) (Pos.add b 4)
          (Pos.add b 5) (Pos.add b 6) (Pos.add b 7) (Pos.add b 8).

Definition mport_regs (mp: mport) : list reg :=
  mp_lreq mp :: mp_laddr mp :: mp_lsize mp :: mp_rdata mp :: mp_resp mp ::
  mp_sreq mp :: mp_saddr mp :: mp_sdata mp :: mp_ssize mp :: nil.

(** Load ports: port 0 is the load half of [mport]; ports 1, 2, ... are
    five more registers each, after it. *)
Record lport : Type := mklport { lp_req: reg; lp_addr: reg; lp_size: reg; lp_data: reg; lp_resp: reg }.

Definition lport_of (f: function) (j: nat) : lport :=
  match j with
  | O => let mp := mport_of f in mklport (mp_lreq mp) (mp_laddr mp) (mp_lsize mp) (mp_rdata mp) (mp_resp mp)
  | S j' =>
      let b := Zpos (Pos.succ (mrf f)) + 9 + 5 * Z.of_nat j' in
      mklport (Z.to_pos b) (Z.to_pos (b + 1)) (Z.to_pos (b + 2)) (Z.to_pos (b + 3)) (Z.to_pos (b + 4))
  end.

Definition lport_regs (lp: lport) : list reg :=
  lp_req lp :: lp_addr lp :: lp_size lp :: lp_data lp :: lp_resp lp :: nil.

(** The registers of the extra load ports 1 .. n-1. *)
Fixpoint extra_lport_regs (f: function) (n: nat) : list reg :=
  match n with
  | O | S O => nil
  | S n' => extra_lport_regs f n' ++ lport_regs (lport_of f n')
  end.

(** Floating-point unit ports ([-fhw-fpu]): like load ports, a request
    (operation, two operands) and a response; the unit outside the circuit
    (an IEEE-754 core, such as Berkeley HardFloat) answers after a
    latency.  Six registers each, after the load ports. *)
Record fport : Type := mkfport { fp_req: reg; fp_op: reg; fp_a: reg; fp_b: reg; fp_res: reg; fp_resp: reg }.

Definition fport_of (f: function) (j: nat) : fport :=
  let b := Zpos (Pos.succ (mrf f)) + 9 + 5 * 64 + 6 * Z.of_nat j in
  mkfport (Z.to_pos b) (Z.to_pos (b + 1)) (Z.to_pos (b + 2)) (Z.to_pos (b + 3)) (Z.to_pos (b + 4)) (Z.to_pos (b + 5)).

Definition fport_regs (p: fport) : list reg :=
  fp_req p :: fp_op p :: fp_a p :: fp_b p :: fp_res p :: fp_resp p :: nil.

Fixpoint fport_all_regs (f: function) (n: nat) : list reg :=
  match n with
  | O => nil
  | S n' => fport_all_regs f n' ++ fport_regs (fport_of f n')
  end.

Definition cmp_code (c: comparison) : Z :=
  match c with Ceq => 0 | Cne => 1 | Clt => 2 | Cle => 3 | Cgt => 4 | Cge => 5 end.

(** The operation codes of the FPU (ursa/hwgen/hwgen.ml implements them),
    and the operands. *)
Definition fpu_op (op: operation) (args: list reg) : option (Z * reg * reg) :=
  match op, args with
  | Oaddf, a :: b :: nil => Some (1, a, b)
  | Osubf, a :: b :: nil => Some (2, a, b)
  | Omulf, a :: b :: nil => Some (3, a, b)
  | Odivf, a :: b :: nil => Some (4, a, b)
  | Oaddfs, a :: b :: nil => Some (5, a, b)
  | Osubfs, a :: b :: nil => Some (6, a, b)
  | Omulfs, a :: b :: nil => Some (7, a, b)
  | Odivfs, a :: b :: nil => Some (8, a, b)
  | Osingleoffloat, a :: nil => Some (9, a, a)
  | Ofloatofsingle, a :: nil => Some (10, a, a)
  | Ointoffloat, a :: nil => Some (11, a, a)
  | Ofloatofint, a :: nil => Some (12, a, a)
  | Ointofsingle, a :: nil => Some (13, a, a)
  | Osingleofint, a :: nil => Some (14, a, a)
  | Olongoffloat, a :: nil => Some (15, a, a)
  | Ofloatoflong, a :: nil => Some (16, a, a)
  | Olongofsingle, a :: nil => Some (17, a, a)
  | Osingleoflong, a :: nil => Some (18, a, a)
  | Onegf, a :: nil => Some (19, a, a)
  | Oabsf, a :: nil => Some (20, a, a)
  | Onegfs, a :: nil => Some (21, a, a)
  | Oabsfs, a :: nil => Some (22, a, a)
  | Omaxf, a :: b :: nil => Some (23, a, b)
  | Ominf, a :: b :: nil => Some (24, a, b)
  | Ocmp (Ccompf c), a :: b :: nil => Some (32 + cmp_code c, a, b)
  | Ocmp (Cnotcompf c), a :: b :: nil => Some (40 + cmp_code c, a, b)
  | Ocmp (Ccompfs c), a :: b :: nil => Some (48 + cmp_code c, a, b)
  | Ocmp (Cnotcompfs c), a :: b :: nil => Some (56 + cmp_code c, a, b)
  | _, _ => None
  end.

(** Store ports: port 0 is the store half of [mport]; ports 1, 2, ... are
    four more registers each, after the FPU ports.  The adapter performs
    a cycle's stores in port order, which is program order. *)
Record sport : Type := mksport { sp_req: reg; sp_addr: reg; sp_data: reg; sp_size: reg }.

Definition sport_of (f: function) (j: nat) : sport :=
  match j with
  | O => let mp := mport_of f in mksport (mp_sreq mp) (mp_saddr mp) (mp_sdata mp) (mp_ssize mp)
  | S j' =>
      let b := Zpos (Pos.succ (mrf f)) + 9 + 5 * 64 + 6 * 64 + 4 * Z.of_nat j' in
      mksport (Z.to_pos b) (Z.to_pos (b + 1)) (Z.to_pos (b + 2)) (Z.to_pos (b + 3))
  end.

Fixpoint extra_sport_regs (f: function) (n: nat) : list reg :=
  match n with
  | O | S O => nil
  | S n' => let p := sport_of f n' in extra_sport_regs f n' ++ (sp_req p :: sp_addr p :: sp_data p :: sp_size p :: nil)
  end.

(** * Frame partitioning ([-fhw-partition=N])

    A small frame whose address stays in the unit becomes registers, one
    per slot (Vitis' complete array partitioning, LLVM's SROA).  The
    frame's base addresses are tracked through their copies
    ([alias]: register -> offset from the stack pointer; each defined
    once, as [stack(ofs)] or [alias + c]); every other use of them must
    be as the base of a load or store address, and every such access has
    the same size [s].  Slot [j] holds the bytes [j*s .. j*s+s-1] of the
    frame, as the value last stored there. *)
Record fpart : Type := mkfpart {
  fpp_size: Z;              (**r slot size, in bytes *)
  fpp_log: Z;               (**r log2 of the slot size *)
  fpp_bits: nat;            (**r the slots are 2^fpp_bits registers *)
  fpp_slot0: Z;             (**r register of slot 0 *)
  fpp_alias: PTree.t Z      (**r frame addresses: register -> offset *)
}.

Definition ndefs_map (f: function) : PTree.t nat :=
  PTree.fold (fun m _ i =>
    match instr_defs i with
    | Some d => PTree.set d (S (match m!d with Some k => k | None => O end)) m
    | None => m
    end) f.(fn_code) (PTree.empty _).

Definition frame_aliases (f: function) : PTree.t Z :=
  let nd := ndefs_map f in
  let once r := match nd!r with Some (S O) => negb (In_dec peq r f.(fn_params)) | _ => false end in
  let step al :=
    PTree.fold (fun al _ i =>
      match i with
      | Iop (Oleal (Ainstack ofs)) nil d _ =>
          if once d then PTree.set d (Ptrofs.signed ofs) al else al
      | Iop (Oleal (Aindexed c)) (r :: nil) d _ =>
          match al!r, al!d with
          | Some o, None => if once d then PTree.set d (o + c) al else al
          | _, _ => al
          end
      | Iop Omove (r :: nil) d _ =>
          match al!r, al!d with
          | Some o, None => if once d then PTree.set d o al else al
          | _, _ => al
          end
      | _ => al
      end) f.(fn_code) al in
  Nat.iter (List.length (PTree.elements f.(fn_code))) step (PTree.empty _).

(** The frame slot of an access, if it is one: [Some (inl j)] for a
    constant slot, [Some (inr e)] for slot [e] (an expression of the
    other address argument). *)
Definition frame_index (al: PTree.t Z) (s lg: Z) (a: addressing) (args: list reg)
  : option (Z + kexpr) :=
  match a, args with
  | Ainstack ofs, nil =>
      let o := Ptrofs.signed ofs in
      if Z.eqb (Z.modulo o s) 0 then Some (inl (Z.div o s)) else None
  | Aindexed ofs, r :: nil =>
      match al!r with
      | Some o => if Z.eqb (Z.modulo (o + ofs) s) 0 then Some (inl (Z.div (o + ofs) s)) else None
      | None => None
      end
  | Aindexed2scaled sc ofs, r :: ri :: nil =>
      match al!r with
      | Some o =>
          if Z.eqb sc s && Z.eqb (Z.modulo (o + ofs) s) 0
          then Some (inr (bin KPlus (rd ri) (z64c (Z.div (o + ofs) s)))) else None
      | None => None
      end
  | Aindexed2 ofs, r :: ri :: nil =>
      match al!r with
      | Some o =>
          if Z.eqb (Z.modulo (o + ofs) s) 0
          then Some (inr (bin KPlus (bin KLsr (rd ri) (z64c lg)) (z64c (Z.div (o + ofs) s)))) else None
      | None => None
      end
  | _, _ => None
  end.

Definition is_frame_access (al: PTree.t Z) (a: addressing) (args: list reg) : bool :=
  match a, args with
  | Ainstack _, nil => true
  | _, r :: _ => match al!r with Some _ => true | None => false end
  | _, _ => false
  end.

(** The size of the first frame access, if any. *)
Definition frame_size (al: PTree.t Z) (f: function) : option Z :=
  PTree.fold (fun acc _ i =>
    match acc with
    | Some _ => acc
    | None =>
        match i with
        | Iload ch a args _ _ | Istore ch a args _ _ =>
            if is_frame_access al a args then Some (size_chunk ch) else None
        | _ => None
        end
    end) f.(fn_code) None.

Definition frame_uses_ok (al: PTree.t Z) (s lg: Z) (i: instruction) : bool :=
  let isal r := match al!r with Some _ => true | None => false end in
  let access ch a args :=
    if is_frame_access al a args then
      Z.eqb (size_chunk ch) s &&
      (match frame_index al s lg a args with Some _ => true | None => false end) &&
      negb (existsb isal (List.tl args))
    else negb (existsb isal args) in
  match i with
  | Iop (Oleal (Ainstack _)) nil d _ => isal d
  | Iop (Oleal (Aindexed _)) (r :: nil) d _ => if isal d then true else negb (isal r)
  | Iop Omove (r :: nil) d _ => if isal d then true else negb (isal r)
  | Iload _ (Ainstack _) _ _ _ | Istore _ (Ainstack _) _ _ _ => false
  | Iload ch a args _ _ => access ch a args
  | Istore ch a args src _ => negb (isal src) && access ch a args
  | _ => negb (existsb isal (instr_uses i))
  end.

Fixpoint log2_exact (s: Z) (fuel: nat) : option Z :=
  match fuel with
  | O => None
  | S fuel' => if Z.eqb s 1 then Some 0 else
               if Z.eqb (Z.modulo s 2) 0 then option_map Z.succ (log2_exact (Z.div s 2) fuel') else None
  end.

Fixpoint bits_for (n: Z) (fuel: nat) : nat :=
  match fuel with
  | O => O
  | S fuel' => if Z.leb n 1 then O else S (bits_for (Z.div (n + 1) 2) fuel')
  end.

Definition partition_of (maxslots: nat) (f: function) : option fpart :=
  if Nat.eqb maxslots 0 then None else
  let al := frame_aliases f in
  match frame_size al f with
  | None => None
  | Some s =>
      match log2_exact s 4 with
      | None => None
      | Some lg =>
          let n := Z.div (f.(fn_stacksize) + s - 1) s in
          let bits := bits_for n 8 in
          (* a variable index costs a mux tree: frames indexed that way
             are limited to a quarter of the slots *)
          let dyn := PTree.fold (fun d _ i =>
                       d || match i with
                            | Iload _ a args _ _ | Istore _ a args _ _ =>
                                match frame_index al s lg a args with Some (inr _) => true | _ => false end
                            | _ => false
                            end) f.(fn_code) false in
          let lim := if dyn then Z.div (Z.of_nat maxslots) 4 else Z.of_nat maxslots in
          if Z.ltb 0 n && Z.leb (two_power_nat bits) lim &&
             PTree.fold (fun ok _ i => ok && frame_uses_ok al s lg i) f.(fn_code) true
          then Some (mkfpart s lg bits (Zpos (Pos.succ (mrf f)) + 9 + 5 * 64 + 6 * 64 + 4 * 64) al)
          else None
      end
  end.

Definition part_regs (p: option fpart) : list reg :=
  match p with
  | Some fp => List.map (fun j => Z.to_pos (fpp_slot0 fp + Z.of_nat j)) (List.seq 0 (Nat.pow 2 (fpp_bits fp)))
  | None => nil
  end.

(** The value a load of [ch] reads from a slot holding [v]. *)
Definition slot_val (ch: memory_chunk) (v: kexpr) : kexpr :=
  match ch with
  | Mint8signed => z64 (KEunop (KSExt 32) (KEunop (KSlice 0 8) v))
  | Mint8unsigned => z64 (KEunop (KSlice 0 8) v)
  | Mint16signed => z64 (KEunop (KSExt 32) (KEunop (KSlice 0 16) v))
  | Mint16unsigned => z64 (KEunop (KSlice 0 16) v)
  | Mint32 | Mfloat32 | Many32 => z64 (KEunop (KSlice 0 32) v)
  | _ => v
  end.

Definition chunk_size (c: memory_chunk) : Z := size_chunk c.

(** The register representation of a loaded value, from its bytes
    (zero-extended to 64 bits). *)
(** The adapter's request code for the bytes that [c] loads. *)
Definition load_code (c: memory_chunk) : Z := 256 + size_chunk c.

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
  | KRret | KRpseudo _ | KRext _ _ _ => data_width
  end.

Fixpoint subst (env: PTree.t kexpr) (e: kexpr) : kexpr :=
  match e with
  | KEread (KRpseudo r) => match env!r with Some e' => e' | None => e end
  | KEread _ | KEconst _ _ => e
  | KEunop op e1 => KEunop op (subst env e1)
  | KEbinop op e1 e2 => KEbinop op (subst env e1) (subst env e2)
  | KEmux c e1 e2 => KEmux (subst env c) (subst env e1) (subst env e2)
  | KEext f e1 e2 => KEext f (subst env e1) (subst env e2)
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
  (* a shift by a constant is wiring *)
  | KEbinop (KLsl | KLsr | KAsr) e1 (KEconst _ _) => edepth e1
  | KEbinop _ e1 e2 => S (Nat.max (edepth e1) (edepth e2))
  | KEmux c e1 e2 => S (Nat.max (edepth c) (Nat.max (edepth e1) (edepth e2)))
  | KEext _ e1 e2 => S (Nat.max (edepth e1) (edepth e2))
  end.

Fixpoint esize (e: kexpr) : nat :=
  match e with
  | KEread _ | KEconst _ _ => 1
  | KEunop _ e1 => S (esize e1)
  | KEbinop _ e1 e2 => S (esize e1 + esize e2)
  | KEmux c e1 e2 => S (esize c + esize e1 + esize e2)
  | KEext _ e1 e2 => S (esize e1 + esize e2)
  end.

(** No expression grows past this size (duplication by substitution). *)
Definition size_max : nat := 400.

Section TRANSL.

Variable opts: options.
Variable f: function.
Variable pcw: nat.
(** The registers that hold 32-bit values ([int], [float32]): written
    masked to 32 bits, so that synthesis removes their upper halves. *)
Variable narrow: PTree.t unit.
Variable part: option fpart.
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

(** Loads and floating-point operations as requests to the adapter, when
    [o_ext] is on: expressions like the others. *)
Definition tr_opx (op: operation) (args: list reg) : option kexpr :=
  match tr_operation op args with
  | Some e => Some e
  | None =>
      if o_ext opts then
        match fpu_op op args with
        | Some (code, a, b) => Some (KEext code (rd a) (rd b))
        | None => None
        end
      else None
  end.

Definition tr_loadx (ch: memory_chunk) (a: addressing) (args: list reg) : option kexpr :=
  if o_ext opts then
    match tr_addressing64 a args with
    | Some ea => Some (load_ext ch (KEext (load_code ch) ea (KEconst 64 0)))
    | None => None
    end
  else None.

(** Stores that the unit hands to the adapter instead of the CPU: it stops
    with the address in [ret], and status 0; the adapter performs the
    store when the CPU next reads the status, and resumes the unit. *)
Definition xstore (i: instruction)
  : option (memory_chunk * addressing * list reg * reg * node * kexpr) :=
  match i with
  | Istore ch a args src s =>
      if o_ext opts then
        match tr_addressing64 a args with
        | Some ea => Some (ch, a, args, src, s, ea)
        | None => None
        end
      else None
  | _ => None
  end.

(** The number of requests in an expression. *)
Fixpoint next (e: kexpr) : nat :=
  match e with
  | KEconst _ _ | KEread _ => O
  | KEunop _ e1 => next e1
  | KEbinop _ e1 e2 => next e1 + next e2
  | KEmux c e1 e2 => next c + next e1 + next e2
  | KEext _ e1 e2 => S (next e1 + next e2)
  end.

(** [e] fits the cycle after the pending writes [env]: the depth and size
    budgets; it does not use the answer to a request of this cycle (the
    request would be repeated in [e]); and a request finds a free port. *)
Definition fitx (first: bool) (cd: nat) (env: PTree.t kexpr) (e: kexpr) (wrap: kexpr -> kexpr) : bool :=
  if first then true else
  fits first cd (wrap (subst env e)) &&
  (if o_ext opts then
     Nat.eqb (next (subst env e)) (next e) &&
     (Nat.eqb (next e) 0 ||
      Nat.ltb (PTree.fold (fun n _ x => n + next x)%nat env O) (Nat.max 1 (o_lports opts)))
   else true).

(** The instructions that the unit hands to the CPU. *)
Definition fast_upcall (i: instruction) : bool :=
  match i with
  | Iload _ a args _ _ | Istore _ a args _ _ =>
      match mem_addr a args with
      | Some _ => false
      | None => match i with
                | Iload ch _ _ _ _ => match tr_loadx ch a args with Some _ => false | None => true end
                | _ => true
                end
      end
  | Iop op args _ _ =>
      match tr_opx op args with
      | Some _ => false
      | None =>
          match fpu_op op args with
          | Some _ => Nat.eqb (o_fports opts) 0
          | None => true
          end
      end
  | _ => needs_upcall i
  end.

Definition wr (r: reg) (e: kexpr) : kaction := KAwrite (KRpseudo r) e.

Definition narrowed (r: reg) (e: kexpr) : kexpr :=
  match narrow!r with
  | Some _ => KEunop (KZExt data_width) (KEunop (KSlice 0 32) e)
  | None => e
  end.

Definition flush (env: PTree.t kexpr) (a: kaction) : kaction :=
  PTree.fold (fun acc r e => KAseq (wr r (narrowed r e)) acc) env a.

Definition goto (n: node) : kaction := set_pc pcw n.

(** Results in flight: the destination, what it is (a load of a chunk, or
    an FPU operation), and the port. *)
Inductive pkind : Type := PL (ch: memory_chunk) | PF.

Definition pkind_eq (x y: pkind) : {x = y} + {x <> y}.
Proof. decide equality. apply chunk_eq. Defined.

Definition pending : Type := list (reg * pkind * nat).

Definition is_pl (p: reg * pkind * nat) : bool := match snd (fst p) with PL _ => true | PF => false end.
Definition nloads (pend: pending) : nat := List.length (List.filter is_pl pend).
Definition nfpu (pend: pending) : nat := List.length (List.filter (fun p => negb (is_pl p)) pend).

(** The states of the unit: block heads (RTL nodes), and the wait
    states of loads in flight, numbered above the nodes: [TW k n pend]
    waits for the loads [pend], then goes on from [n]. *)
Inductive target : Type :=
  | TN (n: node)
  | TW (k: positive) (n: node) (pend: pending).

Definition pend_eq (p q: pending) : {p = q} + {p <> q}.
Proof.
  apply list_eq_dec. intros [[a b] c] [[a' b'] c'].
  destruct (peq a a'); [|right; congruence].
  destruct (pkind_eq b b'); [|right; congruence].
  destruct (Nat.eq_dec c c'); [|right; congruence].
  left; congruence.
Defined.

(** Wait states already numbered, and the next free number: the same
    node with the same loads in flight is the same state (otherwise a
    loop that always ends a cycle with a load in flight would unroll). *)
Definition wkeys : Type := (list (node * pending * positive) * positive)%type.

Fixpoint wfind (l: list (node * pending * positive)) (n: node) (pend: pending) : option positive :=
  match l with
  | nil => None
  | (n', p', k) :: l' => if peq n n' && (if pend_eq pend p' then true else false) then Some k else wfind l' n pend
  end.

Definition wkey (w: wkeys) (n: node) (pend: pending) : positive * wkeys :=
  match wfind (fst w) n pend with
  | Some k => (k, w)
  | None => (snd w, ((n, pend, snd w) :: fst w, Pos.succ (snd w)))
  end.

Definition pend_regs (pend: pending) : list reg := List.map (fun p => fst (fst p)) pend.

(** Does [i] read or write a register whose load is in flight? *)
Definition touches (pend: pending) (i: instruction) : bool :=
  let rs := pend_regs pend in
  existsb (fun r => In_dec peq r rs) (instr_uses i) ||
  match instr_defs i with Some d => In_dec peq d rs | None => false end.

(** Frame partitioning: the slot accessed, and slot selection. *)
Definition part_access (a: addressing) (args: list reg) : option (fpart * (Z + kexpr)) :=
  match part with
  | Some fp =>
      match frame_index (fpp_alias fp) (fpp_size fp) (fpp_log fp) a args with
      | Some x => Some (fp, x)
      | None => None
      end
  | None => None
  end.

Definition slot_reg (fp: fpart) (j: Z) : reg := Z.to_pos (fpp_slot0 fp + j).

Fixpoint slot_tree (env: PTree.t kexpr) (fp: fpart) (idx: kexpr) (bits: nat) (lo: Z) : kexpr :=
  match bits with
  | O => subst env (rd (slot_reg fp lo))
  | S b => KEmux (KEunop (KSlice b 1) idx)
                 (slot_tree env fp idx b (lo + two_power_nat b))
                 (slot_tree env fp idx b lo)
  end.

Definition slot_read (env: PTree.t kexpr) (fp: fpart) (x: Z + kexpr) : option kexpr :=
  match x with
  | inl j => if Z.leb 0 j && Z.ltb j (two_power_nat (fpp_bits fp)) then Some (subst env (rd (slot_reg fp j))) else None
  | inr e => Some (slot_tree env fp (subst env e) (fpp_bits fp) 0)
  end.

Definition slot_write (env: PTree.t kexpr) (fp: fpart) (x: Z + kexpr) (v: kexpr) : option (PTree.t kexpr) :=
  match x with
  | inl j => if Z.leb 0 j && Z.ltb j (two_power_nat (fpp_bits fp)) then Some (PTree.set (slot_reg fp j) v env) else None
  | inr e =>
      let idx := subst env e in
      Some (List.fold_left (fun env' j =>
              let r := slot_reg fp (Z.of_nat j) in
              PTree.set r (KEmux (bin KEq idx (z64c (Z.of_nat j))) v (subst env (rd r))) env')
            (List.seq 0 (Nat.pow 2 (fpp_bits fp))) env)
  end.

(** [chain fuel first env cd nb smem pend key n]: the rest of a block,
    from [n].  [env] maps the registers written so far in this cycle to
    their new value (expressions over the registers at the beginning of
    the cycle); [cd] is the depth of the guarding branch conditions, [nb]
    the number of branches the cycle can still go through; [smem] is
    the number of stores the cycle has posted; [pend] are the loads
    issued in this cycle, whose values arrive later; [key] is the next
    free number for a wait state.  Returns the action, the states it
    can go to, and the next free number.

    A load is issued on a free port and the block goes on (Bambu and
    LegUp overlap memory accesses the same way); the block stops where
    an instruction needs a value in flight, at a store (the adapter
    performs stores before loads), or when the ports run out, and goes
    to a wait state. *)
Fixpoint chain (fuel: nat) (first: bool) (env: PTree.t kexpr) (cd nb: nat) (smem: nat)
               (pend: pending) (key: wkeys) (n: node)
  : kaction * list target * wkeys :=
  let stop :=
    match pend with
    | nil => (flush env (goto n), TN n :: nil, key)
    | _ => let (k, key') := wkey key n pend in (flush env (goto k), TW k n pend :: nil, key')
    end in
  match fuel with
  | O => stop
  | S fuel' =>
  match f.(fn_code)!n with
  | None => stop
  | Some i =>
  if touches pend i then stop else
  if fast_upcall i then
    match pend with
    | nil => (flush env
                (match xstore i with
                 | Some (_, _, _, _, _, ea) =>
                     KAseq (goto n) (KAseq (KAwrite KRret (subst env ea)) (set_status st_idle))
                 | None => KAseq (goto n) (set_status st_upcall)
                 end), nil, key)
    | _ => stop
    end
  else
  match i with
  | Inop s => chain fuel' false env cd nb smem pend key s
  | Iop op args res s =>
      match tr_opx op args with
      | Some e =>
          let e' := w64 (subst env e) in
          if fitx first cd env e w64 then chain fuel' false (PTree.set res e' env) cd nb smem pend key s else stop
      | None =>
          match fpu_op op args with
          | Some (code, a, b) =>
              let j := nfpu pend in
              let ea := subst env (rd a) in
              let eb := subst env (rd b) in
              if negb (Nat.ltb j (o_fports opts)) || negb (fits first cd ea) || negb (fits first cd eb) then stop else
              let fp := fport_of f j in
              let req := KAseq (wr (fp_req fp) (KEconst 64 1))
                         (KAseq (wr (fp_op fp) (KEconst 64 code))
                         (KAseq (wr (fp_a fp) ea) (wr (fp_b fp) eb))) in
              match chain fuel' false (PTree.remove res env) cd nb smem (pend ++ (res, PF, j) :: nil) key s with
              | (a', x, k) => (KAseq req a', x, k)
              end
          | None => stop
          end
      end
  | Icond c args s1 s2 =>
      match tr_condition c args with
      | Some e =>
          let e' := subst env e in
          if negb (fitx first cd env e (fun x => x)) then stop else
          match nb with
          | S nb' =>
              let cd' := S (Nat.max cd (edepth e')) in
              match chain fuel' false env cd' nb' smem pend key s1 with
              | (a1, x1, k1) =>
                  match chain fuel' false env cd' nb' smem pend k1 s2 with
                  | (a2, x2, k2) => (KAif e' a1 a2, x1 ++ x2, k2)
                  end
              end
          | O =>
              match pend with
              | nil => (flush env (KAwrite KRpc (KEmux e' (pc_const pcw s1) (pc_const pcw s2))),
                        TN s1 :: TN s2 :: nil, key)
              | _ => stop
              end
          end
      | None => stop
      end
  | Ijumptable r tbl =>
      match pend with
      | nil => (flush env (KAwrite KRpc (jumptable pcw (lo32 (subst env (rd r))) tbl 0)), List.map TN tbl, key)
      | _ => stop
      end
  | Ireturn o =>
      match pend with
      | nil =>
          let e := match o with Some r => subst env (rd r) | None => KEconst 64 0 end in
          (* [pc] names the return, as in the one-step unit *)
          (flush env (KAseq (goto n) (KAseq (KAwrite KRret e) (set_status st_done))), nil, key)
      | _ => stop
      end
  | Istore ch a args src s =>
      match part_access a args with
      | Some (fp, x) =>
          let v := subst env (rd src) in
          match slot_write env fp x v with
          | Some env' =>
              if negb (fits first cd v) then stop else
              chain fuel' false env' cd nb smem pend key s
          | None => stop
          end
      | None =>
      match pend, mem_addr a args with
      | nil, Some ea =>
          let ea' := subst env ea in
          let d := subst env (rd src) in
          if Nat.leb (Nat.max 1 (o_sports opts)) smem || negb (fits first cd ea') || negb (fits first cd d) then stop else
          let sp := sport_of f smem in
          let req := KAseq (wr (sp_req sp) (KEconst 64 1))
                     (KAseq (wr (sp_addr sp) ea')
                     (KAseq (wr (sp_data sp) d)
                            (wr (sp_size sp) (KEconst 64 (chunk_size ch))))) in
          match chain fuel' false env cd nb (S smem) pend key s with
          | (a', x, k) => (KAseq req a', x, k)
          end
      | _, _ => stop
      end
      end
  | Iload ch a args dst s =>
      match part_access a args with
      | Some (fp, x) =>
          match slot_read env fp x with
          | Some v =>
              let e' := w64 (slot_val ch v) in
              if fits first cd e' then chain fuel' false (PTree.set dst e' env) cd nb smem pend key s else stop
          | None => stop
          end
      | None =>
      match tr_loadx ch a args with
      | Some e =>
          if fitx first cd env e w64
          then chain fuel' false (PTree.set dst (w64 (subst env e)) env) cd nb smem pend key s else stop
      | None =>
      match mem_addr a args with
      | Some ea =>
          let ea' := subst env ea in
          let j := nloads pend in
          if negb (fits first cd ea') || negb (Nat.ltb j (Nat.max 1 (o_lports opts))) then stop else
          let lp := lport_of f j in
          let req := KAseq (wr (lp_req lp) (KEconst 64 1))
                     (KAseq (wr (lp_addr lp) ea')
                            (wr (lp_size lp) (KEconst 64 (chunk_size ch)))) in
          match chain fuel' false (PTree.remove dst env) cd nb smem (pend ++ (dst, PL ch, j) :: nil) key s with
          | (a', x, k) => (KAseq req a', x, k)
          end
      | None => stop
      end
      end
      end
  | _ => stop
  end
  end
  end.

Definition cmp_reg (r: reg) (op: kbinop) (k: Z) : kexpr := bin op (rd r) (KEconst 64 k).

(** The state of head [n]. *)
Definition block (fuel: nat) (key: wkeys) (n: node) : kaction * list target * wkeys :=
  chain fuel true (PTree.empty _) O (o_branches opts) O nil key n.

(** A wait state: once every load in flight has answered, take the
    values and go on from [n]. *)
Definition wait_block (fuel: nat) (key: wkeys) (n: node) (pend: pending) : kaction * list target * wkeys :=
  let resp p := match p with
                | (_, PL _, j) => lp_resp (lport_of f j)
                | (_, PF, j) => fp_resp (fport_of f j)
                end in
  let ready := List.fold_left (fun c p => bin KAnd c (cmp_reg (resp p) KNe 0)) pend (KEconst 1 1) in
  let env0 := List.fold_left (fun e p =>
                 match p with
                 | (dst, PL ch, j) => PTree.set dst (w64 (load_ext ch (rd (lp_data (lport_of f j))))) e
                 | (dst, PF, j) => PTree.set dst (rd (fp_res (fport_of f j))) e
                 end)
                 pend (PTree.empty _) in
  let clears := List.fold_left (fun a p => KAseq (wr (resp p) (KEconst 64 0)) a) pend KAskip in
  match chain fuel false env0 O (o_branches opts) O nil key n with
  | (a', x, k) => (KAif ready (KAseq clears a') KAskip, x, k)
  end.

Definition tkey (t: target) : positive := match t with TN n => n | TW k _ _ => k end.

(** Worklist: the states reachable from the start. *)
Fixpoint states (fuel blockfuel: nat) (todo: list target) (key: wkeys) (acc: PTree.t kaction)
  : PTree.t kaction * wkeys :=
  match fuel with
  | O => (acc, key)
  | S fuel' =>
      match todo with
      | nil => (acc, key)
      | t :: todo' =>
          match acc!(tkey t) with
          | Some _ => states fuel' blockfuel todo' key acc
          | None =>
              match (match t with
                     | TN n => block blockfuel key n
                     | TW k n pend => wait_block blockfuel key n pend
                     end) with
              | (a, exits, key') => states fuel' blockfuel (exits ++ todo') key' (PTree.set (tkey t) a acc)
              end
          end
      end
  end.

End TRANSL.

(** Where the stub resumes the unit: the successors of the upcalls. *)
Definition upcall_succs (opts: options) (f: function) (pcw: nat) : list node :=
  PTree.fold (fun l n i => if fast_upcall opts i then successors_instr i ++ l else l)
             f.(fn_code) nil.

Definition fast_upcall_nodes (opts: options) (f: function) (pcw: nat) : list node :=
  PTree.fold (fun l n i => if fast_upcall opts i && match xstore opts i with None => true | _ => false end
                           then n :: l else l) f.(fn_code) nil.

(** The nodes that the adapter services. *)
Definition fast_store_nodes (opts: options) (f: function)
  : list (positive * (memory_chunk * positive * positive)) :=
  PTree.fold (fun l n i => match xstore opts i with
                           | Some (ch, _, _, src, s, _) => (n, (ch, src, s)) :: l
                           | None => l
                           end) f.(fn_code) nil.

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

(** The states of [f] (without its prologue), with [pcw] bits of [pc],
    and the next free wait-state number. *)
(** The registers of [f] whose type is a 32-bit one. *)
Definition narrow_regs (opts: options) (f: function) : PTree.t unit :=
  if o_narrow opts then
    match RTLtyping.type_function f with
    | Errors.OK env =>
        List.fold_left (fun t r =>
          match env r with
          | Tint | Tsingle | Tany32 => PTree.set r tt t
          | _ => t
          end) (used_regs f) (PTree.empty _)
    | Errors.Error _ => PTree.empty _
    end
  else PTree.empty _.

Definition gen_states (opts: options) (f0 f: function) (pcw: nat) : PTree.t kaction * wkeys :=
  let n := List.length (PTree.elements f.(fn_code)) in
  let nsucc := PTree.fold (fun k _ i => k + S (List.length (successors_instr i)))%nat f.(fn_code) O in
  let todo := f.(fn_entrypoint) :: upcall_succs opts f pcw in
  (* wait states are new states: room for as many as one per node and successor *)
  states opts f0 pcw (narrow_regs opts f0) (partition_of (if o_memport opts then o_partition opts else O) f0)
         (16 * (nsucc + List.length todo + 1)) (S n) (List.map TN todo)
         (nil, Pos.succ (max_pc_function f0)) (PTree.empty _).

(** The unit starts after the prologue. *)
Definition fast_entry (f0: function) : node := snd (prologue_of f0).

(** The function without its prologue (the stub executes it). *)
Definition fast_fn (f0: function) : function :=
  mkfunction f0.(fn_sig) f0.(fn_params) f0.(fn_stacksize) f0.(fn_code) (fast_entry f0).

(** The fuel of a block: the number of instructions, plus one. *)
Definition block_fuel : function -> nat :=
  memo1 (fun f0 => S (List.length (PTree.elements f0.(fn_code)))).

(** [pc] holds nodes and wait states: generate once to count them
    (the wait states are numbered from [max_pc + 1] up to the next free
    number, excluded). *)
Definition fast_pcw : options -> function -> nat :=
  memo2 (fun opts f0 =>
  let kmax := snd (snd (gen_states opts f0 (fast_fn f0) 62)) in
  Nat.max (pc_width f0) (Z.to_nat (Z.log2 (Zpos (Pos.pred kmax))) + 1)).

Definition fast_gen : options -> function -> PTree.t kaction * wkeys :=
  memo2 (fun opts f0 => gen_states opts f0 (fast_fn f0) (fast_pcw opts f0)).

Definition fast_states (opts: options) (f0: function) : PTree.t kaction :=
  fst (fast_gen opts f0).

Definition fast_part (opts: options) (f0: function) : option fpart :=
  partition_of (if o_memport opts then o_partition opts else O) f0.

(** The heads the unit must have: the entry, and where the stub resumes
    the unit after an upcall. *)
Definition fast_todo (opts: options) (f0: function) : list node :=
  fast_entry f0 :: upcall_succs opts (fast_fn f0) (fast_pcw opts f0).

Definition transl_function (opts: options) (id: ident) (f0: function) : kdesign :=
  let pcw := fast_pcw opts f0 in
  {| kd_name := id;
     kd_pc_width := pcw;
     kd_regs := used_regs f0 ++ (if o_memport opts
                                 then mport_regs (mport_of f0) ++ extra_lport_regs f0 (o_lports opts)
                                 else nil) ++ fport_all_regs f0 (o_fports opts)
                               ++ (if o_memport opts then extra_sport_regs f0 (o_sports opts) else nil)
                               ++ part_regs (fast_part opts f0);
     kd_entry := fast_entry f0;
     kd_rule := fast_rule pcw (fast_entry f0) (fast_states opts f0);
     kd_upcalls := fast_upcall_nodes opts (fast_fn f0) pcw;
     kd_stores := fast_store_nodes opts (fast_fn f0) |}.

(** * Validation

    The worklist of [states] is bounded by fuel.  The compiler checks
    that the states are closed: the heads [fast_todo] are states, and so
    is every exit of every state's block (a node's block, or a wait
    state's, found in the final wait-state table), and every state fits
    the [pc] register.  A unit whose state set were not closed would be
    refused; this never happens. *)
Definition fast_check (opts: options) (f0: function) : bool :=
  let pcw := fast_pcw opts f0 in
  let '(sts, key) := fast_gen opts f0 in
  let f := fast_fn f0 in
  let narrow := narrow_regs opts f0 in
  let part := fast_part opts f0 in
  let has (k: positive) := match sts!k with Some _ => true | None => false end in
  let exits (k: positive) : option (list target) :=
    if Pos.leb k (mpf f0) then
      Some (snd (fst (block opts f0 pcw narrow part (block_fuel f0) key k)))
    else
      match List.find (fun e => Pos.eqb (snd e) k) (fst key) with
      | Some (n, pend, _) => Some (snd (fst (wait_block opts f0 pcw narrow part (block_fuel f0) key n pend)))
      | None => None
      end in
  List.forallb has (fast_todo opts f0) &&
  PTree_Properties.for_all sts
    (fun k _ => Z.ltb (Zpos k) (two_power_nat pcw) &&
                match exits k with
                | Some l => List.forallb (fun t => has (tkey t)) l
                | None => false
                end).
