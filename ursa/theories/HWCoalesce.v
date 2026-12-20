(** * Register coalescing for hardware functions (validated)

    CompCert's RTL uses a fresh pseudo-register for every temporary.  A
    hardware unit has one Koika register per pseudo-register of its
    function (KIRtoKoika), so an unrolled round function with a thousand
    temporaries becomes a large and slow circuit.  This pass renames the
    pseudo-registers of each hardware function so that registers that are
    never live at the same time share a name.

    The renaming is chosen by an untrusted oracle ([coalesce], implemented
    in OCaml by graph coloring) and checked here, as CompCert does for
    register allocation.  When the check fails the function is left
    unchanged, so the pass never fails.  The check is against *strict*
    liveness: the hardware, like RTL, executes every instruction, dead
    or not, so the arguments of an instruction are always live before it.
    Correctness: [HWCoalesceproof.transf_program_correct], in the CompCertOC
    copy of this file (ursa/theories-oc). *)

Require Import Coqlib Maps Errors AST Op Registers RTL Lattice Kildall Liveness.
Require RTLtyping.

(** ** Registers defined by an instruction *)

Definition idefs (i: instruction) : list reg :=
  match i with
  | Iop _ _ r _ | Iload _ _ _ r _ | Icall _ _ _ r _ => r :: nil
  | Ibuiltin _ _ (BR r) _ => r :: nil
  | _ => nil
  end.

(** (As in RTL's semantics, [regmap_setres], a builtin writes only a
    [BR r] result.) *)

(** ** Strict liveness *)

Definition stransfer (f: function) (pc: node) (after: Regset.t) : Regset.t :=
  match f.(fn_code)!pc with
  | None => Regset.empty
  | Some i => reg_list_live (instr_uses i) (reg_list_dead (idefs i) after)
  end.

(** The dataflow solver, instantiated here (rather than reusing
    [Liveness.DS]) so that its lattice type is visibly [Regset.t] in the
    extracted code. *)
Module SLat := LFSet(Regset).
Module SDS := Backward_Dataflow_Solver(SLat)(NodeSetBackward).

(** [slive f] maps each node to the registers live *after* it. *)
Definition slive (f: function) : option (PMap.t Regset.t) :=
  SDS.fixpoint f.(fn_code) successors_instr (stransfer f).

(** Registers live *before* a node. *)
Definition live_in (f: function) (live: PMap.t Regset.t) (pc: node) : Regset.t :=
  stransfer f pc live!!pc.

(** ** Renaming *)

Section RENAME.

Variable ren: reg -> reg.

Definition ren_ros (ros: reg + ident) : reg + ident :=
  match ros with inl r => inl (ren r) | inr id => inr id end.

Definition rename_instr (i: instruction) : instruction :=
  match i with
  | Inop s => Inop s
  | Iop op args res s => Iop op (map ren args) (ren res) s
  | Iload chunk addr args dst s => Iload chunk addr (map ren args) (ren dst) s
  | Istore chunk addr args src s => Istore chunk addr (map ren args) (ren src) s
  | Icall sg ros args res s => Icall sg (ren_ros ros) (map ren args) (ren res) s
  | Itailcall sg ros args => Itailcall sg (ren_ros ros) (map ren args)
  | Ibuiltin ef args res s =>
      Ibuiltin ef (map (map_builtin_arg ren) args) (map_builtin_res ren res) s
  | Icond cond args ifso ifnot => Icond cond (map ren args) ifso ifnot
  | Ijumptable arg tbl => Ijumptable (ren arg) tbl
  | Ireturn optarg => Ireturn (option_map ren optarg)
  end.

Definition rename_function (f: function) : function :=
  {| fn_sig := f.(fn_sig);
     fn_params := map ren f.(fn_params);
     fn_stacksize := f.(fn_stacksize);
     fn_code := PTree.map1 rename_instr f.(fn_code);
     fn_entrypoint := f.(fn_entrypoint) |}.

End RENAME.

Definition ren_of (mp: PTree.t reg) (r: reg) : reg :=
  match mp!r with Some r' => r' | None => r end.

(** ** The check *)

Section CHECK.

Variable ren: reg -> reg.

(** [r] and [d] may share a name only if they are equal. *)
Definition apart (r d: reg) : bool := Pos.eqb r d || negb (Pos.eqb (ren r) (ren d)).

(** A register defined by an instruction does not share a name with a
    register live after it, nor with another register it defines. *)
Definition check_instr (live: PMap.t Regset.t) (pc: node) (i: instruction) : bool :=
  let ds := idefs i in
  forallb (fun d =>
    Regset.for_all (fun r => apart r d) live!!pc && forallb (fun r => apart r d) ds) ds.

(** At the entry, the parameters (written by the call) do not share a
    name with each other nor with a register live at the entry. *)
Definition check_entry (f: function) (live: PMap.t Regset.t) : bool :=
  forallb (fun p =>
    Regset.for_all (fun r => apart r p) (live_in f live f.(fn_entrypoint))
    && forallb (fun r => apart r p) f.(fn_params)) f.(fn_params).

Definition check (f: function) (live: PMap.t Regset.t) : bool :=
  PTree_Properties.for_all f.(fn_code) (check_instr live) && check_entry f live.

End CHECK.

(** The untrusted oracle: a renaming of the registers of a function,
    given its strict liveness. *)
Parameter coalesce : function -> PMap.t Regset.t -> PTree.t reg.

Definition typechecks (f: function) : bool :=
  match RTLtyping.type_function f with OK _ => true | Error _ => false end.

Definition transf_function (f: function) : function :=
  match slive f with
  | None => f
  | Some live =>
      let ren := ren_of (coalesce f live) in
      let tf := rename_function ren f in
      (* the type check keeps the renamed function acceptable to the
         split (transl_stub type-checks it); it plays no role in the proof *)
      if check ren f live && typechecks tf then tf else f
  end.

Definition transf_fundef (fd: fundef) : fundef :=
  AST.transf_fundef transf_function fd.

(** Only hardware functions are renamed (the others go through CompCert's
    register allocator). *)
Section PROGRAM.

Variable is_hw: ident -> bool.

Definition transf_program (p: program) : res program :=
  transform_partial_program2
    (fun id fd => OK (if is_hw id then transf_fundef fd else fd))
    (fun id v => OK v) p.

End PROGRAM.
