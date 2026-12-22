(** Ursa Major, [-fhw-sched]: renaming of the registers of a hardware
    function, node by node.  The scheduler gives each definition inside a
    straight-line run a register of its own, which removes the false
    dependences between the copies of an unrolled loop.

    An untrusted oracle ([ursa/ocaml/Urssched.ml]) chooses, for each
    node, the names there of the registers of [f] ([names], identity by
    default) and the new name of the register that the node defines.  The
    check uses the strict liveness of [HWCoalesce]: along every edge, the
    names of the registers live at the successor are kept, and a
    definition does not overwrite one of them.  [HWRenameproof] proves
    the result correct for any oracle. *)

Require Import Coqlib Maps Errors AST Registers RTL Kildall Liveness.
Require Import HWCoalesce.

(** For a node: the names of registers before it, and the name given to
    the register it defines ([None]: unchanged). *)
Definition rcert : Type := PTree.t (PTree.t reg * option reg).

Parameter rename : function -> option rcert.

Section RENAME.

Variable ct: rcert.

Definition names (pc: node) (r: reg) : reg :=
  match ct!pc with
  | Some (m, _) => match m!r with Some r' => r' | None => r end
  | None => r
  end.

Definition newname (pc: node) (r: reg) : reg :=
  match ct!pc with Some (_, Some r') => r' | _ => r end.

Definition ren2 (u d: reg -> reg) (i: instruction) : instruction :=
  match i with
  | Inop s => Inop s
  | Iop op args res s => Iop op (map u args) (d res) s
  | Iload ch a args dst s => Iload ch a (map u args) (d dst) s
  | Istore ch a args src s => Istore ch a (map u args) (u src) s
  | Icall sg ros args res s => Icall sg (ren_ros u ros) (map u args) (d res) s
  | Itailcall sg ros args => Itailcall sg (ren_ros u ros) (map u args)
  | Ibuiltin ef args res s => Ibuiltin ef (map (map_builtin_arg u) args) (map_builtin_res d res) s
  | Icond c args s1 s2 => Icond c (map u args) s1 s2
  | Ijumptable r tbl => Ijumptable (u r) tbl
  | Ireturn or => Ireturn (option_map u or)
  end.

Definition ren_node (pc: node) (i: instruction) : instruction :=
  ren2 (names pc) (newname pc) i.

Definition renamed (f: function) : function :=
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize) (PTree.map ren_node f.(fn_code)) f.(fn_entrypoint).

(** The edge from [pc], which defines [ds], to [s]. *)
Definition check_edge (f: function) (live: PMap.t Regset.t) (pc: node) (ds: list reg) (s: node) : bool :=
  Regset.for_all (fun r =>
    if in_dec peq r ds then Pos.eqb (names s r) (newname pc r)
    else Pos.eqb (names s r) (names pc r) &&
         forallb (fun d => negb (Pos.eqb (names pc r) (newname pc d))) ds)
    (live_in f live s).

Definition check_rename (f: function) (live: PMap.t Regset.t) : bool :=
  PTree_Properties.for_all f.(fn_code)
    (fun pc i => forallb (check_edge f live pc (idefs i)) (successors_instr i)) &&
  Regset.for_all (fun r => Pos.eqb (names f.(fn_entrypoint) r) r) (live_in f live f.(fn_entrypoint)).

End RENAME.

Definition transf_function (f: function) : function :=
  match rename f, slive f with
  | Some ct, Some live =>
      let tf := renamed ct f in
      if check_rename ct f live && typechecks tf then tf else f
  | _, _ => f
  end.

Definition transf_fundef (fd: fundef) : fundef := AST.transf_fundef transf_function fd.

Definition transf_program (is_hw: ident -> bool) (p: program) : res program :=
  transform_partial_program2
    (fun id fd => OK (if is_hw id then transf_fundef fd else fd))
    (fun id v => OK v) p.
