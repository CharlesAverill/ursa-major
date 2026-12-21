(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  The heterogeneous compilation pipeline.                            *)
(*                                                                     *)
(*  Identical to CompCert's [Compiler.transf_c_program] except that,   *)
(*  after the RTL optimizations (tail calls, inlining, constant        *)
(*  propagation, CSE, dead code), every function marked               *)
(*  [__attribute__((hardware))] is                                     *)
(*    - translated to a KIR hardware unit ([RTLtoKIR]), and            *)
(*    - replaced in the software program by its driver stub ([HWStub]).*)
(*  The software program then continues through CompCert's back end.   *)
(*                                                                     *)
(*  CompCert's own [Compiler.v] (and its correctness proof) is left    *)
(*  untouched.                                                         *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import Maps.
Require Import Integers.
Require Import Errors.
Require Import AST.
Require Import Linking.
Require Import Compopts.
Require Csyntax Clight Csharpminor Cminor CminorSel RTL LTL Linear Mach Asm.
Require SimplExpr SimplLocals Cshmgen Cminorgen Selection RTLgen.
Require Tailcall Inlining Renumber Constprop CSE Deadcode Unusedglob.
Require Allocation Tunneling Linearize CleanupLabels Debugvar Stacking Asmgen.
Require Import Compiler.
Require Import KIR RTLtoKIR HWStub.
Require HWAddr HWCoalesce HWFast HWSched HWInline HWUnroll.

Local Open Scope string_scope.
Local Open Scope error_monad_scope.

(** Which functions are hardware functions.  Realized at extraction by
    a lookup in the table filled by the C front end (attribute
    [hardware]). *)
Parameter is_hardware_function : ident -> bool.

Definition split_def (d: ident * globdef RTL.fundef unit)
  : res ((ident * globdef RTL.fundef unit) * list (kdesign * RTL.function)) :=
  match d with
  | (id, Gfun (Internal f)) =>
      if is_hardware_function id then
        let kd := transl_function id f in
        match transl_stub id f kd.(kd_upcalls) with
        | OK stub => OK ((id, Gfun (Internal stub)), (kd, f) :: nil)
        | Error msg => Error (MSG "hardware function " :: CTX id :: MSG ": " :: msg)
        end
      else OK (d, nil)
  | _ => OK (d, nil)
  end.

(** The MMIO functions must already be declared in the program (the C
    front end adds the declarations), so that the program keeps the same
    global symbols across the split. *)
Definition mmio_declared (p: RTL.program) (k: mmio_kind) : bool :=
  let check id name sg :=
    match PTree.get id (prog_defmap p) with
    | Some (Gfun (External (EF_external name' sg'))) =>
        String.eqb name name' && (if signature_eq sg sg' then true else false)
    | _ => false
    end in
  check (mmio_read_ident k) (mmio_read_name k) (mmio_read_sig k) &&
  check (mmio_write_ident k) (mmio_write_name k) (mmio_write_sig k).

Definition mmio_decls_ok (p: RTL.program) : bool :=
  List.forallb (mmio_declared p) all_mmio_kinds.

(** Unit numbers travel as 32-bit integers: they must be distinct modulo
    2^32 (and differ from the MMIO functions' own identifiers). *)
Fixpoint uids_distinct (l: list ident) : bool :=
  match l with
  | nil => true
  | id :: l' =>
      List.forallb (fun id' => negb (Int.eq (Int.repr (unit_id_of id)) (Int.repr (unit_id_of id')))) l'
      && uids_distinct l'
  end.

Definition ursa_split (p: RTL.program) : res (RTL.program * list (kdesign * RTL.function)) :=
  do l <- mmap split_def p.(prog_defs);
  let designs := List.concat (List.map snd l) in
  let defs := List.map fst l in
  match designs with
  | nil => OK (p, nil)
  | _ =>
      if negb (mmio_decls_ok p) then
        Error (msg "hardware functions: the MMIO functions are not declared")
      else if negb (uids_distinct (List.map (fun d => kd_name (fst d)) designs)) then
        Error (msg "hardware functions: unit numbers collide")
      else
        OK ({| prog_defs := defs; prog_public := p.(prog_public); prog_main := p.(prog_main) |},
            designs)
  end.

Definition transf_rtl_opt (f: RTL.program) : res RTL.program :=
   OK f
   @@ print (print_RTL 0)
   @@ total_if Compopts.optim_tailcalls (time "Tail calls" Tailcall.transf_program)
   @@ print (print_RTL 1)
  @@@ time "Inlining" Inlining.transf_program
   @@ print (print_RTL 2)
   @@ time "Renumbering" Renumber.transf_program
   @@ print (print_RTL 3)
   @@ total_if Compopts.optim_constprop (time "Constant propagation" Constprop.transf_program)
   @@ print (print_RTL 4)
   @@ total_if Compopts.optim_constprop (time "Renumbering" Renumber.transf_program)
   @@ print (print_RTL 5)
  @@@ partial_if Compopts.optim_CSE (time "CSE" CSE.transf_program)
   @@ print (print_RTL 6)
  @@@ partial_if Compopts.optim_redundancy (time "Redundancy elimination" Deadcode.transf_program).

Definition transf_rtl_backend (f: RTL.program) : res Asm.program :=
   OK f
   @@ print (print_RTL 7)
  @@@ time "Unused globals" Unusedglob.transform_program
   @@ print (print_RTL 8)
  @@@ time "Register allocation" Allocation.transf_program
   @@ print print_LTL
   @@ time "Branch tunneling" Tunneling.tunnel_program
  @@@ time "CFG linearization" Linearize.transf_program
   @@ time "Label cleanup" CleanupLabels.transf_program
  @@@ partial_if Compopts.debug (time "Debugging info for local variables" Debugvar.transf_program)
  @@@ time "Mach generation" Stacking.transf_program
   @@ print print_Mach
  @@@ time "Asm generation" Asmgen.transf_program.

Definition transf_rtl_program_hw (p: RTL.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p1 <- transf_rtl_opt p;
  do p1a <- time "Hardware address hoisting" (HWAddr.transf_program is_hardware_function) p1;
  do p1' <- time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p1a;
  do (p2, designs) <- ursa_split p1';
  do asm <- transf_rtl_backend p2;
  OK (asm, designs).

Definition transf_c_program_hw (p: Csyntax.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p1 <- SimplExpr.transl_program p;
  let p1' := print print_Clight p1 in
  do p2 <- SimplLocals.transf_program p1';
  do p3 <- Cshmgen.transl_program p2;
  do p4 <- Cminorgen.transl_program p3;
  let p4' := print print_Cminor p4 in
  do p5 <- Selection.sel_program p4';
  do p6 <- RTLgen.transl_program p5;
  transf_rtl_program_hw p6.

(** * Fast hardware units (ccomp -fhw-fast; proved without memory ports,
    FPU ports, narrowing and the RTL oracles: UrsaFastEnd.ursa_fast_correct)

    The same pipeline with the translation of HWFast (chaining, memory
    port) in place of RTLtoKIR.  [ursa_correct] covers
    [transf_c_program_hw] only; the driver calls this one when asked. *)

Section FAST.

Variable opts: HWFast.options.

Definition split_def_fast (d: ident * globdef RTL.fundef unit)
  : res ((ident * globdef RTL.fundef unit) * list (kdesign * RTL.function)) :=
  match d with
  | (id, Gfun (Internal f)) =>
      if is_hardware_function id then
        let kd := HWFast.transl_function opts id f in
        if negb (HWFast.fast_check opts f) then
          Error (MSG "hardware function " :: CTX id :: MSG ": incomplete fast unit (internal error)" :: nil) else
        match transl_stub_pro id f kd (fst (HWFast.prologue_of f)) with
        | OK stub => OK ((id, Gfun (Internal stub)), (kd, f) :: nil)
        | Error msg => Error (MSG "hardware function " :: CTX id :: MSG ": " :: msg)
        end
      else OK (d, nil)
  | _ => OK (d, nil)
  end.

Definition ursa_split_fast (p: RTL.program) : res (RTL.program * list (kdesign * RTL.function)) :=
  do l <- mmap split_def_fast p.(prog_defs);
  let designs := List.concat (List.map snd l) in
  let defs := List.map fst l in
  match designs with
  | nil => OK (p, nil)
  | _ =>
      if negb (mmio_decls_ok p) then
        Error (msg "hardware functions: the MMIO functions are not declared")
      else if negb (uids_distinct (List.map (fun d => kd_name (fst d)) designs)) then
        Error (msg "hardware functions: unit numbers collide")
      else
        OK ({| prog_defs := defs; prog_public := p.(prog_public); prog_main := p.(prog_main) |},
            designs)
  end.

Definition transf_rtl_program_hw_fast (p: RTL.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p0 <- (if HWFast.o_hwinline opts
            then time "Hardware inlining" (HWInline.transf_program is_hardware_function) p
            else OK p);
  (* the unverified RTL passes of hardware functions, when asked for *)
  let p0u := if HWFast.o_rtlopt opts
             then time "Hardware unrolling" (HWUnroll.transf_program is_hardware_function) p0
             else p0 in
  do p1 <- transf_rtl_opt p0u;
  do p1a <- time "Hardware address hoisting"
              (HWAddr.transf_program_gen (HWFast.o_memport opts) is_hardware_function) p1;
  let p1s := if HWFast.o_rtlopt opts
             then time "Hardware scheduling" (HWSched.transf_program is_hardware_function) p1a
             else p1a in
  do p1' <- time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p1s;
  do (p2, designs) <- time "Hardware translation" ursa_split_fast p1';
  do asm <- transf_rtl_backend p2;
  OK (asm, designs).

Definition transf_c_program_hw_fast (p: Csyntax.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p1 <- SimplExpr.transl_program p;
  let p1' := print print_Clight p1 in
  do p2 <- SimplLocals.transf_program p1';
  do p3 <- Cshmgen.transl_program p2;
  do p4 <- Cminorgen.transl_program p3;
  let p4' := print print_Cminor p4 in
  do p5 <- Selection.sel_program p4';
  do p6 <- RTLgen.transl_program p5;
  transf_rtl_program_hw_fast p6.

End FAST.
