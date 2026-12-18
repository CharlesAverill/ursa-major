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

Definition ursa_split (p: RTL.program) : res (RTL.program * list (kdesign * RTL.function)) :=
  do l <- mmap split_def p.(prog_defs);
  let designs := List.concat (List.map snd l) in
  let defs := List.map fst l in
  let defs' := match designs with nil => defs | _ => List.app mmio_decls defs end in
  OK ({| prog_defs := defs'; prog_public := p.(prog_public); prog_main := p.(prog_main) |},
      designs).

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
  do (p2, designs) <- ursa_split p1;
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
