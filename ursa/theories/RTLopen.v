(** * RTL as an open component (CompCertO style)

    [RTLo.semantics p : semantics li_c li_c]. A component is activated by
    a C-level query (function pointer, signature, arguments, memory) with
    a symbol table [se]; its global environment is [genv_of se p]
    (OpenGenv.v). Calls to external functions ([EF_external]) are not
    executed: they are the component's outgoing queries. Builtins and
    runtime helpers keep CompCert's [external_call] semantics, as in
    CompCertO. *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Events.
Require Import Globalenvs.
Require Import Op.
Require Import Registers.
Require Import RTL.
Require Import LanguageInterface.
Require Import OpenSmallstep.
Require Import OpenGenv.

Definition erase_globdef {F V: Type} (g: globdef F V) : globdef unit unit :=
  match g with
  | Gfun _ => Gfun tt
  | Gvar v => Gvar {| gvar_info := tt; gvar_init := gvar_init v;
                      gvar_readonly := gvar_readonly v; gvar_volatile := gvar_volatile v |}
  end.

Definition erase_program {F V: Type} (p: AST.program F V) : AST.program unit unit :=
  {| prog_defs := List.map (fun '(id, g) => (id, erase_globdef g)) (prog_defs p);
     prog_public := prog_public p;
     prog_main := prog_main p |}.

Module RTLo.

Definition external_call_state (s: RTL.state) : Prop :=
  exists stk name sg args m,
    s = Callstate stk (External (EF_external name sg)) args m.

Inductive step (g: RTL.genv) : RTL.state -> trace -> RTL.state -> Prop :=
  | step_intro s t s':
      RTL.step g s t s' ->
      ~ external_call_state s ->
      step g s t s'.

Section WITH_GENV.

Variable ge: RTL.genv.

Inductive initial_state: c_query -> RTL.state -> Prop :=
  | initial_state_intro vf f vargs m:
      Genv.find_funct ge vf = Some (Internal f) ->
      initial_state (cq vf (fn_sig f) vargs m) (Callstate nil (Internal f) vargs m).

Inductive at_external: RTL.state -> c_query -> Prop :=
  | at_external_intro stk b name sg vargs m:
      Genv.find_funct_ptr ge b = Some (External (EF_external name sg)) ->
      at_external (Callstate stk (External (EF_external name sg)) vargs m)
                  (cq (Vptr b Ptrofs.zero) sg vargs m).

Inductive after_external: RTL.state -> c_reply -> RTL.state -> Prop :=
  | after_external_intro stk fd vargs m vres m':
      after_external (Callstate stk fd vargs m) (cr vres m') (Returnstate stk vres m').

Inductive final_state: RTL.state -> c_reply -> Prop :=
  | final_state_intro r m:
      final_state (Returnstate nil r m) (cr r m).

Definition valid_query (q: c_query) : bool :=
  match Genv.find_funct ge (cq_vf q) with
  | Some (Internal _) => true
  | _ => false
  end.

End WITH_GENV.

Definition semantics (p: RTL.program) : OpenSmallstep.semantics li_c li_c :=
  {| skel := erase_program p;
     state := RTL.state;
     activate se :=
       let ge := genv_of se p in
       {| genvtype := RTL.genv;
          OpenSmallstep.step := step;
          OpenSmallstep.valid_query := valid_query ge;
          OpenSmallstep.initial_state := initial_state ge;
          OpenSmallstep.at_external := at_external ge;
          OpenSmallstep.after_external := after_external;
          OpenSmallstep.final_state := final_state;
          globalenv := ge |} |}.

End RTLo.
