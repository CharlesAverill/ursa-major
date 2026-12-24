(** Operations, conditions and addressing modes preserve the memory
    relations (x86).  Used by cklr/RTLrel.v. *)

Require Import Coqlib Mapsrel.
Require Import AST Integers Valuesrel Eventsrel CKLR LanguageInterface.
Require Import Op Registersrel.

Global Instance eval_addressing32_rel R w:
  Monotonic
    (@eval_addressing32)
    (Genv.match_stbls (mi R w) ++>
     Val.inject (mi R w) ++> - ==>
     Val.inject_list (mi R w) ++>
     option_le (Val.inject (mi R w))).
Proof.
  unfold eval_addressing32. rauto.
Qed.

Global Instance eval_addressing64_rel R w:
  Monotonic
    (@eval_addressing64)
    (Genv.match_stbls (mi R w) ++>
     Val.inject (mi R w) ++> - ==>
     Val.inject_list (mi R w) ++>
     option_le (Val.inject (mi R w))).
Proof.
  unfold eval_addressing64. rauto.
Qed.

Global Instance eval_addressing_rel R w:
  Monotonic
    (@eval_addressing)
    (Genv.match_stbls (mi R w) ++>
     Val.inject (mi R w) ++> - ==>
     Val.inject_list (mi R w) ++>
     option_le (Val.inject (mi R w))).
Proof.
  unfold eval_addressing. rauto.
Qed.

Global Instance eval_condition_rel R w:
  Monotonic
    (@eval_condition)
    (- ==> Val.inject_list (mi R w) ++> match_mem R w ++> option_le eq).
Proof.
  unfold eval_condition.
  repeat rstep; congruence.
Qed.

Global Instance maxf_rel f:
  Monotonic (@maxf) (Val.inject f ++> Val.inject f ++> Val.inject f).
Proof.
  unfold maxf.
  rauto.
Qed.

Global Instance minf_rel f:
  Monotonic (@minf) (Val.inject f ++> Val.inject f ++> Val.inject f).
Proof.
  unfold minf.
  rauto.
Qed.

Global Instance eval_operation_rel R w:
  Monotonic
    (@eval_operation)
    (Genv.match_stbls (mi R w) ++>
     Val.inject (mi R w) ++> - ==>
     Val.inject_list (mi R w) ++> match_mem R w ++>
     option_le (Val.inject (mi R w))).
Proof.
  intros ge1 ge2 Hge sp1 sp2 Hsp op vl1 vl2 Hvl m1 m2 Hm.
  unfold eval_operation. destruct op; try rauto.
Qed.
