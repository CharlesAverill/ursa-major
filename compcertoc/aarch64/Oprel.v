(** Operations, conditions and addressing modes preserve the memory
    relations (AArch64).  Used by cklr/RTLrel.v. *)

Require Import Coqlib Mapsrel.
Require Import AST Integers Valuesrel Eventsrel CKLR LanguageInterface.
Require Import Op Registersrel.

Global Instance zero_ext_l_rel f:
  Monotonic Val.zero_ext_l (- ==> Val.inject f ++> Val.inject f).
Proof. unfold Val.zero_ext_l. rauto. Qed.

Global Instance sign_ext_l_rel f:
  Monotonic Val.sign_ext_l (- ==> Val.inject f ++> Val.inject f).
Proof. unfold Val.sign_ext_l. rauto. Qed.

Global Instance eval_shift_rel f:
  Monotonic eval_shift (- ==> Val.inject f ++> - ==> Val.inject f).
Proof. unfold eval_shift. rauto. Qed.

Global Instance eval_shiftl_rel f:
  Monotonic eval_shiftl (- ==> Val.inject f ++> - ==> Val.inject f).
Proof. unfold eval_shiftl. rauto. Qed.

Global Instance eval_extend_rel f:
  Monotonic eval_extend (- ==> Val.inject f ++> - ==> Val.inject f).
Proof. unfold eval_extend. rauto. Qed.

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
