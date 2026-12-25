(** The kinds of registers of RISC-V: what calling conventions between Mach and
    assembly say of each. *)

Require Import Machregs Asm.

(** The stack pointer, the return address, and the result of [main]: names
    that theories about any CPU can use. *)

Notation preg_sp := (IR X2) (only parsing).
Notation preg_ra := (IR X1) (only parsing).
Notation preg_int_res := (IR X10) (only parsing).

Inductive preg_class :=
  | prc_pc
  | prc_sp
  | prc_ra 
  | prc_preg_of (r : mreg)
  | prc_other.

Inductive preg_classify_spec : preg_class -> preg -> Prop :=
  | prc_pc_spec : preg_classify_spec prc_pc PC
  | prc_sp_spec : preg_classify_spec prc_sp SP
  | prc_ra_spec : preg_classify_spec prc_ra RA
  | prc_preg_spec m : preg_classify_spec (prc_preg_of m) (preg_of m)
  | prc_other_spec r : preg_classify_spec prc_other r.

Definition preg_classify (r: preg) :=
  match r with
    | PC => prc_pc
    | IR X2 => prc_sp
    | IR X1 => prc_ra
    | IR X5 => prc_preg_of R5
    | IR X6 => prc_preg_of R6
    | IR X7 => prc_preg_of R7
    | IR X8 => prc_preg_of R8
    | IR X9 => prc_preg_of R9
    | IR X10 => prc_preg_of R10
    | IR X11 => prc_preg_of R11
    | IR X12 => prc_preg_of R12
    | IR X13 => prc_preg_of R13
    | IR X14 => prc_preg_of R14
    | IR X15 => prc_preg_of R15
    | IR X16 => prc_preg_of R16
    | IR X17 => prc_preg_of R17
    | IR X18 => prc_preg_of R18
    | IR X19 => prc_preg_of R19
    | IR X20 => prc_preg_of R20
    | IR X21 => prc_preg_of R21
    | IR X22 => prc_preg_of R22
    | IR X23 => prc_preg_of R23
    | IR X24 => prc_preg_of R24
    | IR X25 => prc_preg_of R25
    | IR X26 => prc_preg_of R26
    | IR X27 => prc_preg_of R27
    | IR X28 => prc_preg_of R28
    | IR X29 => prc_preg_of R29
    | IR X30 => prc_preg_of R30
    | FR F0 => prc_preg_of Machregs.F0
    | FR F1 => prc_preg_of Machregs.F1
    | FR F2 => prc_preg_of Machregs.F2
    | FR F3 => prc_preg_of Machregs.F3
    | FR F4 => prc_preg_of Machregs.F4
    | FR F5 => prc_preg_of Machregs.F5
    | FR F6 => prc_preg_of Machregs.F6
    | FR F7 => prc_preg_of Machregs.F7
    | FR F8 => prc_preg_of Machregs.F8
    | FR F9 => prc_preg_of Machregs.F9
    | FR F10 => prc_preg_of Machregs.F10
    | FR F11 => prc_preg_of Machregs.F11
    | FR F12 => prc_preg_of Machregs.F12
    | FR F13 => prc_preg_of Machregs.F13
    | FR F14 => prc_preg_of Machregs.F14
    | FR F15 => prc_preg_of Machregs.F15
    | FR F16 => prc_preg_of Machregs.F16
    | FR F17 => prc_preg_of Machregs.F17
    | FR F18 => prc_preg_of Machregs.F18
    | FR F19 => prc_preg_of Machregs.F19
    | FR F20 => prc_preg_of Machregs.F20
    | FR F21 => prc_preg_of Machregs.F21
    | FR F22 => prc_preg_of Machregs.F22
    | FR F23 => prc_preg_of Machregs.F23
    | FR F24 => prc_preg_of Machregs.F24
    | FR F25 => prc_preg_of Machregs.F25
    | FR F26 => prc_preg_of Machregs.F26
    | FR F27 => prc_preg_of Machregs.F27
    | FR F28 => prc_preg_of Machregs.F28
    | FR F29 => prc_preg_of Machregs.F29
    | FR F30 => prc_preg_of Machregs.F30
    | FR F31 => prc_preg_of Machregs.F31
    | IR X3 | IR X4 | IR X31 => prc_other
  end.

Lemma preg_classify_preg m:
  preg_classify (preg_of m) = prc_preg_of m.
Proof.
  destruct m; auto.
Qed.

Lemma preg_classify_cases r:
  preg_classify_spec (preg_classify r) r.
Proof.
  destruct r as [ [ ] | [ ] | ]; constructor.
Qed.
