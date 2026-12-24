(** The kinds of registers of AArch64: what calling conventions between Mach and
    assembly say of each. *)

Require Import Machregs Asm.

(** The stack pointer, the return address, and the result of [main]: names
    that theories about any CPU can use. *)

Notation preg_sp := (SP) (only parsing).
Notation preg_ra := (IR X30) (only parsing).
Notation preg_int_res := (IR X0) (only parsing).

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
    | SP => prc_sp
    | IR X30 => prc_ra
    | IR X0 => prc_preg_of R0
    | IR X1 => prc_preg_of R1
    | IR X2 => prc_preg_of R2
    | IR X3 => prc_preg_of R3
    | IR X4 => prc_preg_of R4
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
    | IR X17 => prc_preg_of R17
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
    | FR D0 => prc_preg_of F0
    | FR D1 => prc_preg_of F1
    | FR D2 => prc_preg_of F2
    | FR D3 => prc_preg_of F3
    | FR D4 => prc_preg_of F4
    | FR D5 => prc_preg_of F5
    | FR D6 => prc_preg_of F6
    | FR D7 => prc_preg_of F7
    | FR D8 => prc_preg_of F8
    | FR D9 => prc_preg_of F9
    | FR D10 => prc_preg_of F10
    | FR D11 => prc_preg_of F11
    | FR D12 => prc_preg_of F12
    | FR D13 => prc_preg_of F13
    | FR D14 => prc_preg_of F14
    | FR D15 => prc_preg_of F15
    | FR D16 => prc_preg_of F16
    | FR D17 => prc_preg_of F17
    | FR D18 => prc_preg_of F18
    | FR D19 => prc_preg_of F19
    | FR D20 => prc_preg_of F20
    | FR D21 => prc_preg_of F21
    | FR D22 => prc_preg_of F22
    | FR D23 => prc_preg_of F23
    | FR D24 => prc_preg_of F24
    | FR D25 => prc_preg_of F25
    | FR D26 => prc_preg_of F26
    | FR D27 => prc_preg_of F27
    | FR D28 => prc_preg_of F28
    | FR D29 => prc_preg_of F29
    | FR D30 => prc_preg_of F30
    | FR D31 => prc_preg_of F31
    | IR X16 | IR X18 | CR _ => prc_other
  end.

Lemma preg_classify_preg m:
  preg_classify (preg_of m) = prc_preg_of m.
Proof.
  destruct m; auto.
Qed.

Lemma preg_classify_cases r:
  preg_classify_spec (preg_classify r) r.
Proof.
  destruct r as [ [ ] | [ ] | | | ]; constructor.
Qed.
