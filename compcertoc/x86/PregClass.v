(** The kinds of registers of x86: what calling conventions between Mach and
    assembly say of each. *)

Require Import Machregs Asm.

(** The stack pointer, the return address, and the result of [main]: names
    that theories about any CPU can use. *)

Notation preg_sp := (IR RSP) (only parsing).
Notation preg_ra := (RA) (only parsing).
Notation preg_int_res := (IR RAX) (only parsing).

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

Definition preg_classify r :=
  match r with
    | PC => prc_pc
    | SP => prc_sp
    | RA => prc_ra
    | RAX => prc_preg_of AX
    | RBX => prc_preg_of BX
    | RCX => prc_preg_of CX
    | RDX => prc_preg_of DX
    | RSI => prc_preg_of SI
    | RDI => prc_preg_of DI
    | RBP => prc_preg_of BP
    | R8 => prc_preg_of Machregs.R8
    | R9 => prc_preg_of Machregs.R9
    | R10 => prc_preg_of Machregs.R10
    | R11 => prc_preg_of Machregs.R11
    | R12 => prc_preg_of Machregs.R12
    | R13 => prc_preg_of Machregs.R13
    | R14 => prc_preg_of Machregs.R14
    | R15 => prc_preg_of Machregs.R15
    | XMM0 => prc_preg_of X0
    | XMM1 => prc_preg_of X1
    | XMM2 => prc_preg_of X2
    | XMM3 => prc_preg_of X3
    | XMM4 => prc_preg_of X4
    | XMM5 => prc_preg_of X5
    | XMM6 => prc_preg_of X6
    | XMM7 => prc_preg_of X7
    | XMM8 => prc_preg_of X8
    | XMM9 => prc_preg_of X9
    | XMM10 => prc_preg_of X10
    | XMM11 => prc_preg_of X11
    | XMM12 => prc_preg_of X12
    | XMM13 => prc_preg_of X13
    | XMM14 => prc_preg_of X14
    | XMM15 => prc_preg_of X15
    | ST0 => prc_preg_of FP0
    | CR _ => prc_other
  end.

Lemma preg_classify_preg m:
  preg_classify (preg_of m) = prc_preg_of m.
Proof.
  destruct m; auto.
Qed.

Lemma preg_classify_cases r:
  preg_classify_spec (preg_classify r) r.
Proof.
  destruct r as [ | [ ] | [ ] | | | ]; constructor.
Qed.
