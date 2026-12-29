(** * Ursa Major: asking for the loads ahead, as a design

    A circuit between a wrapper and the memory's bus.  The wrapper makes the
    loads of a clock cycle one after another; this circuit knows them all, asks
    for the next ones while the memory still works on the first, and gives the
    wrapper its answers one at a time.  For the wrapper it is a memory's bus. *)

From Koika Require Import Environments.
Require Import Coqlib AST.
Require Import KIR KIRwf KIRtoKoika KoikaUnit KoikaPackage UrsaBusPort.
Require Import UrsaWrapper UrsaWrapperCircuit.
Import ListNotations.
Local Open Scope Z_scope.

(** The registers.  [H_ak]: the loads before this one have been asked for, or
    are not made; [H_cnt]: the words that the memory has taken and the wrapper has not
    asked for yet. *)
Notation H_arv := 0%nat.  Notation H_addr := 1%nat.  Notation H_size := 2%nat.
Notation H_sec := 3%nat.  Notation H_ak := 4%nat.    Notation H_cnt := 5%nat.
(** The wrapper's signals: arvalid, rready, the control word of the unit's port; the memory's: arready, rvalid; the CPU's awvalid. *)
Notation J_arvalid := 100000.  Notation J_rready := 100001.  Notation J_ctl := 100002.
Notation J_arready := 100003.  Notation J_rvalid := 100004.  Notation J_awvalid := 100005.

Section AHEAD.
Variable codes: list Z.

Definition h_arv : kexpr := rdb H_arv.
Definition h_ak : kexpr := cut 0 16 (rd H_ak).
Definition h_cnt : kexpr := cut 0 32 (rd H_cnt).
Definition h_idle : kexpr := isE 16 h_ak 0.
Definition h_none : kexpr := isE 32 h_cnt 0.
Definition h_ask (k: nat) : kexpr := andE (KEbinop KNe (inp (I_req k)) (cst 64 0)) (notE (KEbinop (KGt false) h_ak (cst 16 (Z.of_nat k)))).
Fixpoint h_first (f: nat -> Z -> kexpr) (k: nat) (l: list Z) : kexpr :=
  match l with nil => cst 64 0 | c :: nil => f k c | c :: l => KEmux (h_ask k) (f k c) (h_first f (S k) l) end.
Definition h_some : kexpr := fold_right (fun k e => orE (h_ask k) e) (cst 1 0) (seq 0 (length codes)).
Definition h_two : kexpr := KEbinop (KGt false) (KEbinop KPlus (cat (cst 1 0) (cut 0 3 (rd H_addr))) (cut 0 4 (rd H_size))) (cst 4 8).
Definition h_word : kexpr := KEbinop KPlus (cat (cut 3 61 (rd H_addr)) (cst 3 0)) (KEmux (rdb H_sec) (cst 64 8) (cst 64 0)).

Definition h_take : kexpr := andE h_arv (inb J_arready).
Definition h_ready : kexpr := orE (notE h_none) h_take.            (* the wrapper's word has been asked for *)
Definition h_given : kexpr := andE (inb J_arvalid) h_ready.
Definition h_more : kexpr := andE h_take (andE h_two (notE (rdb H_sec))).
Definition h_load : kexpr := orE (andE h_take (notE h_more)) (andE (inb J_rready) (andE h_idle (notE h_arv))).

Definition ahead_regs : kaction := acts [
  KAif h_load
    (acts [set H_arv h_some; wr1 H_addr (h_first (fun k _ => inp (I_req k)) 0 codes); wr1 H_size (h_first (fun _ c => cst 64 (c - 256)) 0 codes); set H_sec off;
           wr1 H_ak (h_first (fun k _ => cst 64 (Z.of_nat (S k))) 0 codes)])
    (acts [set H_sec (orE (rdb H_sec) h_more); wr1 H_ak (KEmux (inb J_ctl) (cst 64 0) (rd H_ak))]);
  wr1 H_cnt (zx (KEbinop KMinus (KEbinop KPlus h_cnt (cut 0 32 (zx h_take))) (cut 0 32 (zx h_given)))) ].

Definition ahead_outs : list kexpr := [
  h_word; zx h_arv;                                       (* 0, 1: m_araddr, m_arvalid *)
  zx (andE (inb J_rready) (notE (inb J_arvalid)));        (* 2: m_rready *)
  zx h_ready;                                             (* 3: arready of the wrapper *)
  zx (andE (inb J_rvalid) (notE (inb J_arvalid)));        (* 4: rvalid of the wrapper *)
  zx (andE (inb J_awvalid) h_idle) ].                     (* 5: awvalid of the wrapper *)

Definition ahead_design : kdesign :=
  {| kd_name := xH; kd_pc_width := 1; kd_entry := xH;
     kd_regs := map (fun n => Pos.of_succ_nat n) ([H_arv; H_addr; H_size; H_sec; H_ak; H_cnt] ++ map R_out (seq 0 6));
     kd_rule := KAseq ahead_regs (loads (fun j => outA (R_out j) (O_ j) (nth j ahead_outs (cst 64 0))) 6);
     kd_upcalls := nil; kd_stores := nil; kd_port := nil |}.

End AHEAD.

Definition ahead_package (name: String.string) codes := let d := ahead_design codes in
  match wrule d with Some b => Some (kpackage_of name d b) | None => None end.
Definition ahead_ok codes : bool := kd_wf (ahead_design codes) && match once (kd_rule (ahead_design codes)) with Some _ => true | None => false end.
