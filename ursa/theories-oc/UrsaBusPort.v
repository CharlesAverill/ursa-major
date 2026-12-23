(** * Ursa Major: the bus port of a unit

    The CPU reads and writes a unit's registers.  In the theorems this is
    an operation on the register file ([KoikaUnit.kget], [kput]).  Here it
    is hardware: [bus_design d] is the unit [d] with a register port, as a
    design of the same language, so that it is compiled by the same
    compiler, down to Kôika's verified netlists.

    Two words come from outside in each clock cycle, like the answers of
    the adapter: control bits, and the data to write.
    - If a write is asked for, the register with that index is written,
      and the unit's rule does not run.
    - Otherwise, if the clock is enabled, the unit's rule runs.
    - Otherwise nothing changes.
    - In each case, an extra register latches the value of the register
      whose index is on the read side.  A read of [status] says BUSY from
      the moment the CPU has given a command.

    [bus_cycle]: that is what a clock cycle does to the registers. *)

From Stdlib Require Finite.
Require Import Coqlib List.
Require Import KIR KIRwf UrsaUnit.
Require KoikaUnit.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The design *)

Definition bus_ctl : Z := 512.
Definition bus_dat : Z := 513.
Definition zero64 : kexpr := KEconst 64 0.
Definition ctlE : kexpr := KEext bus_ctl zero64 zero64.
Definition datE : kexpr := KEext bus_dat zero64 zero64.
Definition ceE : kexpr := KEunop (KSlice 0 1) ctlE.     (* clock enable *)
Definition weE : kexpr := KEunop (KSlice 1 1) ctlE.     (* write enable *)
Definition widxE : kexpr := KEunop (KSlice 2 31) ctlE.  (* the register to write *)
Definition ridxE : kexpr := KEunop (KSlice 33 31) ctlE. (* the register to read *)

(** The registers that can be written, and read. *)
(** Which pseudo-registers are on the port.  Each costs a multiplexer and
    wires from the port, so a design has only those that the CPU uses. *)
Definition on_port (d: kdesign) (p: positive) : bool := existsb (Pos.eqb p) (kd_port d).

(** The CPU can reach register [r]. *)
Definition reach (d: kdesign) (r: kreg) : bool := match r with KRpseudo p => on_port d p | _ => true end.

Definition pregs (d: kdesign) : list kreg := map KRpseudo (nodup Pos.eq_dec (filter (on_port d) (kd_regs d))).
Definition wregs (d: kdesign) : list kreg := KRcmd :: KRpc :: pregs d.
Definition rregs (d: kdesign) : list kreg := KRcmd :: KRstatus :: KRpc :: KRret :: pregs d.

Definition is_idx (e: kexpr) (r: kreg) : kexpr := KEbinop KEq e (KEconst 31 (kreg_index r)).

Definition wport (l: list kreg) : kaction :=
  fold_right (fun r a => KAseq (KAif (is_idx widxE r) (KAwrite r datE) KAskip) a) KAskip l.

Definition rvalE (r: kreg) : kexpr :=
  match r with
  | KRstatus => KEmux (KEread KRcmd) (KEconst 64 st_busy) (KEunop (KZExt 64) (KEread KRstatus))
  | _ => KEunop (KZExt 64) (KEread r)
  end.

(** The register with index [ridx]: a decision tree on the bits of the
    index, from bit [k].  It has one two-way multiplexer per register.
    (A disjunction of all the registers, each masked by the comparison of
    its index, does not route on an FPGA when there are many.)  If no
    register has the index, it gives any of them. *)
Definition idx_bit (k: nat) (r: kreg) : bool := Z.testbit (kreg_index r) (Z.of_nat k).

Fixpoint rtree (n k: nat) (l: list kreg) : kexpr :=
  match l with
  | nil => zero64
  | r :: nil => rvalE r
  | r :: _ =>
      match n with
      | O => rvalE r
      | S n' =>
          match filter (idx_bit k) l, filter (fun r => negb (idx_bit k r)) l with
          | nil, l0 => rtree n' (S k) l0
          | l1, nil => rtree n' (S k) l1
          | l1, l0 => KEmux (KEunop (KSlice k 1) ridxE) (rtree n' (S k) l1) (rtree n' (S k) l0)
          end
      end
  end.

Definition rport (l: list kreg) : kexpr := rtree 31 0 l.

Definition rdreg (d: kdesign) : positive := Pos.succ (fold_right Pos.max xH (kd_regs d)).

Definition bus_rule (d: kdesign) : kaction :=
  KAseq (KAif weE (wport (wregs d)) (KAif ceE (kd_rule d) KAskip))
        (KAwrite (KRpseudo (rdreg d)) (rport (rregs d))).

Definition bus_design (d: kdesign) : kdesign :=
  {| kd_name := kd_name d; kd_pc_width := kd_pc_width d; kd_regs := kd_regs d ++ [rdreg d];
     kd_entry := kd_entry d; kd_rule := bus_rule d; kd_upcalls := kd_upcalls d; kd_stores := kd_stores d; kd_port := kd_port d |}.

(** ** What it does *)

Lemma mask_mask w x: mask w (mask w x) = mask w x.
Proof. unfold mask. apply Zmod_mod. Qed.

Lemma mask_id w x: 0 <= x < two_power_nat w -> mask w x = x.
Proof. intros. apply Z.mod_small; auto. Qed.

Lemma mask_0 w: mask w 0 = 0.
Proof. apply Zmod_0_l. Qed.

Lemma bool_val_test (b: bool) {A} (x y: A): (if Z.eqb (snd (bool_val b)) 0 then x else y) = if b then y else x.
Proof. destruct b; reflexivity. Qed.

Section CYCLE.

Variable d: kdesign.
Notation W := (kreg_width d).
Variable st: kstate.

(** The words on the bus in this cycle. *)
Definition ctl : Z := mask 64 (st (KRext bus_ctl 0 0)).
Definition dat : Z := mask 64 (st (KRext bus_dat 0 0)).
Definition ce : Z := mask 1 (Z.shiftr ctl 0).
Definition we : Z := mask 1 (Z.shiftr ctl 1).
Definition widx : Z := mask 31 (Z.shiftr ctl 2).
Definition ridx : Z := mask 31 (Z.shiftr ctl 33).

Definition small (r: kreg) : Prop := 0 <= kreg_index r < two_power_nat 31.

Lemma eval_idx e i r: small r -> eval_kexpr W st e = (31%nat, i) ->
  eval_kexpr W st (is_idx e r) = bool_val (Z.eqb i (kreg_index r)).
Proof. intros S E. unfold is_idx. cbn [eval_kexpr]. rewrite E. cbn [eval_binop]. rewrite mask_id by exact S. reflexivity. Qed.

Lemma eval_widx: eval_kexpr W st widxE = (31%nat, widx).
Proof. reflexivity. Qed.
Lemma eval_ridx: eval_kexpr W st ridxE = (31%nat, ridx).
Proof. reflexivity. Qed.
Lemma eval_dat: eval_kexpr W st datE = (64%nat, dat).
Proof. reflexivity. Qed.

Lemma index_inj r1 r2: small r1 -> small r2 -> kreg_index r1 = kreg_index r2 -> r1 = r2.
Proof.
  unfold small. intros S1 S2 E. destruct r1, r2; cbn [kreg_index] in *; try reflexivity; try lia. f_equal. lia.
Qed.

(** The write port writes the register with index [widx], if any. *)
Lemma wport_exec l: NoDup l -> (forall r, In r l -> small r) ->
  forall w s, (forall r, In r l -> ~ In r w) ->
  exists w', exec_kaction W st w s (wport l) =
    Some (w', fun r => if in_dec kreg_eq r l then if Z.eqb widx (kreg_index r) then mask (W r) dat else s r else s r)
    /\ (forall r, In r w' -> In r w \/ In r l).
Proof.
  induction l as [|r l IH]; intros ND SM w s FR; cbn [wport fold_right exec_kaction].
  - exists w. split; auto.
  - inv ND. rewrite (eval_idx _ _ _ (SM r (or_introl eq_refl)) eval_widx), bool_val_test.
    destruct (Z.eqb_spec widx (kreg_index r)) as [E|NE].
    + cbn [exec_kaction]. destruct (in_dec kreg_eq r w) as [I|_]; [destruct (FR r (or_introl eq_refl) I)|].
      rewrite eval_dat. cbn [snd].
      destruct (IH H2 (fun x I => SM x (or_intror I)) (r :: w)
                  (fun r' => if kreg_eq r' r then mask (W r) dat else s r')) as (w' & X & I).
      { intros x IX [<-|IW]; [contradiction | exact (FR x (or_intror IX) IW)]. }
      exists w'. split; [|intros x IX; destruct (I x IX) as [[<-|]|]; cbn; auto].
      fold (wport l). rewrite X. do 2 f_equal. apply Axioms.functional_extensionality. intros x.
      destruct (kreg_eq x r) as [->|NX].
      * destruct (in_dec kreg_eq r l); [contradiction|].
        destruct (in_dec kreg_eq r (r :: l)) as [_|N]; [|destruct N; left; auto]. rewrite E, Z.eqb_refl. reflexivity.
      * destruct (in_dec kreg_eq x l), (in_dec kreg_eq x (r :: l)) as [Y|Y]; try reflexivity.
        -- destruct Y; right; auto.
        -- destruct Y; [congruence|contradiction].
    + cbn [exec_kaction]. destruct (IH H2 (fun x I => SM x (or_intror I)) w s) as (w' & X & I).
      { intros x IX. exact (FR x (or_intror IX)). }
      exists w'. split; [|intros x IX; destruct (I x IX); cbn; auto].
      fold (wport l). rewrite X. do 2 f_equal. apply Axioms.functional_extensionality. intros x.
      destruct (in_dec kreg_eq x l), (in_dec kreg_eq x (r :: l)) as [Y|Y]; try reflexivity.
      * destruct Y; right; auto.
      * destruct Y as [<-|]; [|contradiction]. destruct (Z.eqb_spec widx (kreg_index r)); [contradiction | reflexivity].
Qed.

(** The read port gives the value of the register with index [ridx]. *)
Definition rval (r: kreg) : Z :=
  match r with
  | KRstatus => if Z.eqb (st KRcmd) 0 then mask 64 (st KRstatus) else st_busy
  | _ => mask 64 (st r)
  end.

Lemma eval_rval r: eval_kexpr W st (rvalE r) = (64%nat, rval r).
Proof. destruct r; try reflexivity. cbn. destruct (Z.eqb (st KRcmd) 0); reflexivity. Qed.

Lemma rval_mask r: mask 64 (rval r) = rval r.
Proof. destruct r; cbn; try apply mask_mask. destruct (Z.eqb (st KRcmd) 0); [apply mask_mask | reflexivity]. Qed.

Lemma eval_bit k: (k < 31)%nat ->
  Z.eqb (snd (eval_kexpr W st (KEunop (KSlice k 1) ridxE))) 0 = negb (Z.testbit ridx (Z.of_nat k)).
Proof.
  intros K. cbn [eval_kexpr]. rewrite eval_ridx. cbn [eval_unop snd]. unfold mask. change (two_power_nat 1) with 2.
  rewrite <- Z.bit0_mod, Z.shiftr_spec, Z.add_0_l by lia. destruct (Z.testbit ridx (Z.of_nat k)); reflexivity.
Qed.

Lemma ridx_small: 0 <= ridx < two_power_nat 31.
Proof. unfold ridx, mask. apply Z.mod_pos_bound. reflexivity. Qed.

(** All the bits of two indices agree if the low 31 do. *)
Lemma bits_same x: 0 <= x < two_power_nat 31 ->
  (forall j, (j < 31)%nat -> Z.testbit x (Z.of_nat j) = Z.testbit ridx (Z.of_nat j)) -> x = ridx.
Proof.
  intros X A. pose proof ridx_small as R. rewrite two_power_nat_equiv in *. change (Z.of_nat 31) with 31 in *.
  apply Z.bits_inj'. intros n N. destruct (Z_lt_le_dec n 31) as [L|L].
  - specialize (A (Z.to_nat n) ltac:(lia)). rewrite Z2Nat.id in A by lia. exact A.
  - rewrite <- (Z.mod_small x (2 ^ 31)), <- (Z.mod_small ridx (2 ^ 31)) by lia. rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma rtree_eval r: small r -> ridx = kreg_index r ->
  forall n k l, (n + k = 31)%nat -> (forall x, In x l -> small x) -> In r l ->
  (forall x, In x l -> forall j, (j < k)%nat -> idx_bit j x = Z.testbit ridx (Z.of_nat j)) ->
  eval_kexpr W st (rtree n k l) = (64%nat, rval r).
Proof.
  intros SR E. induction n as [|n IH]; intros k l NK SM IN AG.
  - destruct l as [|x l]; [contradiction|].
    assert (x = r).
    { apply index_inj; [apply SM; left; auto | auto |]. rewrite <- E. apply bits_same; [apply SM; left; auto|].
      intros j J. apply AG; [left; auto | lia]. }
    subst x. cbn [rtree]. destruct l; apply eval_rval.
  - destruct l as [|x l]; [contradiction|]. destruct l as [|y l].
    { destruct IN as [->|[]]. apply eval_rval. }
    set (l0 := x :: y :: l) in *. cbn [rtree]. unfold l0 at 1.
    fold l0.
    assert (G: forall (b: bool) (f: kreg -> bool), (forall x, f x = true <-> idx_bit k x = b) -> Z.testbit ridx (Z.of_nat k) = b ->
              In r (filter f l0) /\ eval_kexpr W st (rtree n (S k) (filter f l0)) = (64%nat, rval r)).
    { intros b f F B. assert (I: In r (filter f l0)).
      { apply filter_In. split; [exact IN|]. apply F. unfold idx_bit. rewrite <- E. exact B. }
      split; [exact I|]. apply IH; [lia | | exact I |].
      - intros z IZ. apply filter_In in IZ. apply SM. tauto.
      - intros z IZ j J. apply filter_In in IZ. destruct IZ as [IZ FZ]. destruct (Nat.eq_dec j k) as [->|].
        + rewrite B. apply F. exact FZ.
        + apply AG; [exact IZ | lia]. }
    pose proof (eval_bit k ltac:(lia)) as EB.
    destruct (Z.testbit ridx (Z.of_nat k)) eqn:B.
    + destruct (G true (idx_bit k) (fun z => conj (fun H => H) (fun H => H)) eq_refl) as [I EV].
      destruct (filter (idx_bit k) l0) as [|a la]; [contradiction|].
      destruct (filter (fun r => negb (idx_bit k r)) l0) as [|b lb]; [exact EV|].
      cbn [eval_kexpr] in *. rewrite EB. exact EV.
    + destruct (G false (fun r => negb (idx_bit k r))) as [I EV];
        [intros z; destruct (idx_bit k z); cbn; split; congruence | reflexivity |].
      destruct (filter (fun r => negb (idx_bit k r)) l0) as [|b lb]; [contradiction|].
      destruct (filter (idx_bit k) l0) as [|a la]; [exact EV|].
      cbn [eval_kexpr] in *. rewrite EB. exact EV.
Qed.

Lemma rport_eval l r: (forall r, In r l -> small r) -> In r l -> ridx = kreg_index r ->
  eval_kexpr W st (rport l) = (64%nat, rval r).
Proof. intros SM IN E. apply (rtree_eval r (SM r IN) E 31 0 l); auto. intros; lia. Qed.

(** A rule writes registers of the unit only. *)
Lemma exec_writes a: forall w s w' s',
  wf_kaction W (kd_mapped d) a = true -> exec_kaction W st w s a = Some (w', s') ->
  forall r, In r w' -> In r w \/ kd_mapped d r = true.
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; intros w s w' s' WF X r0 IN; cbn in WF, X.
  - inv X. auto.
  - destruct (in_dec kreg_eq r w); inv X. apply andb_prop in WF. destruct WF. destruct IN as [<-|]; auto.
  - apply andb_prop in WF. destruct WF as [W1 W2].
    destruct (exec_kaction W st w s a1) as [[w1 s1]|] eqn:X1; [|discriminate].
    destruct (IH2 _ _ _ _ W2 X r0 IN); auto. eapply IH1; eauto.
  - apply andb_prop in WF. destruct WF as [WF W2]. apply andb_prop in WF. destruct WF as [_ W1].
    destruct (Z.eqb _ 0); eauto.
Qed.

(** ** The cycle *)

Lemma rdreg_fresh p: In p (kd_regs d) -> (p < rdreg d)%positive.
Proof.
  unfold rdreg. induction (kd_regs d) as [|q l IH]; intros IN; [contradiction|]. cbn. destruct IN as [->|IN]; [lia|].
  specialize (IH IN). lia.
Qed.

Lemma rdreg_unmapped: kd_mapped d (KRpseudo (rdreg d)) = false.
Proof.
  cbn. destruct (existsb _ _) eqn:E; auto. apply existsb_exists in E. destruct E as (p & IN & EQ).
  apply Pos.eqb_eq in EQ. subst p. pose proof (rdreg_fresh _ IN). lia.
Qed.

Hypothesis WF: kd_wf d = true.
Hypothesis SMALL: forall p, In p (kd_regs d) -> small (KRpseudo p).

Lemma pregs_in r: In r (pregs d) <-> exists p, r = KRpseudo p /\ In p (kd_regs d) /\ on_port d p = true.
Proof.
  unfold pregs. rewrite in_map_iff. split; intros (p & A & B); exists p; [apply nodup_In, filter_In in B | rewrite nodup_In, filter_In]; auto.
Qed.

Lemma pregs_nodup: NoDup (pregs d).
Proof.
  unfold pregs. apply Finite.Injective_map_NoDup; [intros a b E; congruence | apply NoDup_nodup].
Qed.

Lemma ctl_small r: match r with KRcmd | KRstatus | KRpc | KRret => small r | _ => True end.
Proof. destruct r; auto; unfold small; cbn; split; try lia; reflexivity. Qed.

Lemma wregs_ok: NoDup (wregs d) /\ (forall r, In r (wregs d) -> small r).
Proof.
  split.
  - unfold wregs. repeat constructor; cbn; try rewrite pregs_in; try apply pregs_nodup;
      intuition (try discriminate);
      match goal with H: exists _, _ /\ _ |- _ => destruct H as (p & E & _); discriminate end.
  - intros r [<-|[<-|IN]]; [exact (ctl_small KRcmd) | exact (ctl_small KRpc) |].
    apply pregs_in in IN. destruct IN as (p & -> & IN & _). auto.
Qed.

Lemma rregs_ok: NoDup (rregs d) /\ (forall r, In r (rregs d) -> small r).
Proof.
  split.
  - unfold rregs. repeat constructor; cbn; try rewrite pregs_in; try apply pregs_nodup;
      intuition (try discriminate);
      match goal with H: exists _, _ /\ _ |- _ => destruct H as (p & E & _); discriminate end.
  - intros r [<-|[<-|[<-|[<-|IN]]]];
      [exact (ctl_small KRcmd) | exact (ctl_small KRstatus) | exact (ctl_small KRpc) | exact (ctl_small KRret) |].
    apply pregs_in in IN. destruct IN as (p & -> & IN & _). auto.
Qed.

Lemma mapped_rregs r: kd_mapped d r = true -> reach d r = true -> In r (rregs d).
Proof.
  intros M A. unfold rregs. destruct r; cbn; auto; [|discriminate].
  do 4 right. apply pregs_in. apply existsb_exists in M. destruct M as (p & IN & E). apply Pos.eqb_eq in E. subst. eauto.
Qed.

(** What a bus write does ([UrsaUnit.kwrite]) to the registers that the
    unit has. *)
Lemma mapped_small r: kd_mapped d r = true -> small r.
Proof.
  intros M. destruct r; try discriminate; try exact (ctl_small KRcmd); try exact (ctl_small KRstatus); try exact (ctl_small KRpc); try exact (ctl_small KRret).
  apply SMALL. apply existsb_exists in M. destruct M as (p & IN & E). apply Pos.eqb_eq in E. subst. exact IN.
Qed.

Lemma wregs_kwrite r idx z: kd_mapped d r = true -> (idx = kreg_index r -> reach d r = true) ->
  (if in_dec kreg_eq r (wregs d) then if Z.eqb idx (kreg_index r) then mask (W r) z else st r else st r) =
  kwrite W st idx z r.
Proof.
  intros M A. rewrite KoikaUnit.kwrite_idx.
  assert (SM: small r) by (apply mapped_small; auto).
  destruct (in_dec kreg_eq r (wregs d)) as [IN|NI].
  - destruct (Z.eqb_spec idx (kreg_index r)) as [->|NE].
    + assert (X: KoikaUnit.kreg_of_widx (kreg_index r) = Some r).
      { destruct IN as [<-|[<-|IN]]; [reflexivity | reflexivity |]. apply pregs_in in IN. destruct IN as (p & -> & _ & _).
        unfold KoikaUnit.kreg_of_widx, KoikaUnit.kreg_of_idx. cbn [kreg_index].
        repeat match goal with |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b); [lia|] end.
        destruct (Z_lt_dec 16 (16 + Zpos p)); [|lia]. do 2 f_equal. lia. }
      rewrite X. unfold kset. destruct (kreg_eq r r); [reflexivity|congruence].
    + destruct (KoikaUnit.kreg_of_widx idx) as [r'|] eqn:X; [|reflexivity]. unfold kset.
      destruct (kreg_eq r r') as [<-|]; [|reflexivity]. exfalso. apply NE.
      unfold KoikaUnit.kreg_of_widx, KoikaUnit.kreg_of_idx in X.
      repeat match type of X with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end;
        try destruct (Z_lt_dec 16 idx); inv X; cbn [kreg_index]; auto; lia.
  - destruct (KoikaUnit.kreg_of_widx idx) as [r'|] eqn:X; [|reflexivity]. unfold kset.
    destruct (kreg_eq r r') as [<-|]; [|reflexivity]. exfalso. apply NI.
    assert (IX: idx = kreg_index r).
    { unfold KoikaUnit.kreg_of_widx, KoikaUnit.kreg_of_idx in X.
      repeat match type of X with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end;
        try destruct (Z_lt_dec 16 idx); inv X; cbn [kreg_index]; auto; lia. }
    specialize (A IX). unfold wregs.
    destruct r; cbn in M |- *; auto; try discriminate.
    + unfold KoikaUnit.kreg_of_widx, KoikaUnit.kreg_of_idx in X.
      repeat match type of X with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end; try destruct (Z_lt_dec 16 idx); inv X.
    + unfold KoikaUnit.kreg_of_widx, KoikaUnit.kreg_of_idx in X.
      repeat match type of X with context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b) end; try destruct (Z_lt_dec 16 idx); inv X.
    + do 2 right. apply pregs_in. apply existsb_exists in M. destruct M as (p & IN & E). apply Pos.eqb_eq in E. subst. eauto.
Qed.

Theorem bus_cycle:
  (* a write is to a register on the port, or to none *)
  (we <> 0 -> forall r, kd_mapped d r = true -> widx = kreg_index r -> reach d r = true) ->
  (we = 0 -> ce <> 0 -> kcycle W (kd_rule d) st <> None) ->
  exists st', kcycle (kreg_width (bus_design d)) (kd_rule (bus_design d)) st = Some st' /\
    (forall r, kd_mapped d r = true ->
       st' r = if Z.eqb we 0 then if Z.eqb ce 0 then st r
                                  else match kcycle W (kd_rule d) st with Some s => s r | None => st r end
               else kwrite W st widx dat r) /\
    (forall r, kd_mapped d r = true -> reach d r = true -> ridx = kreg_index r -> st' (KRpseudo (rdreg d)) = rval r).
Proof.
  intros WOK OK. unfold kcycle in *. change (kreg_width (bus_design d)) with W. cbn [kd_rule bus_design].
  assert (X: exists w1 s1, exec_kaction W st nil st (KAif weE (wport (wregs d)) (KAif ceE (kd_rule d) KAskip)) = Some (w1, s1) /\
    ~ In (KRpseudo (rdreg d)) w1 /\
    (forall r, kd_mapped d r = true ->
       s1 r = if Z.eqb we 0 then if Z.eqb ce 0 then st r
                                 else match match exec_kaction W st nil st (kd_rule d) with Some (_, s) => Some s | None => None end with
                                      | Some s => s r | None => st r end
              else kwrite W st widx dat r)).
  { pose proof rdreg_unmapped as UM. cbn [exec_kaction].
    change (snd (eval_kexpr W st weE)) with we. change (snd (eval_kexpr W st ceE)) with ce.
    destruct (Z.eqb_spec we 0) as [E|NE].
    - destruct (Z.eqb_spec ce 0) as [E2|NE2].
      + exists nil, st. auto.
      + destruct (exec_kaction W st nil st (kd_rule d)) as [[w1 s1]|] eqn:R; [|destruct (OK E NE2); reflexivity].
        exists w1, s1. split; [reflexivity|]. split; auto. intros IN.
        destruct (exec_writes _ _ _ _ _ WF R _ IN) as [[]|M]. congruence.
    - destruct wregs_ok as [ND SM]. destruct (wport_exec _ ND SM nil st) as (w1 & R & I); [auto|].
      eexists w1, _. split; [exact R|]. split.
      + intros IN. destruct (I _ IN) as [[]|[C|[C|C]]]; try discriminate.
        apply pregs_in in C. destruct C as (p & E & IP & _). inv E. pose proof (rdreg_fresh _ IP). lia.
      + intros r M. cbv beta. apply wregs_kwrite; [exact M | exact (WOK NE r M)]. }
  destruct X as (w1 & s1 & X & NI & S1). unfold bus_rule.
  change (exec_kaction W st nil st (KAseq (KAif weE (wport (wregs d)) (KAif ceE (kd_rule d) KAskip))
            (KAwrite (KRpseudo (rdreg d)) (rport (rregs d)))))
    with (match exec_kaction W st nil st (KAif weE (wport (wregs d)) (KAif ceE (kd_rule d) KAskip)) with
          | Some (w1, s1) => exec_kaction W st w1 s1 (KAwrite (KRpseudo (rdreg d)) (rport (rregs d)))
          | None => None end).
  rewrite X. cbn [exec_kaction]. destruct (in_dec kreg_eq (KRpseudo (rdreg d)) w1); [contradiction|].
  eexists. split; [reflexivity|]. split.
  - intros r M. cbv beta. destruct (kreg_eq r (KRpseudo (rdreg d))) as [->|]; [rewrite rdreg_unmapped in M; discriminate|]. auto.
  - intros r M A E. cbv beta. destruct (kreg_eq (KRpseudo (rdreg d)) (KRpseudo (rdreg d))) as [_|]; [|congruence].
    destruct rregs_ok as [ND SM]. rewrite (rport_eval (rregs d) r SM (mapped_rregs r M A) E). apply rval_mask.
Qed.

End CYCLE.
