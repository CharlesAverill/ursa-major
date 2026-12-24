(** * Ursa Major: constant time, the checker

    What an observer of a unit sees of a clock cycle does not depend on
    secrets.  No pass of the compiler is involved: this is checked of the
    design that ursa-hwgen gets ([ct_check]), with a certificate that
    nobody has to trust.

    - A register is public if two runs agree on it, secret otherwise.
    - The certificate has a [point] for each state of the machine that the
      runs can reach: the values of [cmd], [status], [pc], and the
      registers that are public there.  (Registers are reused, so this
      differs from state to state.)
    - At each point the rule is evaluated on abstract values ([aeval],
      [aexec]); the operands of all requests must be public, and each
      outcome must be covered by a point.

    Here: one cycle of KIR ([point_cycle], [point_leak]).  UrsaCTNet has
    the runs of the netlist, and the theorem to read. *)

Require Import Coqlib List Maps.
Require Memdata.
Require Import KIR KIRwf KIRopt KoikaUnit UrsaReqs UrsaUnit.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Abstract values *)

(** Of an expression, in two runs: this value, the same value, anything. *)
Inductive aval : Type := AK (v: kval) | AP | AS.

(** Of a register, at the beginning of a cycle. *)
Inductive rval : Type := RK (z: Z) | RP | RS.

Definition kval_eq (x y: kval) : {x = y} + {x <> y}.
Proof. decide equality; [apply Z.eq_dec | apply Nat.eq_dec]. Defined.

Definition kexpr_eq (x y: kexpr) : {x = y} + {x <> y}.
Proof. decide equality; try apply Z.eq_dec; try apply Nat.eq_dec; try apply kreg_eq;
  decide equality; try apply Nat.eq_dec; apply bool_dec. Defined.

Section RULE.

Variable W: kreg -> nat.
Variable A: kreg -> rval.
Variable P: kexpr -> bool.     (**r the requests whose answers the user says are public *)

(** The answer to a request is secret, if the user does not say that it is
    public.  A multiplexer with a secret condition gives a secret, unless
    both sides are the same constant. *)
Fixpoint aeval (e: kexpr) : aval :=
  match e with
  | KEconst w v => AK (w, mask w v)
  | KEread r => match A r with RK z => AK (W r, z) | RP => AP | RS => AS end
  | KEunop op e1 => match aeval e1 with AK v => AK (eval_unop op v) | a => a end
  | KEbinop op e1 e2 =>
      match aeval e1 with
      | AS => AS
      | AK v1 => match aeval e2 with AK v2 => AK (eval_binop op v1 v2) | a => a end
      | AP => match aeval e2 with AS => AS | _ => AP end
      end
  | KEmux c e1 e2 =>
      match aeval c with
      | AK v => if Z.eqb (snd v) 0 then aeval e2 else aeval e1
      | AP =>
          match aeval e1, aeval e2 with
          | AK v1, AK v2 => if kval_eq v1 v2 then AK v1 else AP
          | AS, _ | _, AS => AS
          | _, _ => AP
          end
      | AS =>
          match aeval e1, aeval e2 with
          | AK v1, AK v2 => if kval_eq v1 v2 then AK v1 else AS
          | _, _ => AS
          end
      end
  | KEext _ e1 e2 => if P e then match aeval e1, aeval e2 with AS, _ | _, AS => AS | _, _ => AP end else AS
  end.

(** What is known on a path: the outcome of a public condition. *)
Definition fact : Type := (kexpr * bool)%type.

(** The same, with a case for each side of a public multiplexer: the next
    [pc] is one of finitely many constants. *)
Fixpoint alts (e: kexpr) : list (list fact * aval) :=
  match e with
  | KEmux c e1 e2 =>
      match aeval c with
      | AK v => if Z.eqb (snd v) 0 then alts e2 else alts e1
      | AP => map (fun x => ((c, true) :: fst x, snd x)) (alts e1) ++ map (fun x => ((c, false) :: fst x, snd x)) (alts e2)
      | AS => (nil, aeval e) :: nil
      end
  | _ => (nil, aeval e) :: nil
  end.

(** Of a register, during a cycle: a constant, what a public expression
    writes, the same value, anything. *)
Inductive cval : Type := CK (z: Z) | CE (e: kexpr) | CP | CS.
Definition cenv := kreg -> cval.

Definition cinit : cenv := fun r => match A r with RK z => CK z | RP => CP | RS => CS end.
Definition cset (C: cenv) (r: kreg) (x: cval) : cenv := fun r' => if kreg_eq r' r then x else C r'.

Definition written_val (r: kreg) (e: kexpr) : cval :=
  match aeval e with AK v => CK (mask (W r) (snd v)) | AP => CE e | AS => CS end.
Definition alt_val (r: kreg) (a: aval) : cval :=
  match a with AK v => CK (mask (W r) (snd v)) | AP => CP | AS => CS end.

(** What a rule can do: the registers it has written, all registers, and
    the public conditions on the way. *)
Record out : Type := mkout { o_w: list kreg; o_c: cenv; o_f: list fact }.
Inductive res : Type := Stuck (r: kreg) | Outs (l: list out).

Definition rapp (x y: res) : res :=
  match x, y with Outs l1, Outs l2 => Outs (l1 ++ l2) | Stuck r, _ => Stuck r | _, Stuck r => Stuck r end.
Fixpoint rbind (l: list out) (f: out -> res) : res :=
  match l with nil => Outs nil | o :: l => rapp (f o) (rbind l f) end.

(** After an [if] whose condition is secret, the runs can have taken
    different sides.  A register that one side writes is public only if
    both write the same constant, or the same public expression (reads
    are of the beginning of the cycle, so it has one value). *)
Definition same_cval (x y: cval) : bool :=
  match x, y with
  | CK a, CK b => Z.eqb a b
  | CE a, CE b => if kexpr_eq a b then true else false
  | _, _ => false
  end.
Definition isin (r: kreg) (w: list kreg) : bool := if in_dec kreg_eq r w then true else false.
Definition merge (w: list kreg) (C: cenv) (o1 o2: out) : out :=
  mkout (o_w o1 ++ o_w o2)
    (fun r => if isin r w then C r
              else if isin r (o_w o1) || isin r (o_w o2)
              then (if same_cval (o_c o1 r) (o_c o2 r) then o_c o1 r else CS)
              else C r)
    (o_f o1 ++ o_f o2).

(** The public conditions have one value in both runs, so if the sides
    test the same one, only the pairs that agree on it are possible. *)
Definition compat (f1 f2: list fact) : bool :=
  forallb (fun x => forallb (fun y => if kexpr_eq (fst x) (fst y) then Bool.eqb (snd x) (snd y) else true) f2) f1.
Definition merges (w: list kreg) (C: cenv) (l1 l2: list out) : list out :=
  flat_map (fun o1 => map (merge w C o1) (filter (fun o2 => compat (o_f o1) (o_f o2)) l2)) l1.

(** Two writes to a register abort a rule: none may be possible. *)
Fixpoint aexec (w: list kreg) (C: cenv) (F: list fact) (a: kaction) : res :=
  match a with
  | KAskip => Outs (mkout w C F :: nil)
  | KAwrite r e =>
      if isin r w then Stuck r
      else if kreg_eq r KRpc then Outs (map (fun x => mkout (r :: w) (cset C r (alt_val r (snd x))) (fst x ++ F)) (alts e))
      else Outs (mkout (r :: w) (cset C r (written_val r e)) F :: nil)
  | KAseq a1 a2 =>
      match aexec w C F a1 with
      | Outs l => rbind l (fun o => aexec (o_w o) (o_c o) (o_f o) a2)
      | Stuck r => Stuck r
      end
  | KAif c a1 a2 =>
      match aeval c with
      | AK v => if Z.eqb (snd v) 0 then aexec w C F a2 else aexec w C F a1
      | AP => rapp (aexec w C ((c, true) :: F) a1) (aexec w C ((c, false) :: F) a2)
      | AS => match aexec w C F a1, aexec w C F a2 with
              | Outs l1, Outs l2 => Outs (merges w C l1 l2)
              | Stuck r, _ | _, Stuck r => Stuck r
              end
      end
  end.

(** *** Soundness *)

Variables s1 s2: kstate.

Definition rrel (r: kreg) : Prop :=
  match A r with RK z => s1 r = z /\ s2 r = z | RP => s1 r = s2 r | RS => True end.
Hypothesis REL: forall r, rrel r.

Notation E1 := (eval_kexpr W s1).
Notation E2 := (eval_kexpr W s2).

Hypothesis ANS: forall f e1 e2, P (KEext f e1 e2) = true -> E1 e1 = E2 e1 -> E1 e2 = E2 e2 -> E1 (KEext f e1 e2) = E2 (KEext f e1 e2).

Definition vrel (a: aval) (x y: kval) : Prop :=
  match a with AK v => x = v /\ y = v | AP => x = y | AS => True end.

Lemma aeval_ok e: vrel (aeval e) (E1 e) (E2 e).
Proof.
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2]; cbn [aeval eval_kexpr].
  - split; reflexivity.
  - specialize (REL r). unfold rrel in REL. destruct (A r); cbn; [destruct REL as [-> ->]; auto | rewrite REL; auto | auto].
  - destruct (aeval e1); cbn in *; [destruct IH1 as [-> ->]; auto | rewrite IH1; auto | auto].
  - destruct (aeval e1); cbn in *; [| |auto]; destruct (aeval e2); cbn in *; auto;
      repeat match goal with H: _ /\ _ |- _ => destruct H end; try split; congruence.
  - destruct (aeval c); cbn in IHc.
    + destruct IHc as [-> ->]. destruct (Z.eqb (snd v) 0); auto.
    + rewrite IHc. destruct (aeval e1), (aeval e2); try exact I; try destruct (kval_eq v v0); cbn in *; subst;
        destruct (Z.eqb (snd (E2 c)) 0); repeat match goal with H: _ /\ _ |- _ => destruct H end; try split; congruence.
    + destruct (aeval e1), (aeval e2); try exact I. destruct (kval_eq v v0); [|exact I]. cbn in *. subst.
      destruct IH1, IH2. destruct (Z.eqb (snd (E1 c)) 0), (Z.eqb (snd (E2 c)) 0); auto.
  - destruct (P (KEext f e1 e2)) eqn:PE; [|exact I]. pose proof (ANS _ _ _ PE) as H. cbn [eval_kexpr] in H.
    destruct (aeval e1); cbn in IH1; [| |exact I]; (destruct (aeval e2); cbn in IH2; [| |exact I]); cbn;
      apply H; repeat match goal with H: _ /\ _ |- _ => destruct H end; congruence.
Qed.

Definition true_fact (x: fact) : Prop :=
  Z.eqb (snd (E1 (fst x))) 0 = negb (snd x) /\ Z.eqb (snd (E2 (fst x))) 0 = negb (snd x).
Definition facts (F: list fact) : Prop := forall x, In x F -> true_fact x.

Lemma facts_cons x F: true_fact x -> facts F -> facts (x :: F).
Proof. intros T H y [<-|I]; auto. Qed.
Lemma facts_app F1 F2: facts F1 -> facts F2 -> facts (F1 ++ F2).
Proof. intros H1 H2 x I. apply in_app_or in I. destruct I; auto. Qed.

Lemma facts_compat F1 F2: facts F1 -> facts F2 -> compat F1 F2 = true.
Proof.
  intros H1 H2. apply forallb_forall. intros [e b] I1. apply forallb_forall. intros [e' b'] I2. cbn [fst snd].
  destruct (kexpr_eq e e') as [<-|]; [|reflexivity]. destruct (H1 _ I1) as [T1 _], (H2 _ I2) as [T2 _]. cbn [fst snd] in *.
  destruct b, b'; auto; cbn in *; congruence.
Qed.

Lemma alts_ok e: exists x, In x (alts e) /\ vrel (snd x) (E1 e) (E2 e) /\ facts (fst x).
Proof.
  assert (NF: facts nil) by (intros x []).
  induction e as [w v|r|op e1 IH1|op e1 IH1 e2 IH2|c IHc e1 IH1 e2 IH2|f e1 IH1 e2 IH2];
    try (eexists; split; [left; reflexivity | split; [apply aeval_ok | exact NF]]).
  cbn [alts]. pose proof (aeval_ok c) as VC. destruct (aeval c) eqn:AC; cbn in VC.
  - cbn [eval_kexpr]. destruct VC as [-> ->]. destruct (Z.eqb (snd v) 0); auto.
  - cbn [eval_kexpr]. rewrite VC. destruct IH1 as (x & I1 & V1 & F1), IH2 as (y & I2 & V2 & F2).
    destruct (Z.eqb (snd (E2 c)) 0) eqn:T.
    + exists ((c, false) :: fst y, snd y). split; [apply in_or_app; right; apply (in_map (fun x => ((c, false) :: fst x, snd x))); auto|].
      split; [exact V2|]. apply facts_cons; [split; cbn; rewrite ?VC; auto | auto].
    + exists ((c, true) :: fst x, snd x). split; [apply in_or_app; left; apply (in_map (fun x => ((c, true) :: fst x, snd x))); auto|].
      split; [exact V1|]. apply facts_cons; [split; cbn; rewrite ?VC; auto | auto].
  - eexists. split; [left; reflexivity | split; [apply (aeval_ok (KEmux c e1 e2)) | exact NF]].
Qed.

(** One run and its registers [t]. *)
Definition half (s: kstate) (C: cenv) (t: kstate) (r: kreg) : Prop :=
  match C r with CK z => t r = z | CE e => t r = mask (W r) (snd (eval_kexpr W s e)) | _ => True end.

Definition crel (C: cenv) (t1 t2: kstate) : Prop :=
  forall r, half s1 C t1 r /\ half s2 C t2 r /\
    match C r with CE e => E1 e = E2 e | CP => t1 r = t2 r | _ => True end.

Lemma crel_public C t1 t2 r: crel C t1 t2 -> C r <> CS -> t1 r = t2 r.
Proof. intros R N. destruct (R r) as (H1 & H2 & H). unfold half in *. destruct (C r); congruence. Qed.

(** The rule does not abort, and does one of the outcomes. *)
Definition does (w: list kreg) (l: list out) (t1 t2: kstate) (x1 x2: option (list kreg * kstate)) : Prop :=
  exists o u1 u2 t1' t2', In o l /\ x1 = Some (u1, t1') /\ x2 = Some (u2, t2') /\
    incl u1 (o_w o) /\ incl u2 (o_w o) /\ incl w (o_w o) /\ crel (o_c o) t1' t2' /\ facts (o_f o) /\
    (forall r, In r w \/ ~ In r (o_w o) -> t1' r = t1 r /\ t2' r = t2 r).

Lemma does_incl w l l' t1 t2 x1 x2: incl l l' -> does w l t1 t2 x1 x2 -> does w l' t1 t2 x1 x2.
Proof. intros I (o & u1 & u2 & a & b & IN & R). exists o, u1, u2, a, b. split; auto. Qed.

Lemma rapp_outs x y l: rapp x y = Outs l -> exists l1 l2, x = Outs l1 /\ y = Outs l2 /\ l = l1 ++ l2.
Proof. destruct x, y; cbn; try discriminate. intros E. injection E as <-. eauto. Qed.

Lemma rbind_in l f l': rbind l f = Outs l' -> forall o, In o l -> exists lo, f o = Outs lo /\ incl lo l'.
Proof.
  revert l'. induction l as [|a l IH]; cbn; intros l' E o IN; [contradiction|].
  apply rapp_outs in E. destruct E as (l1 & l2 & E1 & E2 & ->). destruct IN as [<-|IN].
  - exists l1. split; [auto | apply incl_appl, incl_refl].
  - destruct (IH _ E2 _ IN) as (lo & F & I). exists lo. split; [auto | apply incl_appr; auto].
Qed.

Lemma isin_spec r w: isin r w = true <-> In r w.
Proof. unfold isin. destruct (in_dec kreg_eq r w); split; auto; discriminate. Qed.

Lemma same_cval_eq x y: same_cval x y = true -> x = y /\ (match x with CK _ | CE _ => True | _ => False end).
Proof.
  destruct x, y; try discriminate; cbn; intros E.
  - apply Z.eqb_eq in E. subst; auto.
  - destruct (kexpr_eq e e0); [subst; auto | discriminate].
Qed.

(** Each run took one of the two sides. *)
Lemma merge_ok w C t1 t2 o1 o2 a1 a2 b1 b2 (s1' s2': bool):
  crel C t1 t2 -> crel (o_c o1) a1 a2 -> crel (o_c o2) b1 b2 ->
  (forall r, In r w \/ ~ In r (o_w o1) -> a1 r = t1 r /\ a2 r = t2 r) ->
  (forall r, In r w \/ ~ In r (o_w o2) -> b1 r = t1 r /\ b2 r = t2 r) ->
  let x1 := if s1' then a1 else b1 in let x2 := if s2' then a2 else b2 in
  crel (o_c (merge w C o1 o2)) x1 x2 /\ (forall r, In r w \/ ~ In r (o_w (merge w C o1 o2)) -> x1 r = t1 r /\ x2 r = t2 r).
Proof.
  intros R R1 R2 U1 U2 x1 x2.
  assert (KEEP: forall r, In r w \/ (~ In r (o_w o1) /\ ~ In r (o_w o2)) -> x1 r = t1 r /\ x2 r = t2 r).
  { intros r H. destruct (U1 r) as [P1 P2]; [tauto|]. destruct (U2 r) as [Q1 Q2]; [tauto|]. unfold x1, x2. destruct s1', s2'; auto. }
  split.
  - intros r. assert (OLD: In r w \/ (~ In r (o_w o1) /\ ~ In r (o_w o2)) ->
      half s1 C x1 r /\ half s2 C x2 r /\ match C r with CE e => E1 e = E2 e | CP => x1 r = x2 r | _ => True end).
    { intros H. destruct (KEEP r H) as [K1 K2]. unfold half. rewrite K1, K2. apply R. }
    unfold half. cbn [merge o_c]. destruct (isin r w) eqn:IW; [apply OLD; left; apply isin_spec; auto|].
    destruct (isin r (o_w o1) || isin r (o_w o2)) eqn:EX.
    + destruct (same_cval (o_c o1 r) (o_c o2 r)) eqn:SC; [|auto]. destruct (same_cval_eq _ _ SC) as [Q T].
      destruct (R1 r) as (H1 & H1' & G), (R2 r) as (H2 & H2' & _). unfold half in *. rewrite <- Q in H2, H2'.
      unfold x1, x2. destruct (o_c o1 r); try contradiction; destruct s1', s2'; auto.
    + apply OLD. right. apply orb_false_elim in EX. destruct EX as [X1 X2].
      split; intros X; apply isin_spec in X; congruence.
  - intros r [H|H]; apply KEEP; [auto|]. right. split; intros X; apply H; cbn; apply in_or_app; auto.
Qed.

Lemma crel_set C t1 t2 r x v1 v2: crel C t1 t2 ->
  (match x with CK z => v1 = z /\ v2 = z | CE e => v1 = mask (W r) (snd (E1 e)) /\ v2 = mask (W r) (snd (E2 e)) /\ E1 e = E2 e | CP => v1 = v2 | CS => True end) ->
  crel (cset C r x) (fun r' => if kreg_eq r' r then v1 else t1 r') (fun r' => if kreg_eq r' r then v2 else t2 r').
Proof.
  intros R X r0. unfold half, cset. destruct (kreg_eq r0 r) as [->|N]; [|apply R].
  destruct x; intuition auto.
Qed.

Lemma aexec_ok a: forall w C F l u1 u2 t1 t2, aexec w C F a = Outs l ->
  incl u1 w -> incl u2 w -> crel C t1 t2 -> facts F ->
  does w l t1 t2 (exec_kaction W s1 u1 t1 a) (exec_kaction W s2 u2 t2 a).
Proof.
  induction a as [|r e|a1 IH1 a2 IH2|c a1 IH1 a2 IH2]; cbn [aexec exec_kaction]; intros w C F l u1 u2 t1 t2 X I1 I2 R FA.
  - injection X as <-. exists (mkout w C F), u1, u2, t1, t2. cbn. repeat (split; [solve [auto using incl_refl]|]). auto.
  - destruct (isin r w) eqn:IW; [discriminate|].
    assert (NW: ~ In r w) by (intros H; apply isin_spec in H; congruence).
    destruct (in_dec kreg_eq r u1) as [H|_]; [destruct (NW (I1 _ H))|]. destruct (in_dec kreg_eq r u2) as [H|_]; [destruct (NW (I2 _ H))|].
    assert (UNCH: forall (v: Z) (t: kstate) r0, In r0 w \/ ~ In r0 (r :: w) -> (if kreg_eq r0 r then v else t r0) = t r0).
    { intros v t r0 H. destruct (kreg_eq r0 r) as [->|]; [|auto]. destruct H as [H|H]; [contradiction | destruct H; left; auto]. }
    assert (GO: forall x F', facts F' -> In (mkout (r :: w) (cset C r x) F') l ->
      match x with CK z => mask (W r) (snd (E1 e)) = z /\ mask (W r) (snd (E2 e)) = z
        | CE e' => mask (W r) (snd (E1 e)) = mask (W r) (snd (E1 e')) /\ mask (W r) (snd (E2 e)) = mask (W r) (snd (E2 e')) /\ E1 e' = E2 e'
        | CP => mask (W r) (snd (E1 e)) = mask (W r) (snd (E2 e)) | CS => True end ->
      does w l t1 t2 (Some (r :: u1, fun r' => if kreg_eq r' r then mask (W r) (snd (E1 e)) else t1 r'))
                     (Some (r :: u2, fun r' => if kreg_eq r' r then mask (W r) (snd (E2 e)) else t2 r'))).
    { intros x F' FA' IN V. do 5 eexists. split; [exact IN|]. split; [reflexivity|]. split; [reflexivity|]. cbn [o_w o_c o_f].
      split; [intros z [->|H]; [left | right]; auto|]. split; [intros z [->|H]; [left | right]; auto|].
      split; [apply incl_tl, incl_refl|]. split; [apply crel_set; auto|]. split; [exact FA'|]. intros r0 H. split; apply UNCH; auto. }
    destruct (kreg_eq r KRpc).
    + injection X as <-. destruct (alts_ok e) as ([g a] & IN & V & G). cbn [fst snd] in *.
      apply (GO (alt_val r a) (g ++ F)); [apply facts_app; auto | apply (in_map (fun x => mkout (r :: w) (cset C r (alt_val r (snd x))) (fst x ++ F)) _ _ IN)|].
      destruct a; cbn in *; [destruct V as [-> ->]; auto | rewrite V; auto | auto].
    + injection X as <-. apply (GO (written_val r e) F FA); [left; reflexivity|]. unfold written_val. pose proof (aeval_ok e) as V.
      destruct (aeval e); cbn in *; [destruct V as [-> ->]; auto | auto | auto].
  - destruct (aexec w C F a1) as [|l1] eqn:X1; [discriminate|].
    destruct (IH1 _ _ _ _ u1 u2 t1 t2 X1 I1 I2 R FA) as (o & v1 & v2 & m1 & m2 & IN & -> & -> & J1 & J2 & J & R' & FA' & U).
    destruct (rbind_in _ _ _ X o IN) as (lo & X2 & SUB). cbn beta in X2.
    destruct (IH2 _ _ _ _ v1 v2 m1 m2 X2 J1 J2 R' FA') as (o' & x1 & x2 & n1 & n2 & IN' & E & E' & K1 & K2 & K & R'' & FA'' & U').
    exists o', x1, x2, n1, n2. repeat (split; [solve [auto | eapply incl_tran; eauto]|]).
    intros r H. destruct (U' r) as [V1 V2]; [destruct H; [left; auto | right; auto]|]. rewrite V1, V2. apply U.
    destruct H; [left; auto | right; auto].
  - pose proof (aeval_ok c) as VC. destruct (aeval c); cbn in VC.
    + destruct VC as [-> ->]. destruct (Z.eqb (snd v) 0); eauto.
    + apply rapp_outs in X. destruct X as (l1 & l2 & X1 & X2 & ->).
      assert (T: forall b, Z.eqb (snd (E2 c)) 0 = negb b -> facts ((c, b) :: F)).
      { intros b T. apply facts_cons; [split; cbn [fst snd]; rewrite ?VC; exact T | exact FA]. }
      rewrite VC. destruct (Z.eqb (snd (E2 c)) 0) eqn:TC.
      * eapply does_incl; [apply incl_appr, incl_refl|]. eapply IH2; eauto.
      * eapply does_incl; [apply incl_appl, incl_refl|]. eapply IH1; eauto.
    + destruct (aexec w C F a1) as [|l1] eqn:X1; [discriminate|]. destruct (aexec w C F a2) as [|l2] eqn:X2; [discriminate|]. injection X as <-.
      destruct (IH1 _ _ _ _ u1 u2 t1 t2 X1 I1 I2 R FA) as (o1 & v1 & v2 & m1 & m2 & IN1 & F1 & F2 & J1 & J2 & J & R1 & FA1 & U1).
      destruct (IH2 _ _ _ _ u1 u2 t1 t2 X2 I1 I2 R FA) as (o2 & x1 & x2 & n1 & n2 & IN2 & G1 & G2 & K1 & K2 & K & R2 & FA2 & U2).
      assert (IN: In (merge w C o1 o2) (merges w C l1 l2)).
      { apply in_flat_map. exists o1. split; [auto|]. apply in_map. apply filter_In. split; [auto | apply facts_compat; auto]. }
      assert (S1: incl (o_w o1) (o_w (merge w C o1 o2))) by (cbn; apply incl_appl, incl_refl).
      assert (S2: incl (o_w o2) (o_w (merge w C o1 o2))) by (cbn; apply incl_appr, incl_refl).
      destruct (merge_ok w C t1 t2 o1 o2 m1 m2 n1 n2 (negb (Z.eqb (snd (E1 c)) 0)) (negb (Z.eqb (snd (E2 c)) 0)) R R1 R2 U1 U2) as [RR UU].
      destruct (Z.eqb (snd (E1 c)) 0), (Z.eqb (snd (E2 c)) 0); cbn [negb] in RR, UU;
        do 5 eexists; (split; [exact IN|]); (split; [eassumption|]); (split; [eassumption|]);
        (split; [eapply incl_tran; eauto|]); (split; [eapply incl_tran; eauto|]); (split; [eapply incl_tran; [exact J | exact S1]|]);
        (split; [exact RR|]); (split; [apply facts_app; auto | exact UU]).
Qed.

End RULE.

(** ** The certificate *)

Record point : Type := mkpoint {
  p_cmd: Z; p_status: Z;
  p_pc: option Z;              (**r [None]: some value, the same in both runs *)
  p_ret: bool;                 (**r is [ret] public? *)
  p_regs: PTree.t unit         (**r the public pseudo-registers *)
}.

Definition at_point (p: point) : kreg -> rval := fun r =>
  match r with
  | KRcmd => RK (p_cmd p)
  | KRstatus => RK (p_status p)
  | KRpc => match p_pc p with Some n => RK n | None => RP end
  | KRret => if p_ret p then RP else RS
  | KRpseudo x => match PTree.get x (p_regs p) with Some _ => RP | None => RS end
  | KRext _ _ _ => RS
  end.

(** Two states at the same point. *)
Definition prel (p: point) (s1 s2: kstate) : Prop := forall r, rrel (at_point p) s1 s2 r.

(** ** What the CPU does for a unit

    A unit that stops with status UPCALL has an instruction that the CPU
    executes: the stub (HWStub) reads its operands from the unit's
    registers, executes it, writes its results back, and resumes the unit
    at a successor.  Around a call it also keeps the registers that are
    live after it, since the call can use the unit again. *)

Inductive ukind : Type := Uop | Uload | Ustore | Ucond | Ucall | Ubuiltin.

Record service : Type := mkservice {
  u_kind: ukind;
  u_ops: list positive;        (**r operands; of a store, those of its address *)
  u_data: list positive;       (**r the data of a store *)
  u_saves: list positive;      (**r kept around a call, and written back *)
  u_defs: list positive;       (**r results *)
  u_succs: list positive;      (**r where the unit can go on *)
  u_result: bool;              (**r the user says: the results are public *)
  u_release: bool              (**r the user says: the operands are public here *)
}.

(** The services of a unit's upcalls, whether a call may keep secrets, and
    the loads of public data (a length, a pointer).  The last is an
    assumption on what is in memory: the theorems ask that these requests
    get the same answers in both runs ([UrsaCTNet.same_loads]). *)
Record policy : Type := mkpolicy {
  y_svcs: list (positive * service);
  y_keep: bool;
  y_loads: list (Z * kexpr)    (**r the user says: the answer to this request, made at this node, is public *)
}.

(** *** The defaults

    These two definitions decide what is a secret between a unit and the
    CPU; the rest follows them. *)

(** What the CPU writes back is secret, unless the user says that it is
    public.  The result of an operation is a function of its operands (and
    of the addresses of the frame and of globals), which are public. *)
Definition result_public (u: service) : bool :=
  match u_kind u with Uop => true | _ => u_result u end.

(** What the software sees of the unit, so that it has to be public: the
    operands, and what a call keeps, if the user does not allow secrets
    there.  Not the data of a store: it is moved to memory, as the adapter
    does for a store that it makes. *)
Definition handed (y: policy) (u: service) : list positive :=
  u_ops u ++ (if y_keep y then nil else u_saves u).

(** The requests at a point whose answers are public. *)
Definition said (y: policy) (p: point) (e: kexpr) : bool :=
  match p_pc p with
  | Some n => existsb (fun x => Z.eqb (fst x) n && (if kexpr_eq (snd x) e then true else false)) (y_loads y)
  | None => false
  end.

Lemma said_in y p e: said y p e = true -> exists n, p_pc p = Some n /\ In (n, e) (y_loads y).
Proof.
  unfold said. destruct (p_pc p) as [n|]; [|discriminate]. intros H. apply existsb_exists in H. destruct H as ([m x] & IN & T).
  cbn [fst snd] in T. apply andb_prop in T. destruct T as [T1 T2]. apply Z.eqb_eq in T1. destruct (kexpr_eq x e); [|discriminate]. subst. eauto.
Qed.

(** In two states with answers to the requests, those are the same, if the
    operands are. *)
Definition agree (W: kreg -> nat) (y: policy) (p: point) (s1 s2: kstate) : Prop :=
  forall f e1 e2, said y p (KEext f e1 e2) = true -> eval_kexpr W s1 e1 = eval_kexpr W s2 e1 -> eval_kexpr W s1 e2 = eval_kexpr W s2 e2 ->
  eval_kexpr W s1 (KEext f e1 e2) = eval_kexpr W s2 (KEext f e1 e2).

(** *** *)

Definition is_call (u: service) : bool := match u_kind u with Ucall => true | _ => false end.
Definition mem (r: positive) (l: list positive) : bool := if in_dec peq r l then true else false.

(** The service leaves this register as it is.  During a call the unit can
    be used by other calls: only what the stub keeps is the same after. *)
Definition preserved (u: service) (r: positive) : bool :=
  negb (mem r (u_defs u)) && (negb (is_call u) || mem r (u_saves u)).

Section DESIGN.

Variable d: kdesign.
Variable y: policy.
Notation W := (kreg_width d).

(** The upcall at which a unit has stopped. *)
Definition called (cmd status pc: Z) : option service :=
  if Z.eqb cmd cmd_none && Z.eqb status st_upcall then
    option_map snd (find (fun p => Z.eqb (Zpos (fst p)) pc) (y_svcs y))
  else None.

(** The requests that the gates of the unit compute: code and operands. *)
Definition wires : list (Z * kexpr * kexpr) := exts_a (orule W (kd_rule d)).

(** A unit that has stopped with status 0 at one of the design's stores has
    posted it: size and next node. *)
Definition posted (cmd status pc: Z) : option (Z * positive) :=
  if Z.eqb cmd cmd_none && Z.eqb status st_idle then
    match find (fun p => Z.eqb (Zpos (fst p)) pc) (kd_stores d) with
    | Some (_, (ch, _, nx)) => Some (Memdata.size_chunk ch, nx)
    | None => None
    end
  else None.

(** ** The checks, as the list of what is wrong *)

Inductive why : Type :=
  | Wsized                               (**r the design is not well-sized *)
  | Wtwice (p: point) (r: kreg)          (**r a register can be written twice *)
  | Wrequest (p: point) (f: Z) (e: kexpr) (**r a request with a secret operand *)
  | Wcontrol (p: point) (r: kreg)        (**r the next [cmd], [status] or [pc] is secret *)
  | Wpoint (p: point) (cmd status pc: Z) (**r no such point in the certificate *)
  | Wreg (p: point) (pc: Z) (r: kreg)    (**r public at the next point, but secret here *)
  | Wstore (p: point)                    (**r the address of a posted store is secret; or no store is there *)
  | Wservice (p: point)                  (**r nothing is known of the upcall *)
  | Wgives (p: point) (r: positive).     (**r an operand of an upcall, or a register that it keeps, is secret *)

Variable c: list point.

Definition apub (a: aval) : bool := match a with AS => false | _ => true end.
Definition cpub (x: cval) : bool := match x with CS => false | _ => true end.

Definition find_point (cmd status pc: Z) : option point :=
  find (fun q => Z.eqb (p_cmd q) cmd && Z.eqb (p_status q) status &&
                 match p_pc q with Some n => Z.eqb n pc | None => false end) c.

(** The registers that are public at [q], and not in [pub]. *)
Definition missing (pub: kreg -> bool) (q: point) : list kreg :=
  filter (fun r => negb (pub r)) ((if p_ret q then KRret :: nil else nil) ++ map (fun x => KRpseudo (fst x)) (PTree.elements (p_regs q))).

(** (Every cycle leaves no command.) *)
Definition covered (p: point) (C: cenv) : list why :=
  match C KRcmd, C KRstatus, C KRpc with
  | CK k, CK s, CK n =>
      if negb (Z.eqb k cmd_none) then Wcontrol p KRcmd :: nil else
      match find_point k s n with
      | Some q => map (Wreg p n) (missing (fun r => cpub (C r)) q)
      | None => Wpoint p k s n :: nil
      end
  | CK _, CK _, _ => Wcontrol p KRpc :: nil
  | CK _, _, _ => Wcontrol p KRstatus :: nil
  | _, _, _ => Wcontrol p KRcmd :: nil
  end.

Definition bad_request (p: point) (q: Z * kexpr * kexpr) : list why :=
  let '(f, e1, e2) := q in
  (if apub (aeval W (at_point p) (said y p) e1) then nil else Wrequest p f e1 :: nil) ++
  (if apub (aeval W (at_point p) (said y p) e2) then nil else Wrequest p f e2 :: nil).

Definition bad_cycle (p: point) : list why :=
  match aexec W (at_point p) (said y p) nil (cinit (at_point p)) nil (kd_rule d) with
  | Stuck r => Wtwice p r :: nil
  | Outs l => flat_map (fun o => covered p (o_c o)) l
  end.

(** The adapter makes a posted store and resumes the unit. *)
Definition bad_store (p: point) : list why :=
  if Z.eqb (p_cmd p) cmd_none && Z.eqb (p_status p) st_idle then
    match p_pc p with
    | None => Wstore p :: nil
    | Some n =>
        match posted (p_cmd p) (p_status p) n with
        | Some (_, nx) =>
            (if p_ret p then nil else Wstore p :: nil) ++
            (let n' := mask (W KRpc) (Zpos nx) in
             match find_point cmd_resume st_idle n' with
             | Some q => map (Wreg p n') (missing (fun r => match at_point p r with RS => false | _ => true end) q)
             | None => Wpoint p cmd_resume st_idle n' :: nil
             end)
        | None => Wstore p :: nil
        end
    end
  else nil.

(** The status when the unit is resumed: after a call, DONE is possible, of
    another call that the unit has served. *)
Definition statuses (u: service) : list Z := st_upcall :: (if is_call u then st_done :: nil else nil).

(** Registers that are public at the stop, and after the service. *)
Definition public_stop (p: point) (u: service) (r: positive) : bool :=
  match at_point p (KRpseudo r) with RS => u_release u && mem r (u_ops u) | _ => true end.
Definition public_after (p: point) (u: service) (r: kreg) : bool :=
  match r with
  | KRpseudo x => if mem x (u_defs u) then result_public u else preserved u x && public_stop p u x
  | _ => false
  end.

Definition bad_upcall (p: point) : list why :=
  if Z.eqb (p_cmd p) cmd_none && Z.eqb (p_status p) st_upcall then
    match p_pc p with
    | None => Wservice p :: nil
    | Some n =>
        match called (p_cmd p) (p_status p) n with
        | None => Wservice p :: nil
        | Some u =>
            map (Wgives p) (filter (fun r => negb (public_stop p u r)) (handed y u)) ++
            flat_map (fun m => flat_map (fun s =>
              let n' := mask (W KRpc) (Zpos m) in
              match find_point cmd_resume s n' with
              | Some q => map (Wreg p n') (missing (public_after p u) q)
              | None => Wpoint p cmd_resume s n' :: nil
              end) (statuses u)) (u_succs u)
        end
    end
  else nil.

Definition bad_point (w: list (Z * kexpr * kexpr)) (p: point) : list why :=
  flat_map (bad_request p) w ++ bad_cycle p ++ bad_store p ++ bad_upcall p.

(** The CPU has written START to a unit that is not BUSY. *)
Definition start_points (pub: list positive) : list point :=
  map (fun s => mkpoint cmd_start s None false (fold_right (fun x t => PTree.set x tt t) (PTree.empty unit) pub)) [st_idle; st_upcall; st_done].

Definition ct_errors (pub: list positive) : list why :=
  (if kd_wf d then nil else Wsized :: nil) ++ (let w := wires in flat_map (bad_point w) (start_points pub ++ c)).

Definition ct_check (pub: list positive) : bool := match ct_errors pub with nil => true | _ => false end.

(** ** Soundness, for one cycle *)

Lemma flat_map_nil {X Y} (f: X -> list Y) l: flat_map f l = nil -> forall x, In x l -> f x = nil.
Proof.
  induction l as [|a l IH]; cbn; intros E x IN; [contradiction|]. apply app_eq_nil in E. destruct E. destruct IN as [<-|]; auto.
Qed.

Lemma prel_ext p s1 s2 xt1 xt2: prel p s1 s2 -> prel p (with_ext xt1 s1) (with_ext xt2 s2).
Proof. intros R r. specialize (R r). unfold rrel in *. destruct r; auto. Qed.

Lemma cinit_rel p s1 s2: prel p s1 s2 -> crel W s1 s2 (cinit (at_point p)) s1 s2.
Proof. intros R r. specialize (R r). unfold rrel, half, cinit in *. destruct (at_point p r); intuition auto. Qed.

Lemma find_point_in k s n q: find_point k s n = Some q -> In q c /\ p_cmd q = k /\ p_status q = s /\ p_pc q = Some n.
Proof.
  intros F. apply find_some in F. destruct F as [IN F]. apply andb_prop in F. destruct F as [F F3]. apply andb_prop in F. destruct F as [F1 F2].
  destruct (p_pc q); [|discriminate]. apply Z.eqb_eq in F1, F2, F3. subst. auto.
Qed.

Lemma missing_none pub q r: missing pub q = nil ->
  match r with KRret => p_ret q = true | KRpseudo x => PTree.get x (p_regs q) <> None | _ => False end -> pub r = true.
Proof.
  intros M H. destruct (pub r) eqn:P; [reflexivity|]. exfalso.
  assert (IN: In r (missing pub q)); [|rewrite M in IN; exact IN].
  apply filter_In. split; [|rewrite P; reflexivity]. apply in_or_app. destruct r; try contradiction.
  - left. rewrite H. left. reflexivity.
  - right. destruct (PTree.get r (p_regs q)) as [u|] eqn:G; [|contradiction].
    apply (in_map (fun x => KRpseudo (fst x)) _ (r, u)). apply PTree.elements_correct. exact G.
Qed.

Lemma to_point pub k s n q s1 s2: find_point k s n = Some q -> missing pub q = nil ->
  s1 KRcmd = k /\ s2 KRcmd = k -> s1 KRstatus = s /\ s2 KRstatus = s -> s1 KRpc = n /\ s2 KRpc = n ->
  (forall r, pub r = true -> s1 r = s2 r) -> prel q s1 s2.
Proof.
  intros F M K S N P r. destruct (find_point_in _ _ _ _ F) as (_ & Q1 & Q2 & Q3). unfold rrel, at_point.
  destruct r; rewrite ?Q1, ?Q2, ?Q3; auto.
  - destruct (p_ret q) eqn:Q; [|exact I]. apply P, (missing_none _ _ _ M). exact Q.
  - destruct (PTree.get r (p_regs q)) eqn:Q; [|exact I]. apply P, (missing_none _ _ _ M). congruence.
Qed.

Section POINT.

Variable p: point.
Hypothesis OK: bad_point wires p = nil.

Lemma ok_parts: flat_map (bad_request p) wires = nil /\ bad_cycle p = nil /\ bad_store p = nil /\ bad_upcall p = nil.
Proof. apply app_eq_nil in OK. destruct OK as [? X]. apply app_eq_nil in X. destruct X as [? X]. apply app_eq_nil in X. tauto. Qed.

(** The rule runs, and both runs are at a point of the certificate again. *)
Lemma point_cycle s1 s2: prel p s1 s2 -> agree W y p s1 s2 ->
  exists s1' s2' q, kcycle W (kd_rule d) s1 = Some s1' /\ kcycle W (kd_rule d) s2 = Some s2' /\ In q c /\ prel q s1' s2' /\ p_cmd q = cmd_none.
Proof.
  intros R AG. destruct ok_parts as (_ & B & _ & _). unfold bad_cycle in B.
  destruct (aexec W (at_point p) (said y p) nil (cinit (at_point p)) nil (kd_rule d)) as [r|l] eqn:X; [discriminate|].
  destruct (aexec_ok W (at_point p) (said y p) s1 s2 R AG _ _ _ _ _ nil nil s1 s2 X (incl_refl _) (incl_refl _) (cinit_rel _ _ _ R) (fun x (H: In x nil) => match H with end))
    as (o & u1 & u2 & t1 & t2 & IN & E1 & E2 & _ & _ & _ & CR & _ & _).
  unfold kcycle. rewrite E1, E2. pose proof (flat_map_nil _ _ B o IN) as CV. cbn beta in CV. unfold covered in CV.
  destruct (o_c o KRcmd) as [k| | |] eqn:Ck; try discriminate. destruct (o_c o KRstatus) as [s| | |] eqn:Cs; try discriminate.
  destruct (o_c o KRpc) as [n| | |] eqn:Cn; try discriminate. destruct (Z.eqb_spec k cmd_none) as [K0|]; [|discriminate]. cbn [negb] in CV.
  destruct (find_point k s n) as [q|] eqn:F; [|discriminate].
  apply map_eq_nil in CV. exists t1, t2, q. repeat (split; [solve [auto | apply (find_point_in _ _ _ _ F)]|]).
  split; [|rewrite (proj1 (proj2 (find_point_in _ _ _ _ F))); exact K0].
  pose proof (CR KRcmd) as Rk. pose proof (CR KRstatus) as Rs. pose proof (CR KRpc) as Rn. unfold half in Rk, Rs, Rn.
  rewrite Ck in Rk. rewrite Cs in Rs. rewrite Cn in Rn.
  eapply to_point; [exact F | exact CV | tauto | tauto | tauto |].
  intros r P. apply (crel_public _ _ _ _ _ _ _ CR). intros N. cbn beta in P. rewrite N in P. discriminate.
Qed.

(** The operands of the requests are the same. *)
Lemma point_requests s1 s2: prel p s1 s2 -> agree W y p s1 s2 -> forall f e1 e2, In (f, e1, e2) wires ->
  eval_kexpr W s1 e1 = eval_kexpr W s2 e1 /\ eval_kexpr W s1 e2 = eval_kexpr W s2 e2.
Proof.
  intros R AG f e1 e2 IN. destruct ok_parts as (B & _ & _ & _). pose proof (flat_map_nil _ _ B _ IN) as X.
  cbn [bad_request] in X. apply app_eq_nil in X. destruct X as [X1 X2].
  pose proof (aeval_ok W (at_point p) (said y p) s1 s2 R AG e1) as V1. pose proof (aeval_ok W (at_point p) (said y p) s1 s2 R AG e2) as V2.
  destruct (aeval W (at_point p) (said y p) e1); try discriminate; destruct (aeval W (at_point p) (said y p) e2); try discriminate; cbn in V1, V2;
    repeat match goal with H: _ /\ _ |- _ => destruct H end; split; congruence.
Qed.

(** A point with a posted store: its address is the same, and after it both
    runs are at a point again. *)
Lemma point_store s1 s2: prel p s1 s2 -> p_cmd p = cmd_none -> p_status p = st_idle ->
  exists n sz nx, p_pc p = Some n /\ posted cmd_none st_idle n = Some (sz, nx) /\ s1 KRret = s2 KRret /\
    exists q, In q c /\ p_cmd q = cmd_resume /\ p_status q = st_idle /\ p_pc q = Some (mask (W KRpc) (Zpos nx)) /\
      forall r, match r with KRret | KRpseudo _ => at_point q r <> RS -> at_point p r <> RS | _ => True end.
Proof.
  intros R K S. destruct ok_parts as (_ & _ & B & _). unfold bad_store in B. rewrite K, S in B. rewrite !Z.eqb_refl in B. cbn [andb] in B.
  destruct (p_pc p) as [n|]; [|discriminate].
  destruct (posted cmd_none st_idle n) as [[sz nx]|] eqn:P; [|discriminate]. apply app_eq_nil in B. destruct B as [B1 B2].
  destruct (p_ret p) eqn:PR; [|discriminate]. exists n, sz, nx. split; [reflexivity|]. split; [exact P|].
  split. { specialize (R KRret). unfold rrel, at_point in R. rewrite PR in R. exact R. }
  cbv zeta in B2. destruct (find_point cmd_resume st_idle (mask (W KRpc) (Zpos nx))) as [q|] eqn:F; [|discriminate].
  apply map_eq_nil in B2. destruct (find_point_in _ _ _ _ F) as (Q0 & Q1 & Q2 & Q3). exists q. repeat (split; [auto|]).
  intros r. destruct r; auto; intros N.
  - assert (X := missing_none _ _ KRret B2). cbn beta iota in X. unfold at_point in N at 1. destruct (p_ret q); [|congruence].
    specialize (X eq_refl). destruct (at_point p KRret); congruence.
  - assert (X := missing_none _ _ (KRpseudo r) B2). cbn beta iota in X. cbn [at_point] in N. destruct (PTree.get r (p_regs q)); [|congruence].
    specialize (X ltac:(congruence)). destruct (at_point p (KRpseudo r)); congruence.
Qed.

Lemma mem_in r l: mem r l = true <-> In r l.
Proof. unfold mem. destruct (in_dec peq r l); split; auto; discriminate. Qed.

(** A point with an upcall: what the software sees is the same, and after
    the service both runs are at a point again. *)
Lemma point_upcall s1 s2: prel p s1 s2 -> p_cmd p = cmd_none -> p_status p = st_upcall ->
  exists n u, p_pc p = Some n /\ called cmd_none st_upcall n = Some u /\
    ((u_release u = true -> forall r, In r (u_ops u) -> s1 (KRpseudo r) = s2 (KRpseudo r)) ->
     (forall r, In r (handed y u) -> s1 (KRpseudo r) = s2 (KRpseudo r)) /\
     forall m s t1 t2, In m (u_succs u) -> In s (statuses u) ->
       t1 KRcmd = cmd_resume /\ t2 KRcmd = cmd_resume -> t1 KRstatus = s /\ t2 KRstatus = s ->
       t1 KRpc = mask (W KRpc) (Zpos m) /\ t2 KRpc = mask (W KRpc) (Zpos m) ->
       (forall r, preserved u r = true -> t1 (KRpseudo r) = s1 (KRpseudo r) /\ t2 (KRpseudo r) = s2 (KRpseudo r)) ->
       (result_public u = true -> forall r, In r (u_defs u) -> t1 (KRpseudo r) = t2 (KRpseudo r)) ->
       exists q, In q c /\ prel q t1 t2).
Proof.
  intros R K S. destruct ok_parts as (_ & _ & _ & B). unfold bad_upcall in B. rewrite K, S in B. rewrite !Z.eqb_refl in B. cbn [andb] in B.
  destruct (p_pc p) as [n|]; [|discriminate]. destruct (called cmd_none st_upcall n) as [u|] eqn:CU; [|discriminate].
  exists n, u. split; [reflexivity|]. split; [exact CU|]. intros RL. apply app_eq_nil in B. destruct B as [B1 B2].
  assert (PS: forall r, public_stop p u r = true -> s1 (KRpseudo r) = s2 (KRpseudo r)).
  { intros r H. unfold public_stop in H. pose proof (R (KRpseudo r)) as X. unfold rrel in X.
    destruct (at_point p (KRpseudo r)); [destruct X; congruence | exact X|]. apply andb_prop in H. destruct H as [H1 H2]. apply RL; [exact H1 | apply mem_in; exact H2]. }
  split.
  - intros r IN. apply PS. destruct (public_stop p u r) eqn:E; [reflexivity|]. exfalso.
    apply map_eq_nil in B1. assert (X: In r (filter (fun r => negb (public_stop p u r)) (handed y u))) by (apply filter_In; rewrite E; auto).
    rewrite B1 in X. exact X.
  - intros m s t1 t2 IM IS Tk Ts Tn KP DP. pose proof (flat_map_nil _ _ (flat_map_nil _ _ B2 m IM) s IS) as X. cbv beta zeta in X.
    destruct (find_point cmd_resume s (mask (W KRpc) (Zpos m))) as [q|] eqn:F; [|discriminate]. apply map_eq_nil in X.
    exists q. split; [apply (find_point_in _ _ _ _ F)|]. eapply to_point; [exact F | exact X | exact Tk | exact Ts | exact Tn|].
    intros r H. destruct r as [| | | |x|]; try discriminate. cbn [public_after] in H. destruct (mem x (u_defs u)) eqn:MD.
    + apply DP; [exact H | apply mem_in; exact MD].
    + apply andb_prop in H. destruct H as [H1 H2]. destruct (KP x H1) as [-> ->]. apply PS, H2.
Qed.

End POINT.

Lemma ct_points pub: ct_check pub = true ->
  kd_wf d = true /\ (forall p, In p (start_points pub) \/ In p c -> bad_point wires p = nil).
Proof.
  unfold ct_check. destruct (ct_errors pub) eqn:E; [intros _|discriminate]. unfold ct_errors in E. apply app_eq_nil in E.
  destruct E as [E1 E2]. split; [destruct (kd_wf d); [auto | discriminate]|]. cbv zeta in E2.
  intros p H. apply (flat_map_nil _ _ E2). apply in_or_app. exact H.
Qed.

End DESIGN.
