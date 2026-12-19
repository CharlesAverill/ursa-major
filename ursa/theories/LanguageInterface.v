(** * CompCertO language interfaces and calling conventions (port)

    Ported from CompCertO (Koenig & Shao, PLDI 2021; maintained fork
    SJTU-PLV/CompCert, branch Direct-CompCertv3.13, commit c896372) to
    CompCert master and Rocq 9.3, *without* modifying CompCert's own files.

    Port changes:
    - CompCertO's [Genv.symtbl] (its modified Globalenvs) is CompCert
      master's symbol environment [Senv.t];
    - [Genv.valid_for] is defined here ([valid_for]);
    - only the CKLR-independent part of LanguageInterface.v is ported
      (the CKLR-indexed C conventions need CompCertO's cklr/ library). *)

Require Import Coqlib.
Require Import Maps.
Require Import AST.
Require Import Values.
Require Import Memory.
Require Import Globalenvs.
Require Import Events.
Require Import Linking.

(** Symbol tables. *)

Notation symtbl := Senv.t.

(** A symbol table is valid for a program skeleton when it defines a
    symbol for every global of the skeleton. *)

Definition valid_for (sk: AST.program unit unit) (se: symtbl) : Prop :=
  forall id g, (prog_defmap sk) ! id = Some g ->
  exists b, Senv.find_symbol se id = Some b.

Lemma valid_for_linkorder (p1 p2: AST.program unit unit) se:
  linkorder p1 p2 -> valid_for p2 se -> valid_for p1 se.
Proof.
  intros (_ & _ & Hp) Hp2 id g Hg.
  edestruct Hp as (g' & Hg' & _); eauto.
Qed.


(** * Semantic interface of languages *)

Structure language_interface :=
  mk_language_interface {
    query: Type;
    reply: Type;
    entry: query -> val;
  }.

Arguments entry {_}.

(** ** Basic interfaces *)

(** The null language interface defined below is used as the outgoing
  interface for closed semantics. *)

Definition li_null :=
  {|
    query := Empty_set;
    reply := Empty_set;
    entry q := match q with end;
  |}.

(** The whole-program interface is used as the incoming interface for
  closed semantics and characterizes whole-program execution: the
  query [tt : unit] invokes the [main()] function and the reply of
  type [int] gives the program's exit status. *)

Definition li_wp :=
  {|
    query := unit;
    reply := Integers.int;
    entry q := Vundef;
  |}.

(** * Calling conventions *)

(** ** Definition *)

Record callconv {li1 li2} :=
  mk_callconv {
    ccworld : Type;
    match_senv: ccworld -> symtbl -> symtbl -> Prop;
    match_query: ccworld -> query li1 -> query li2 -> Prop;
    match_reply: ccworld -> reply li1 -> reply li2 -> Prop;

    match_senv_public_preserved:
      forall w se1 se2,
        match_senv w se1 se2 ->
        forall id, Senv.public_symbol se2 id = Senv.public_symbol se1 id;
    match_senv_valid_for:
      forall w se1 se2 sk,
        match_senv w se1 se2 ->
        valid_for sk se1 ->
        valid_for sk se2;
  }.

Arguments callconv: clear implicits.
Declare Scope cc_scope.
Delimit Scope cc_scope with cc.
Bind Scope cc_scope with callconv.
Local Obligation Tactic := cbn; eauto.

(** ** Identity *)

Program Definition cc_id {li}: callconv li li :=
  {|
    ccworld := unit;
    match_senv w := eq;
    match_query w := eq;
    match_reply w := eq;
  |}.
Solve All Obligations with
  cbn; intros; subst; auto.

Notation "1" := cc_id : cc_scope.

(** ** Composition *)

Program Definition cc_compose {li1 li2 li3} (cc12: callconv li1 li2) (cc23: callconv li2 li3) :=
  {|
    ccworld := symtbl * ccworld cc12 * ccworld cc23;
    match_senv '(se2, w12, w23) se1 se3 :=
      match_senv cc12 w12 se1 se2 /\
      match_senv cc23 w23 se2 se3;
    match_query '(se2, w12, w23) q1 q3 :=
      exists q2,
        match_query cc12 w12 q1 q2 /\
        match_query cc23 w23 q2 q3;
    match_reply '(se2, w12, w23) r1 r3 :=
      exists r2,
        match_reply cc12 w12 r1 r2 /\
        match_reply cc23 w23 r2 r3;
  |}.
Next Obligation.
  intros li1 li2 li3 cc12 cc23 [[se2 w12] w23] se1 se3 (H12 & H23) id.
  etransitivity; eauto using match_senv_public_preserved.
Qed.
Next Obligation.
  intros li1 li2 li3 cc12 cc23 [[se2 w12] w23] se1 se3 sk [Hse12 Hse23] H.
  eauto using match_senv_valid_for.
Qed.

Infix "@" := cc_compose (at level 30, right associativity) : cc_scope.

(** * C-like languages *)

(** ** Interface *)

Record c_query :=
  cq {
    cq_vf: val;
    cq_sg: signature;
    cq_args: list val;
    cq_mem: mem;
  }.

Record c_reply :=
  cr {
    cr_retval: val;
    cr_mem: mem;
  }.

Canonical Structure li_c :=
  {|
    query := c_query;
    reply := c_reply;
    entry := cq_vf;
  |}.

