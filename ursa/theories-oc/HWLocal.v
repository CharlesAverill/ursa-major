(** * Small data inside the unit: a prototype, NOT PROVED

    [-fhw-frame-regs=N] and [-fhw-tables=N], off by default
    (docs/local-memory.md, "Measured before proving").  With one of them the
    driver calls [transf_c_program_hw_local] instead of
    [UrsaCompiler.transf_c_program_hw_fast]; no theorem is about it.  It is
    the pipeline of [-fhw-fast] without the memory ports, with

    - [frame], an RTL pass after the optimizations: the arrays of the function's
      own frame become registers.  The optimizations run once more after it.
      Everything behind it is the proved pipeline;
    - [tables]: loads from const globals become table lookups.  RTL has no
      such operation, so they are marked in the code ([table_read]), and
      [chain], a copy of [HWFast.chain] without the ports, makes them requests
      [KEext] with a code of the table's own ([table_code]), which are not
      requests to the adapter: ursa-hwgen answers them with logic.

    The two rewritings are OCaml code (ursa/arch/x86/Ursalocal.ml). *)

Require Import Coqlib Maps Errors AST Integers Op Registers RTL.
Require Import Compopts Compiler.
Require Csyntax Asm SimplExpr SimplLocals Cshmgen Cminorgen Selection RTLgen.
Require Constprop Renumber CSE Deadcode Liveness ValueDomain ValueAnalysis.
Require Import KIR RTLtoKIR KIRsimp HWBase HWStub HWFast UrsaCompiler.
Require HWAddr HWCoalesce HWRename HWSched HWInline HWUnroll.

Local Open Scope string_scope.
Local Open Scope error_monad_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Parameter frame : RTL.program -> ident -> ValueDomain.romem -> function -> function.
Parameter tables : RTL.program -> ident -> ValueDomain.romem -> function -> function.
(** The table and the offset that a marked operation reads: 8 bytes. *)
Parameter table_read : operation -> list reg -> option (ident * kexpr).
(** An expression ends a cycle when it gets larger than this (a tree of
    multiplexers is larger than what [HWFast.size_max] allows). *)
Parameter size_limit : unit -> nat.

Definition table_code (id: ident) : Z := 1048576 + Zpos id.
Definition is_table_code (f: Z) : bool := Z.leb 1048576 f.

(** ** The translation *)

(** Requests to the adapter in an expression: not the lookups. *)
Fixpoint reqs (e: kexpr) : nat :=
  match e with
  | KEconst _ _ | KEread _ => O
  | KEunop _ e1 => reqs e1
  | KEbinop _ e1 e2 => reqs e1 + reqs e2
  | KEmux c e1 e2 => reqs c + reqs e1 + reqs e2
  | KEext f e1 e2 => if is_table_code f then reqs e1 else S (reqs e1 + reqs e2)
  end%nat.

(** [KIRsimp.ddepth]; a table of 256 entries is about three multiplexers deep. *)
Fixpoint depth (e: kexpr) : nat :=
  match e with
  | KEread _ | KEconst _ _ => 0
  | KEunop _ e1 => depth e1
  | KEbinop op e1 e2 =>
      let d := Nat.max (depth e1) (depth e2) in
      match op with
      | KMul | KMulFull => 8 + d
      | KConcat => d
      | KLsl | KLsr | KAsr => if is_kconst e2 then d else 2 + d
      | KAnd => if is_kconst e2 then d else S d
      | KOr | KXor => if is_kconst e2 || disjoint_shifts e1 e2 then d else S d
      | _ => 2 + d
      end
  | KEmux c e1 e2 => S (Nat.max (depth c) (Nat.max (depth e1) (depth e2)))
  | KEext f e1 e2 => if is_table_code f then 3 + depth e1 else S (Nat.max (depth e1) (depth e2))
  end%nat.

Section UNIT.

Variable opts: options.
Variable f: function.
Variable pcw: nat.
Variable narrow: PTree.t unit.

Definition tr_op (op: operation) (args: list reg) : option kexpr :=
  match table_read op args with
  | Some (id, ofs) => Some (KEext (table_code id) ofs (KEconst 64 0))
  | None => tr_opx opts op args
  end.

Definition upcall (i: instruction) : bool :=
  match i with
  | Iop op args _ _ => match table_read op args with Some _ => false | None => fast_upcall opts i end
  | _ => fast_upcall opts i
  end.

(** [rq]: the requests that the cycle has made. *)
Definition fit (first: bool) (cd: nat) (n: node) (rq: nat) (e e': kexpr) : bool :=
  first ||
  (negb (cut f.(fn_code) n) &&
   Nat.leb (Nat.max cd (depth e')) (o_depth opts) && Nat.leb (esize e') (size_limit tt) &&
   Nat.eqb (reqs e') (reqs e) &&
   (Nat.eqb (reqs e) 0 || Nat.ltb rq (Nat.max 1 (o_lports opts))))%nat.

Fixpoint chain (fuel: nat) (first: bool) (env: PTree.t kexpr) (cd nb rq: nat) (n: node)
  : kaction * list node :=
  let stop := (flush narrow env (goto pcw n), n :: nil) in
  match fuel with
  | O => stop
  | S fuel' =>
  match f.(fn_code)!n with
  | None => stop
  | Some i =>
  if upcall i then
    (flush narrow env
       (match xstore opts i with
        | Some (_, _, _, _, _, ea) =>
            KAseq (goto pcw n) (KAseq (KAwrite KRret (sb opts env ea)) (set_status st_idle))
        | None => KAseq (goto pcw n) (set_status st_upcall)
        end), nil)
  else
  let assign e res s :=
    let e' := w64 (sb opts env e) in
    if fit first cd n rq e e'
    then chain fuel' false (PTree.set res e' env) cd nb (rq + reqs e)%nat s else stop in
  match i with
  | Inop s => chain fuel' false env cd nb rq s
  | Iop op args res s => match tr_op op args with Some e => assign e res s | None => stop end
  | Iload ch a args dst s => match tr_loadx opts ch a args with Some e => assign e dst s | None => stop end
  | Icond c args s1 s2 =>
      match tr_condition c args with
      | Some e =>
          let e' := sb opts env e in
          if negb (fit first cd n rq e e') then stop else
          match nb with
          | S nb' =>
              let cd' := S (Nat.max cd (depth e')) in
              let (a1, x1) := chain fuel' false env cd' nb' rq s1 in
              let (a2, x2) := chain fuel' false env cd' nb' rq s2 in
              (KAif e' a1 a2, x1 ++ x2)
          | O => (flush narrow env (KAwrite KRpc (KEmux e' (pc_const pcw s1) (pc_const pcw s2))), s1 :: s2 :: nil)
          end
      | None => stop
      end
  | Ijumptable r tbl =>
      (flush narrow env (KAwrite KRpc (jumptable pcw (lo32 (subst env (rd r))) tbl 0)), tbl)
  | Ireturn o =>
      let e := match o with Some r => subst env (rd r) | None => KEconst 64 0 end in
      (flush narrow (last_env opts f None env)
         (KAseq (goto pcw n) (KAseq (KAwrite KRret e) (set_status st_done))), nil)
  | _ => stop
  end
  end
  end.

Definition head (fuel: nat) (n: node) : kaction * list node :=
  chain fuel true (PTree.empty _) O (o_branches opts) O n.

Fixpoint heads (fuel blockfuel: nat) (todo: list node) (acc: PTree.t kaction) : PTree.t kaction :=
  match fuel, todo with
  | S fuel', n :: todo' =>
      match acc!n with
      | Some _ => heads fuel' blockfuel todo' acc
      | None => let (a, x) := head blockfuel n in heads fuel' blockfuel (x ++ todo') (PTree.set n a acc)
      end
  | _, _ => acc
  end.

End UNIT.

(** ** The unit of a function *)

Definition resumes (opts: options) (f: function) : list node :=
  PTree.fold (fun l _ i => if upcall opts i then successors_instr i ++ l else l) f.(fn_code) nil.

Definition upcall_nodes (opts: options) (f: function) : list node :=
  PTree.fold (fun l n i => if upcall opts i && match xstore opts i with None => true | _ => false end
                           then n :: l else l) f.(fn_code) nil.

Definition cpu_regs (opts: options) (f0: function) : list reg :=
  match Liveness.analyze (HWStub.strict_function f0) with
  | Some live =>
      HWStub.nodup_regs
        ((f0.(fn_params) ++ HWStub.live_at_entry f0 live ++ List.map fst (fst (prologue_of f0))) ++
         List.flat_map (fun n =>
           match f0.(fn_code)!n with
           | Some i => HWStub.service_reads (HWStub.live_after live n) i ++ HWStub.service_defs (HWStub.live_after live n) i
           | None => nil
           end) (upcall_nodes opts (fast_fn f0)))
  | None => nil
  end.

Definition translate (opts: options) (id: ident) (f0: function) : option kdesign :=
  let pcw := Nat.max (pc_width f0) (Z.to_nat (Z.log2 (Zpos (max_pc_function f0))) + 1) in
  let f := fast_fn f0 in
  let n := List.length (PTree.elements f.(fn_code)) in
  let nsucc := PTree.fold (fun k _ i => k + S (List.length (successors_instr i)))%nat f.(fn_code) O in
  let todo := f.(fn_entrypoint) :: resumes opts f in
  let narrow := narrow_regs opts f0 in
  let sts := heads opts f0 pcw narrow (16 * (nsucc + List.length todo + 1)) (S n) todo (PTree.empty _) in
  let has k := match sts!k with Some _ => true | None => false end in
  let closed := List.forallb has todo &&
    PTree_Properties.for_all sts (fun k _ => List.forallb has (snd (head opts f0 pcw narrow (S n) k))) in
  if closed then
    Some {| kd_name := id; kd_pc_width := pcw; kd_regs := used_regs f0; kd_entry := fast_entry f0;
            kd_rule := fast_rule pcw (fast_entry f0) sts;
            kd_upcalls := upcall_nodes opts f;
            kd_stores := fast_store_nodes opts f;
            kd_port := cpu_regs opts f0 |}
  else None.

(** ** The pipeline: [UrsaCompiler.transf_rtl_program_hw_fast], with the two passes *)

Section PIPELINE.

Variable opts: options.

Definition split_def_local (d: ident * globdef RTL.fundef unit)
  : res ((ident * globdef RTL.fundef unit) * list (kdesign * RTL.function)) :=
  match d with
  | (id, Gfun (Internal f)) =>
      if is_hardware_function id then
        match translate opts id f with
        | None => Error (MSG "hardware function " :: CTX id :: MSG ": incomplete unit (internal error)" :: nil)
        | Some kd =>
            match transl_stub_pro id f kd (fst (prologue_of f)) with
            | OK stub => OK ((id, Gfun (Internal stub)), (kd, f) :: nil)
            | Error msg => Error (MSG "hardware function " :: CTX id :: MSG ": " :: msg)
            end
        end
      else OK (d, nil)
  | _ => OK (d, nil)
  end.

Definition ursa_split_local (p: RTL.program) : res (RTL.program * list (kdesign * RTL.function)) :=
  do l <- mmap split_def_local p.(prog_defs);
  let designs := List.concat (List.map snd l) in
  match designs with
  | nil => OK (p, nil)
  | _ =>
      if negb (mmio_decls_ok p) then
        Error (msg "hardware functions: the MMIO functions are not declared")
      else if negb (uids_distinct (List.map (fun d => kd_name (fst d)) designs)) then
        Error (msg "hardware functions: unit numbers collide")
      else
        OK ({| prog_defs := List.map fst l; prog_public := p.(prog_public); prog_main := p.(prog_main) |}, designs)
  end.

Definition on_hardware (g: RTL.program -> ident -> ValueDomain.romem -> function -> function) (p: RTL.program) : RTL.program :=
  let rm := ValueAnalysis.romem_for p in
  {| prog_defs := List.map (fun d => match d with
                                     | (id, Gfun (Internal f)) =>
                                         if is_hardware_function id then (id, Gfun (Internal (g p id rm f))) else d
                                     | _ => d
                                     end) p.(prog_defs);
     prog_public := p.(prog_public); prog_main := p.(prog_main) |}.

Definition again (p: RTL.program) : res RTL.program :=
   OK p
  !@@ total_if Compopts.optim_constprop (time "Constant propagation" Constprop.transf_program)
  !@@ total_if Compopts.optim_constprop (time "Renumbering" Renumber.transf_program)
  @@@ partial_if Compopts.optim_CSE (time "CSE" CSE.transf_program)
  @@@ partial_if Compopts.optim_redundancy (time "Redundancy elimination" Deadcode.transf_program).

Definition transf_rtl_program_hw_local (p: RTL.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p0 <- (if o_hwinline opts
            then time "Hardware inlining" (HWInline.transf_program is_hardware_function) p
            else OK p);
  do p0u <- time "Hardware unrolling" (HWUnroll.transf_program is_hardware_function) p0;
  do p1 <- transf_rtl_opt p0u;
  do p2 <- again (time "Frame to registers" (on_hardware frame) p1);
  let p3 := time "Tables" (on_hardware tables) p2 in
  do p1a <- time "Hardware address hoisting" (HWAddr.transf_program_gen true is_hardware_function) p3;
  do p1r <- time "Hardware register renaming" (HWRename.transf_program is_hardware_function) p1a;
  do p1s <- time "Hardware scheduling" (HWSched.transf_program is_hardware_function) p1r;
  do p1' <- time "Hardware register coalescing" (HWCoalesce.transf_program is_hardware_function) p1s;
  do (p2, designs) <- time "Hardware translation" ursa_split_local p1';
  do asm <- transf_rtl_backend p2;
  OK (asm, designs).

Definition transf_c_program_hw_local (p: Csyntax.program) : res (Asm.program * list (kdesign * RTL.function)) :=
  do p1 <- SimplExpr.transl_program p;
  do p2 <- SimplLocals.transf_program p1;
  do p3 <- Cshmgen.transl_program p2;
  do p4 <- Cminorgen.transl_program p3;
  do p5 <- Selection.sel_program p4;
  do p6 <- RTLgen.transl_program p5;
  transf_rtl_program_hw_local p6.

End PIPELINE.
