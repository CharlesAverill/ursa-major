(** Ursa Major: the reference model of [HWFast] that the proof of
    [-fhw-fast] is about: the translation without memory ports, FPU
    ports, frame partitioning or narrowing (as it was before those were
    added).  [HWFast0proof] shows that [HWFast]'s translation coincides
    with it in that configuration ([o_memport = false], [o_fports = 0],
    [o_narrow = false]). *)

Require Import Coqlib Maps AST Integers Op Registers RTL Memdata.
Require Import KIR KIRwf RTLtoKIR HWFast.

Section TRANSL0.

Variable opts: options.
Variable f: function.
Variable pcw: nat.
Let mp := mport_of f.

(** The instructions that the unit hands to the CPU. *)
Definition fast_upcall0 (i: instruction) : bool :=
  match i with
  | Iload _ a args _ _ | Istore _ a args _ _ =>
      match mem_addr opts a args with
      | Some _ => false
      | None => match i with
                | Iload ch _ _ _ _ => match tr_loadx opts ch a args with Some _ => false | None => true end
                | _ => true
                end
      end
  | Iop op args _ _ => match tr_opx opts op args with Some _ => false | None => true end
  | _ => needs_upcall i
  end.

Definition flush0 (env: PTree.t kexpr) (a: kaction) : kaction :=
  PTree.fold (fun acc r e => KAseq (wr r e) acc) env a.

(** [chain0 fuel first env cd nb smem n]: the rest of a block, from [n].
    [env] maps the registers written so far in this cycle to their new
    value (expressions over the registers at the beginning of the
    cycle); [cd] is the depth of the guarding branch conditions, [nb]
    the number of branches the cycle can still go through; [smem]
    records that the cycle has posted its store.  Returns the action
    and the heads it can jump to. *)
Fixpoint chain0 (fuel: nat) (first: bool) (env: PTree.t kexpr) (cd nb: nat) (smem: bool) (n: node)
  : kaction * list node :=
  let stop := (flush0 env (goto pcw n), n :: nil) in
  match fuel with
  | O => stop
  | S fuel' =>
  (* a block goes on through merge points (their logic is duplicated
     into the predecessors) and, [nb] times, through branches (both
     sides, in an [if]); it ends at a memory load, an upcall, a
     jump table, or when the depth budget is spent *)
  match f.(fn_code)!n with
  | None => stop
  | Some i =>
  if fast_upcall0 i then
    (* hand [n] to the CPU, in this very cycle *)
    (flush0 env
       (match xstore opts i with
        | Some (_, _, _, _, _, ea) =>
            KAseq (goto pcw n) (KAseq (KAwrite KRret (sb opts env ea)) (set_status st_idle))
        | None => KAseq (goto pcw n) (set_status st_upcall)
        end), nil)
  else
  match i with
  | Inop s => chain0 fuel' false env cd nb smem s
  | Iop op args res s =>
      match tr_opx opts op args with
      | Some e =>
          let e' := w64 (sb opts env e) in
          if fitx opts f first cd n env e w64 then chain0 fuel' false (PTree.set res e' env) cd nb smem s else stop
      | None => stop
      end
  | Icond c args s1 s2 =>
      match tr_condition c args with
      | Some e =>
          let e' := sb opts env e in
          if negb (fitx opts f first cd n env e (fun x => x)) then stop else
          match nb with
          | S nb' =>
              let cd' := S (Nat.max cd (dep opts e')) in
              let (a1, x1) := chain0 fuel' false env cd' nb' smem s1 in
              let (a2, x2) := chain0 fuel' false env cd' nb' smem s2 in
              (KAif e' a1 a2, x1 ++ x2)
          | O =>
              (flush0 env (KAwrite KRpc (KEmux e' (pc_const pcw s1) (pc_const pcw s2))), s1 :: s2 :: nil)
          end
      | None => stop
      end
  | Ijumptable r tbl =>
      (flush0 env (KAwrite KRpc (jumptable pcw (lo32 (subst env (rd r))) tbl 0)), tbl)
  | Ireturn o =>
      let e := match o with Some r => subst env (rd r) | None => KEconst 64 0 end in
      (* [pc] names the return, as in the one-step unit *)
      (flush0 (last_env opts f None env) (KAseq (goto pcw n) (KAseq (KAwrite KRret e) (set_status st_done))), nil)
  | Istore ch a args src s =>
      match mem_addr opts a args with
      | Some ea =>
          let ea' := subst env ea in
          let d := subst env (rd src) in
          if smem || negb (fits opts first cd ea') || negb (fits opts first cd d) then stop else
          let req := KAseq (wr (mp_sreq mp) (KEconst 64 1))
                     (KAseq (wr (mp_saddr mp) ea')
                     (KAseq (wr (mp_sdata mp) d)
                            (wr (mp_ssize mp) (KEconst 64 (chunk_size ch))))) in
          let (a', exits) := chain0 fuel' false env cd nb true s in
          (KAseq req a', exits)
      | None => stop
      end
  | Iload ch a args dst s =>
      match tr_loadx opts ch a args with
      | Some e =>
          if fitx opts f first cd n env e w64
          then chain0 fuel' false (PTree.set dst (w64 (sb opts env e)) env) cd nb smem s else stop
      | None =>
      (* only reached when not first: issue the load, wait in its state *)
      match mem_addr opts a args with
      | Some ea =>
          let ea' := subst env ea in
          if negb (fits opts first cd ea') then stop else
          (flush0 env (KAseq (wr (mp_lreq mp) (KEconst 64 1))
                     (KAseq (wr (mp_laddr mp) ea')
                     (KAseq (wr (mp_lsize mp) (KEconst 64 (chunk_size ch))) (goto pcw n)))),
           n :: nil)
      | None => stop
      end
      end
  | _ => stop
  end
  end
  end.

Definition cmp_reg (r: reg) (op: kbinop) (k: Z) : kexpr := bin op (rd r) (KEconst 64 k).

(** The state of head [n]. *)
Definition block0 (fuel: nat) (n: node) : kaction * list node :=
  let nb := o_branches opts in
  match f.(fn_code)!n with
  | Some (Iload ch a args dst s) =>
      match mem_addr opts a args with
      | Some ea =>
          (* the load's state: complete it and chain on, or issue it, or wait *)
          let (a', exits) :=
            chain0 fuel false (PTree.set dst (load_ext ch (rd (mp_rdata mp))) (PTree.empty _)) O nb false s in
          (KAif (cmp_reg (mp_resp mp) KNe 0)
                (KAseq (wr (mp_resp mp) (KEconst 64 0)) a')
                (KAif (cmp_reg (mp_lreq mp) KEq 0)
                      (KAseq (wr (mp_lreq mp) (KEconst 64 1))
                      (KAseq (wr (mp_laddr mp) ea)
                             (wr (mp_lsize mp) (KEconst 64 (chunk_size ch)))))
                      KAskip),
           exits)
      | None => chain0 fuel true (PTree.empty _) O nb false n
      end
  | _ => chain0 fuel true (PTree.empty _) O nb false n
  end.

(** Worklist: the states (block heads) reachable from the start. *)
Fixpoint states0 (fuel blockfuel: nat) (todo: list node) (acc: PTree.t kaction) : PTree.t kaction :=
  match fuel with
  | O => acc
  | S fuel' =>
      match todo with
      | nil => acc
      | n :: todo' =>
          match acc!n with
          | Some _ => states0 fuel' blockfuel todo' acc
          | None =>
              let (a, exits) := block0 blockfuel n in
              states0 fuel' blockfuel (exits ++ todo') (PTree.set n a acc)
          end
      end
  end.

End TRANSL0.
