(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

open AST
open Datatypes
open FSetAVL
open Maps
open Op
open Ordered
open! RTL

module PSet = Make(OrderedPositive)

type inlining_info = {
  call_cnt : int PTree.t; (* Count the number of direct calls to a function *)
  addr_taken : PSet.t; (* The set of globals which have their address taken *)
}

let empty_inlining_info = {
  call_cnt = PTree.empty;
  addr_taken = PSet.empty;
}

let call_count id io =
  match PTree.get id io.call_cnt with
  | Some cnt -> cnt
  | None -> 0

let called id io =
  let call_cnt = PTree.set id (1 + call_count id io) io.call_cnt in
  { io with call_cnt = call_cnt }

let address_taken id io =
  PSet.mem id io.addr_taken

let rec used_id io ids =
  match ids with
  | [] -> io
  | id::ids ->
     used_id {io with addr_taken = PSet.add id io.addr_taken} ids

let used_in_globvar io gv =
  let used_in_init_data io = function
    | Init_addrof (id,_) -> used_id io [id]
    | _ -> io in
  List.fold_left used_in_init_data io gv.gvar_init

let fun_inline_analysis id io fn =
  let inst io nid = function
    | Iop (op, args, dest, succ) -> used_id io (globals_operation op)
    | Iload (chunk, addr, args, dest, succ)
    | Istore (chunk, addr, args, dest, succ) -> used_id io (globals_addressing addr)
    | Ibuiltin (ef, args, dest, succ) -> used_id io (globals_of_builtin_args args)
    | Icall (_, Coq_inr cid, _, _, _)
    | Itailcall (_, Coq_inr cid, _) -> called cid io
    | _ -> io in
  PTree.fold inst fn.fn_code io

(* Gather information about the program used for inlining heuristic *)
(* Ursa Major: the functions called (directly, transitively) by hardware
   functions are inlined into them, so that a call is not an upcall to
   the CPU.  Excluded: hardware functions themselves (they must stay
   calls, to reach their unit), recursive functions, functions of more
   than [hw_inline_max ()] (-fhw-inline-size, 400) RTL instructions or 4 times that with their callees inlined, functions with loops (a loop
   runs faster on the CPU than in a unit), and functions with an
   instruction the unit would hand back to the CPU (an operation without
   hardware, a builtin, a call to a function not inlined; a load, a store
   or a floating-point operation unless the unit does them, -fhw-fast): one call upcall is
   cheaper than several.  A heuristic: the inlining proof holds for any
   choice.  -fno-hw-inline turns it off. *)
let hw_inline_max () = !Ursaaux.option_hw_inline_size
let hw_inline_set : (ident, unit) Hashtbl.t = Hashtbl.create 17

let hw_inline_analysis (p: program) =
  Hashtbl.reset hw_inline_set;
  if !Ursaaux.option_hw_inline && Hashtbl.length Ursaaux.hw_functions > 0 then begin
    let funs = Hashtbl.create 97 in
    List.iter (function
        | (id, Gfun (Internal f)) -> Hashtbl.replace funs id f
        | _ -> ()) p.prog_defs;
    let callees f =
      PTree.fold (fun l _ i -> match i with
          | Icall (_, Coq_inr c, _, _, _) | Itailcall (_, Coq_inr c, _) -> c :: l
          | _ -> l) f.fn_code [] in
    let size f = PTree.fold (fun n _ _ -> n + 1) f.fn_code 0 in
    (* fast units do loads, stores and floating point themselves, through
       the adapter (option_hw_ext) or through ports *)
    let mem = !Ursaaux.option_hw_fast && (!Ursaaux.option_hw_memport || !Ursaaux.option_hw_ext) in
    let fpu = !Ursaaux.option_hw_fast && !Ursaaux.option_hw_ext && not !Ursaaux.option_hw_memport in
    (* the instructions the unit executes itself (calls are checked apart) *)
    let native i =
      match i with
      | Inop _ | Ireturn _ | Ijumptable _ | Icall (_, Coq_inr _, _, _, _)
      | Itailcall (_, Coq_inr _, _) -> true
      (* addresses of globals and of the frame: hoisted by HWAddr *)
      | Iop (op, [], _, _) when Ursaarch.is_base op -> true
      | Iop (op, args, _, _) -> HWArch.tr_operation op args <> None || (fpu && HWArch.fpu_op op args <> None)
      | Icond (c, args, _, _) -> HWArch.tr_condition c args <> None
      | Iload _ | Istore _ -> mem
      | _ -> false in
    (* does the CFG of [f] have a cycle? *)
    let has_loop f =
      let state = Hashtbl.create 97 in  (* 1: on the DFS stack, 2: done *)
      let rec dfs n =
        match Hashtbl.find_opt state n with
        | Some 1 -> true
        | Some _ -> false
        | None ->
            Hashtbl.replace state n 1;
            let r = match PTree.get n f.fn_code with
              | Some i -> List.exists dfs (successors_instr i)
              | None -> false in
            Hashtbl.replace state n 2; r in
      dfs f.fn_entrypoint in
    let friendly f =
      size f <= hw_inline_max () && (!Ursaaux.option_hw_inline_loops || not (has_loop f))
      && PTree.fold (fun ok _ i -> ok && native i) f.fn_code true in
    (* is [c] reachable from itself? *)
    let recursive c =
      let seen = Hashtbl.create 17 in
      let rec reach x =
        match Hashtbl.find_opt funs x with
        | None -> false
        | Some f ->
            List.exists (fun y ->
                y = c || (not (Hashtbl.mem seen y) && (Hashtbl.replace seen y (); reach y)))
              (callees f) in
      reach c in
    (* [c] can be inlined, and so can everything it calls *)
    (* the size of [c] with its callees inlined, each call site
       counting: no function grows past 4 times -fhw-inline-size (a call
       tree inlined whole can be tens of thousands of instructions, and
       the unit's build time grows with it) *)
    let expanded = Hashtbl.create 17 in
    let exp_size c =
      match Hashtbl.find_opt expanded c, Hashtbl.find_opt funs c with
      | Some n, _ -> n
      | None, Some g ->
          let n = List.fold_left (fun n y ->
              n + (match Hashtbl.find_opt expanded y with Some m -> m | None -> 0))
              (size g) (callees g) in
          Hashtbl.replace expanded c n; n
      | None, None -> 0 in
    let memo = Hashtbl.create 17 in
    let rec ok c =
      match Hashtbl.find_opt memo c with
      | Some b -> b
      | None ->
          let b =
            not (Ursaaux.is_hardware_function c) &&
            match Hashtbl.find_opt funs c with
            | Some g -> friendly g && not (recursive c) && List.for_all ok (callees g)
                        && exp_size c <= 4 * hw_inline_max ()
            | None -> false in
          if not b && Sys.getenv_opt "URSA_HW_INLINE_DEBUG" <> None then begin
            let name = Camlcoq.extern_atom c in
            match Hashtbl.find_opt funs c with
            | None -> Printf.eprintf "hw-inline: %s: no definition\n" name
            | Some g ->
                let bad = PTree.fold (fun l pc i -> if native i then l else pc :: l) g.fn_code [] in
                Printf.eprintf "hw-inline: %s: size %d, loop %b, recursive %b, %d non-native instrs%s, callees not ok: %s\n"
                  name (size g) (has_loop g) (recursive c) (List.length bad)
                  (match bad with pc :: _ -> Printf.sprintf " (e.g. node %s)" (Int64.to_string (Camlcoq.P.to_int64 pc)) | [] -> "")
                  (String.concat ", " (List.map Camlcoq.extern_atom
                     (List.filter (fun x -> Hashtbl.find_opt memo x = Some false) (callees g))))
          end;
          if b && Sys.getenv_opt "URSA_HW_INLINE_DEBUG" <> None then
            Printf.eprintf "hw-inline: %s: inlined, size %d, expanded %d\n%!"
              (Camlcoq.extern_atom c) (size (Hashtbl.find funs c)) (exp_size c);
          Hashtbl.replace memo c b; b in
    let rec visit f =
      List.iter (fun c ->
          if not (Hashtbl.mem hw_inline_set c) && ok c then begin
            Hashtbl.replace hw_inline_set c ();
            match Hashtbl.find_opt funs c with Some g -> visit g | None -> ()
          end)
        (callees f) in
    (* a hardware function's own call sites take the same budget:
       smallest expansions first, until it is spent (the others stay
       calls) *)
    let root f =
      let budget = ref (4 * hw_inline_max () - size f) in
      let sites = List.filter ok (callees f) in
      (* a function is inlined at all its call sites or at none *)
      let cost c = exp_size c * List.length (List.filter ((=) c) sites) in
      let cs = List.stable_sort (fun a b -> compare (cost a) (cost b)) (List.sort_uniq compare sites) in
      List.iter (fun c ->
          let n = cost c in
          if Hashtbl.mem hw_inline_set c then budget := !budget - n
          else if n <= !budget then begin
            budget := !budget - n;
            Hashtbl.replace hw_inline_set c ();
            match Hashtbl.find_opt funs c with Some g -> visit g | None -> ()
          end else if Sys.getenv_opt "URSA_HW_INLINE_DEBUG" <> None then
            Printf.eprintf "hw-inline: %s: over the budget of its caller\n%!" (Camlcoq.extern_atom c))
        cs in
    Hashtbl.iter (fun id f -> if Ursaaux.is_hardware_function id then root f) funs
  end

let inlining_analysis (p: program) =
  hw_inline_analysis p;
  if !Clflags.option_finline && !Clflags.option_finline_functions_called_once then
    List.fold_left (fun io idg ->
        match idg with
        | fid, Gfun (Internal f) -> fun_inline_analysis fid io f
        | _, Gvar gv -> used_in_globvar io gv
        | _ -> io) empty_inlining_info p.prog_defs
  else
    empty_inlining_info

(* Test whether a function is static and called only once *)
let static_called_once id io =
  if !Clflags.option_finline_functions_called_once then
    C2C.atom_is_static id && call_count id io <= 1 && not (address_taken id io)
  else
    false

(* To be considered: heuristics based on size of function? *)

let should_inline (io: inlining_info) (id: ident) (f: coq_function) =
  if Ursaaux.is_hardware_function id then false
  else if Hashtbl.mem hw_inline_set id && not !Ursaaux.option_hw_fast then true
  else if !Clflags.option_finline then begin
    match C2C.atom_inline id with
    | C2C.Inline -> true
    | C2C.Noinline -> false
    | C2C.No_specifier -> static_called_once id io
  end else
    false
