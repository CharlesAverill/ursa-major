(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the GNU Lesser General Public License as        *)
(*  published by the Free Software Foundation, either version 2.1 of   *)
(*  the License, or  (at your option) any later version.               *)
(*  This file is also distributed under the terms of the               *)
(*  INRIA Non-Commercial License Agreement.                            *)
(*                                                                     *)
(* *********************************************************************)

(* Renaming of identifiers *)

open C
open Cutil

module StringSet = Set.Make(String)
module StringMap = Map.Make(String)

type rename_env = {
  re_id: ident IdentMap.t;
  re_public: ident StringMap.t;
  re_used: StringSet.t
}

let empty_env =
  { re_id = IdentMap.empty;
    re_public = StringMap.empty;
    re_used = StringSet.empty }

(* For public global identifiers, we must keep their names *)

let enter_public env id =
  try
    let id' = StringMap.find id.name env.re_public in
    { env with re_id = IdentMap.add id id' env.re_id }
  with Not_found ->
    { re_id = IdentMap.add id id env.re_id;
      re_public = StringMap.add id.name id env.re_public;
      re_used = StringSet.add id.name env.re_used }

(* For static or local identifiers, we make up a new name if needed *)
(* If the same identifier has already been declared,
   don't rename a second time *)

let rename_one env id =
  try
    (IdentMap.find id env.re_id, env)
  with Not_found ->
    let basename =
      if id.name = "" then Printf.sprintf "_%d" id.stamp else id.name in
    let newname =
      if not (StringSet.mem basename env.re_used) then basename else begin
        let rec find_name n =
          let s = Printf.sprintf "%s__%d" basename n in
          if StringSet.mem s env.re_used
          then find_name (n+1)
          else s
        in find_name 1
      end in
    let newid = {name = newname; stamp = id.stamp } in
    ( newid,
      { re_id = IdentMap.add id newid env.re_id;
        re_public = env.re_public;
        re_used = StringSet.add newname env.re_used } )

(* Ursa Major, -fwhole-program: the program is several files, each elaborated
   on its own, one after the other.  A public name is one thing in all of them
   ([enter_public]), a static or local one is not.  A structure or union that
   several files define has an identifier in each; [same] gives one of
   them, if the definitions are the same. *)

let same : ident IdentMap.t ref = ref IdentMap.empty

let rename env id =
  match IdentMap.find id !same with
  | exception Not_found -> rename_one env id
  | id1 ->
      let (id', env') = rename_one env id1 in
      (id', { env' with re_id = IdentMap.add id id' env'.re_id })

(* Monadic map to thread an environment *)

let rec mmap (f: rename_env -> 'a -> 'b * rename_env) env = function
  | [] -> ([], env)
  | hd :: tl ->
      let (hd', env1) = f env hd in
      let (tl', env2) = mmap f env1 tl in
      (hd' :: tl', env2)

(* Renaming *)

let ident env id =
  try
    let id = try IdentMap.find id !same with Not_found -> id in
    IdentMap.find id env.re_id
  with Not_found ->
    Diagnostics.fatal_error Diagnostics.no_loc "internal error: rename: %s__%d unbound"
      id.name id.stamp

let rec typ env = function
  | TPtr(ty, a) -> TPtr(typ env ty, a)
  | TArray(ty, sz, a) -> TArray(typ env ty, sz, a)
  | TFun(res, None, va, a) -> TFun(typ env res, None, va, a)
  | TFun(res, Some p, va, a) ->
      let (p', _) = mmap param env p in
      TFun(typ env res, Some p', va, a)
  | TNamed(id, a) -> TNamed(ident env id, a)
  | TStruct(id, a) -> TStruct(ident env id, a)
  | TUnion(id, a) -> TUnion(ident env id, a)
  | TEnum(id, a) -> TEnum(ident env id, a)
  | ty -> ty

and param env (id, ty) =
  if id.name = "" then
    ((id, typ env ty), env)
  else
    let (id', env') = rename env id in ((id', typ env' ty), env')

let field env f =
  { fld_name = f.fld_name;
    fld_typ = typ env f.fld_typ;
    fld_bitfield = f.fld_bitfield;
    fld_anonymous = f.fld_anonymous;  }

let constant env = function
  | CEnum(id, v) -> CEnum(ident env id, v)
  | cst -> cst

let rec exp env e =
  { edesc = exp_desc env e.edesc; etyp = typ env e.etyp }

and exp_desc env = function
  | EConst cst -> EConst(constant env cst)
  | ESizeof ty -> ESizeof(typ env ty)
  | EAlignof ty -> EAlignof(typ env ty)
  | EVar id -> EVar(ident env id)
  | EUnop(op, a) -> EUnop(op, exp env a)
  | EBinop(op, a, b, ty) -> EBinop(op, exp env a, exp env b, typ env ty)
  | EConditional(a, b, c) -> EConditional(exp env a, exp env b, exp env c)
  | ECast(ty, a) -> ECast(typ env ty, exp env a)
  | ECompound(ty, ie) -> ECompound(typ env ty, init env ie)
  | ECall(a, al) -> ECall(exp env a, List.map (exp env) al)

and init env = function
  | Init_single e -> Init_single(exp env e)
  | Init_array il -> Init_array (List.rev (List.rev_map (init env) il))
  | Init_struct(id, il) ->
      Init_struct(ident env id,
                  List.map (fun (f, i) -> (field env f, init env i)) il)
  | Init_union(id, f, i) ->
      Init_union(ident env id, field env f, init env i)

let optexp env = function
  | None -> None
  | Some a -> Some (exp env a)

let decl env (sto, id, ty, int) =
  let (id', env') = rename env id in
  ((sto,
    id',
    typ env' ty,
    match int with None -> None | Some i -> Some(init env' i)),
   env')

let asm_operand env (lbl, cstr, e) = (lbl, cstr, exp env e)

let rec stmt env s =
  { sdesc = stmt_desc env s.sdesc; sloc = s.sloc }

and stmt_desc env = function
  | Sskip -> Sskip
  | Sdo a -> Sdo (exp env a)
  | Sseq(s1, s2) -> Sseq(stmt env s1, stmt env s2)
  | Sif(a, s1, s2) -> Sif(exp env a, stmt env s1, stmt env s2)
  | Swhile(a, s) -> Swhile(exp env a, stmt env s)
  | Sdowhile(s, a) -> Sdowhile(stmt env s, exp env a)
  | Sfor(a1, a2, a3, s) ->
      Sfor(stmt env a1, exp env a2, stmt env a3, stmt env s)
  | Sbreak -> Sbreak
  | Scontinue -> Scontinue
  | Sswitch(a, s) -> Sswitch(exp env a, stmt env s)
  | Slabeled(lbl, s) -> Slabeled(slabel env lbl, stmt env s)
  | Sgoto lbl -> Sgoto lbl
  | Sreturn a -> Sreturn (optexp env a)
  | Sblock sl -> let (sl', _) = mmap stmt_or_decl env sl in Sblock sl'
  | Sdecl d -> assert false
  | Sasm(attr, txt, outputs, inputs, flags) ->
       Sasm(attr, txt,
            List.map (asm_operand env) outputs,
            List.map (asm_operand env) inputs,
            flags)

and stmt_or_decl env s =
  match s.sdesc with
  | Sdecl d ->
      let (d', env') = decl env d in
      ({ sdesc = Sdecl d'; sloc = s.sloc}, env')
  | _ ->
      (stmt env s, env)

and slabel env = function
  | Scase(e, n) -> Scase(exp env e, n)
  | sl -> sl

let fundef env f =
  let (name', env0) = rename env f.fd_name in
  let (params', env1) = mmap param env0 f.fd_params in
  let (locals', env2) = mmap decl env1 f.fd_locals in
  ( { fd_storage = f.fd_storage;
      fd_inline = f.fd_inline;
      fd_name = name';
      fd_attrib = f.fd_attrib;
      fd_ret = typ env0 f.fd_ret;
      fd_params = params';
      fd_vararg = f.fd_vararg;
      fd_locals = locals';
      fd_body = stmt env2 f.fd_body },
    env0 )

let enum env (id, v, opte) =
  let (id', env') = rename env id in
  ((id', v, optexp env' opte), env')

let rec globdecl env g =
  let (desc', env') = globdecl_desc env g.gdesc in
  ( { gdesc = desc'; gloc = g.gloc }, env' )

and globdecl_desc env = function
  | Gdecl d ->
      let (d', env') = decl env d in
      (Gdecl d', env')
  | Gfundef fd ->
      let (fd', env') = fundef env fd in
      (Gfundef fd', env')
  | Gcompositedecl(kind, id, attr) ->
      let (id', env') = rename env id in
      (Gcompositedecl(kind, id', attr), env')
  | Gcompositedef(kind, id, attr, members) ->
      (Gcompositedef(kind, ident env id, attr, List.map (field env) members),
       env)
  | Gtypedef(id, ty) ->
      let (id', env') = rename env id in
      (Gtypedef(id', typ env' ty), env')
  | Genumdef(id, attr, members) ->
      let (id', env') = rename env id in
      let (members', env'') = mmap enum env' members in
      (Genumdef(id', attr, members'), env'')
  | Gpragma s ->
      (Gpragma s, env)

let rec globdecls env accu = function
  | [] -> List.rev accu
  | dcl :: rem ->
      let (dcl', env') = globdecl env dcl in
      globdecls env' (dcl' :: accu) rem

(* Reserve names of builtins *)

let reserve_builtins () =
  List.fold_left enter_public empty_env (Env.initial_identifiers())

(* Reserve global declarations with public visibility *)

let rec reserve_public env = function
  | [] -> env
  | dcl :: rem ->
      let env' =
        match dcl.gdesc with
        | Gdecl(sto, id, _, _) ->
            begin match sto with
            | Storage_default | Storage_extern -> enter_public env id
            | Storage_static -> env
            | _ -> assert false
            end
        | Gfundef f ->
            begin match f.fd_storage with
            | Storage_default | Storage_extern -> enter_public env f.fd_name
            | Storage_static -> env
            | _ -> assert false
            end
        | _ -> env in
      reserve_public env' rem

(* Which structures and unions are the same.  Two definitions are if they have
   the same tag, and the same fields with the same types, where a
   structure in a type is the same if... : the coarsest such partition, by
   refinement.  An incomplete structure is the only complete one with its tag,
   if there is only one. *)

let merge_composites (p: globdecl list) : ident IdentMap.t =
  let defs = Hashtbl.create 97 and incomplete = Hashtbl.create 97
  and named = Hashtbl.create 97 in
  let order = ref [] in
  List.iter (fun g -> match g.gdesc with
    | Gcompositedef(k, id, a, m) ->
        if not (Hashtbl.mem defs id) then order := id :: !order;
        Hashtbl.replace defs id (k, a, m)
    | Gcompositedecl(k, id, _) -> Hashtbl.replace incomplete id k
    | Gtypedef(id, ty) -> Hashtbl.replace named id ty
    | _ -> ()) p;
  let order = List.rev !order in
  let cls : (ident, int) Hashtbl.t = Hashtbl.create 97 in
  let kind id = match Hashtbl.find_opt defs id with
    | Some (k, _, _) -> Some k | None -> Hashtbl.find_opt incomplete id in
  (* the classes of the complete ones with a tag *)
  let of_tag : (struct_or_union option * string, int list) Hashtbl.t = Hashtbl.create 97 in
  let count () =
    Hashtbl.reset of_tag;
    List.iter (fun id ->
      let key = (kind id, id.name) in
      let l = Option.value ~default:[] (Hashtbl.find_opt of_tag key) in
      let c = Hashtbl.find cls id in
      if not (List.mem c l) then Hashtbl.replace of_tag key (c :: l)) order in
  let the_only id =
    if id.name = "" then None else
    match Hashtbl.find_opt of_tag (kind id, id.name) with Some [c] -> Some c | _ -> None in
  (* a type as a value that can be compared: no stamps, no names of
     parameters, typedefs expanded *)
  let tag id = match Hashtbl.find_opt cls id with
    | Some c -> string_of_int c
    | None -> match the_only id with
        | Some c -> string_of_int c
        | None -> if id.name = "" then Printf.sprintf "?%d" id.stamp else "?" ^ id.name in
  let none = { name = ""; stamp = 0 } in
  let rec ty t = match t with
    | TPtr(t, a) -> TPtr(ty t, a)
    | TArray(t, n, a) -> TArray(ty t, n, a)
    | TFun(r, ps, v, a) -> TFun(ty r, Option.map (List.map (fun (_, t) -> (none, ty t))) ps, v, a)
    | TNamed(id, a) ->
        (match Hashtbl.find_opt named id with
         | Some t -> TFun(ty t, None, false, a)     (* any pair of a type and attributes *)
         | None -> TNamed({ id with stamp = 0 }, a))
    | TStruct(id, a) -> TStruct({ name = tag id; stamp = 0 }, a)
    | TUnion(id, a) -> TUnion({ name = tag id; stamp = 0 }, a)
    | TEnum(id, a) -> TEnum({ id with stamp = 0 }, a)
    | t -> t in
  let refine key =
    let num = Hashtbl.create 97 in
    let l = List.map (fun id ->
      let k = key id in
      match Hashtbl.find_opt num k with
      | Some n -> (id, n)
      | None -> let n = Hashtbl.length num in Hashtbl.add num k n; (id, n)) order in
    List.iter (fun (id, n) -> Hashtbl.replace cls id n) l;
    count ();
    Hashtbl.length num in
  let signature id =
    let (k, a, m) = Hashtbl.find defs id in
    (* a string: the generic hash looks only at a part of a big value *)
    Marshal.to_string
      ((try Hashtbl.find cls id with Not_found -> 0), k, id.name, a,
       List.map (fun f -> (f.fld_name, ty f.fld_typ, f.fld_bitfield, f.fld_anonymous)) m)
      [Marshal.No_sharing] in
  let rec loop n = let n' = refine signature in if n' <> n then loop n' in
  loop (refine (fun id -> Marshal.to_string (kind id, id.name) [Marshal.No_sharing]));
  let first = Hashtbl.create 97 in
  List.iter (fun id ->
    let c = Hashtbl.find cls id in
    if not (Hashtbl.mem first c) then Hashtbl.add first c id) order;
  let add id r m = if r = id then m else IdentMap.add id r m in
  let m = List.fold_left (fun m id -> add id (Hashtbl.find first (Hashtbl.find cls id)) m)
      IdentMap.empty order in
  (* incomplete ones with a tag, and no complete one: one of them *)
  let inc = Hashtbl.create 97 in
  Hashtbl.fold (fun id k m ->
    if Hashtbl.mem defs id then m else
    match the_only id with
    | Some c -> add id (Hashtbl.find first c) m
    | None ->
        if id.name = "" || Hashtbl.mem of_tag (Some k, id.name) then m else
        match Hashtbl.find_opt inc (k, id.name) with
        | Some r -> add id r m
        | None -> Hashtbl.add inc (k, id.name) id; m) incomplete m

(* Rename the program *)

(* [globdecls], and the environment after it *)
let globdecls_env env p =
  let (p', env') = List.fold_left (fun (l, env) g ->
    let (g', env') = globdecl env g in (g' :: l, env')) ([], env) p in
  (List.rev p', env')

(* [extern T a[]] in one file, [T a[10]] in another: C says that the type of [a]
   in the program has the size (6.2.7).  CompCert's linker wants the same type
   in both. *)
let array_sizes p =
  let size = Hashtbl.create 97 in
  let public sto = sto <> Storage_static in
  List.iter (fun g -> match g.gdesc with
    | Gdecl(sto, id, TArray(_, Some n, _), _) when public sto ->
        Hashtbl.replace size id.name n
    | _ -> ()) p;
  fun g -> match g.gdesc with
    | Gdecl(sto, id, TArray(t, None, a), None) when public sto && Hashtbl.mem size id.name ->
        { g with gdesc = Gdecl(sto, id, TArray(t, Some (Hashtbl.find size id.name), a), None) }
    | _ -> g

let files ps =
  let ps = List.map (List.map (array_sizes (List.concat ps))) ps in
  let all = List.concat ps in
  same := merge_composites all;
  (* In each file, of the definitions that are the same keep the first, and of
     the declarations the first, if it is before the definition: a later one
     would make the structure incomplete again. *)
  let once p =
    let seen = Hashtbl.create 97 and defined = Hashtbl.create 97 in
    let rep id = try IdentMap.find id !same with Not_found -> id in
    List.filter (fun g -> match g.gdesc with
      | Gcompositedecl(_, id, _) ->
          let id = rep id in
          not (Hashtbl.mem seen id) && (Hashtbl.add seen id (); true)
      | Gcompositedef(_, id, _, _) ->
          let id = rep id in
          not (Hashtbl.mem defined id) &&
          (Hashtbl.replace seen id (); Hashtbl.add defined id (); true)
      | _ -> true) p in
  let (ps', _) = List.fold_left (fun (l, env) p ->
      let (p', env') = globdecls_env env (once p) in (p' :: l, env'))
    ([], reserve_public (reserve_builtins()) all) ps in
  same := IdentMap.empty;
  List.rev ps'

let program p =
  globdecls
    (reserve_public (reserve_builtins()) p)
    [] p
