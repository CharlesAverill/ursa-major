(* Ursa Major: small data inside the unit (docs/local-memory.md), a
   prototype for measurements.  NOT PROVED, off by default:

   -fhw-frame-regs=N  the arrays of a hardware function's own frame become
                      registers (at most N in all), if no address of the frame
                      escapes ([frame]);
   -fhw-tables=N      loads from const globals of at most N bytes become table
                      lookups in the unit's logic ([tables]).

   Both are rewritings of RTL, used by HWLocal.  Every fact that they use is
   one that a checker could have: the abstract values of CompCert's
   ValueAnalysis (proved sound), and the ranges of integer registers, which
   are an inductive invariant ([ranges]).  x86 only: the other CPUs have a
   file that does nothing. *)

[@@@ocaml.warning "-4-9-27-44-45"]
open Maps
open RTL
open Op
open AST
module P = Camlcoq.P
module Z = Camlcoq.Z
module VD = ValueDomain

let frame_words = ref 0     (* -fhw-frame-regs=N *)
let table_bytes = ref 0     (* -fhw-tables=N *)
let debug = Sys.getenv_opt "URSA_LOCAL_DEBUG" <> None
let name = ref ""
let say fmt = Printf.ksprintf (fun s -> if debug then prerr_endline ("hw-local: " ^ s)) fmt

exception No of string
let no fmt = Printf.ksprintf (fun s -> raise (No s)) fmt

(* ---------- building code ---------- *)

type builder = { mutable code: code; mutable node: P.t; mutable reg: P.t }

let builder (f: coq_function) =
  { code = f.fn_code; node = P.succ (max_pc_function f); reg = P.succ (max_reg_function f) }
let fresh b = let r = b.reg in b.reg <- P.succ r; r

(* The instructions [l] (each a function of its successor) at node [n], then [s]. *)
let put b n l s =
  let rec go n = function
    | [] -> b.code <- PTree.set n (Inop s) b.code
    | [i] -> b.code <- PTree.set n (i s) b.code
    | i :: l ->
        let m = b.node in
        b.node <- P.succ m; b.code <- PTree.set n (i m) b.code; go m l in
  go n l

let ci n = Integers.Int.repr (Z.of_sint n)
let op o args r s = Iop (o, args, r, s)

(* ---------- abstract values ---------- *)

let aval an n r = match PMap.get n an with
  | ValueDomain.VA.Bot -> VD.Vbot
  | ValueDomain.VA.State (ae, _) -> VD.AE.get r ae

let reached an n = match PMap.get n an with ValueDomain.VA.Bot -> false | _ -> true

let address an n a args =
  VD.aptr_of_aval (ValueAOp.eval_static_addressing a (List.map (aval an n) args))

(* [r] may hold a pointer to the frame *)
let of_frame an n r = match aval an n r with
  | VD.Ptr p | VD.Ifptr p -> not (VD.pincl p VD.Nonstack)
  | _ -> false

let ofs_of o = Z.to_int (Integers.Ptrofs.signed o)

(* ---------- ranges of integer registers ----------

   A forward analysis: register -> [lo, hi], as signed numbers; and, under the
   key [-r], the range of the offset if [r] is an address of the frame.  A branch on
   a comparison with a constant, or with a register whose range is known,
   narrows them.  Widening goes to the next constant of the function's
   comparisons.  The result is an invariant that one pass can check. *)

module IM = Map.Make (Int)
let min32 = - 0x80000000 and max32 = 0x7fffffff
let big = 1 lsl 40

let ranges (f: coq_function) an =
  let i32 (lo, hi) = if lo >= min32 && hi <= max32 then Some (lo, hi) else None in
  let i64 (lo, hi) = if lo > -big && hi < big then Some (lo, hi) else None in
  let add (a, b) (c, d) = (a + c, b + d) in
  let mul (a, b) k = if abs k > 1 lsl 20 then (-big, big) else if k >= 0 then (a * k, b * k) else (b * k, a * k) in
  let bits x = let rec go k = if x < 1 lsl k then k else go (k + 1) in go 0 in
  let int n = Z.to_int (Integers.Int.signed n) in
  let long n = Z.to_int64 (Integers.Int64.signed n) in
  let small n = let n = long n in
    if Int64.compare (Int64.abs n) (Int64.of_int big) < 0 && n <> Int64.min_int then Some (Int64.to_int n) else None in
  let eval k o args =
    let g r = IM.find_opt (P.to_int r) k in
    let (let*) = Option.bind in
    let nonneg r = match g r with Some (lo, hi) when lo >= 0 -> Some (lo, hi) | _ -> None in
    let addr fit a args = match a, args with
      | Aindexed c, [x] -> let* x = g x in fit (add x (let c = Z.to_int c in (c, c)))
      | Aindexed2 c, [x; y] -> let* x = g x in let* y = g y in fit (add (add x y) (let c = Z.to_int c in (c, c)))
      | Ascaled (sc, c), [x] -> let* x = g x in fit (add (mul x (Z.to_int sc)) (let c = Z.to_int c in (c, c)))
      | Aindexed2scaled (sc, c), [x; y] ->
          let* x = g x in let* y = g y in fit (add x (add (mul y (Z.to_int sc)) (let c = Z.to_int c in (c, c))))
      | _ -> None in
    let shr k (a, b) = (a asr k, b asr k) in
    let sp r = IM.find_opt (- P.to_int r) k in
    (* an address of the frame *)
    let frame_addr = match o, args with
      | Omove, [x] -> sp x
      | Oleal (Ainstack c), [] -> let c = Z.to_int c in Some (c, c)
      | Oleal (Aindexed c), [x] -> let* x = sp x in let c = Z.to_int c in i64 (add x (c, c))
      | Oaddlimm n, [x] -> let* x = sp x in let* n = small n in i64 (add x (n, n))
      | Oleal (Aindexed2 c), [x; y] ->
          let c = Z.to_int c in
          (match sp x, g y, sp y, g x with
           | Some x, Some y, _, _ | _, _, Some x, Some y -> i64 (add (add x y) (c, c)) | _ -> None)
      | Oleal (Aindexed2scaled (sc, c)), [x; y] ->
          let* x = sp x in let* y = g y in i64 (add x (add (mul y (Z.to_int sc)) (let c = Z.to_int c in (c, c))))
      | _ -> None in
    if frame_addr <> None then `Frame (Option.get frame_addr) else
    let num = match o, args with
    | Osubl, [x; y] when sp x <> None && sp y <> None ->
        let* x = sp x in let* (a, b) = sp y in i64 (add x (-b, -a))
    | Omove, [x] -> g x
    | Ointconst n, [] -> Some (int n, int n)
    | Olongconst n, [] -> let* n = small n in Some (n, n)
    | Olea a, _ -> addr i32 a args
    | Oleal a, _ -> addr i64 a args
    | Oaddlimm n, [x] -> let* x = g x in let* n = small n in i64 (add x (n, n))
    | Osub, [x; y] -> let* x = g x in let* (a, b) = g y in i32 (add x (-b, -a))
    | Osubl, [x; y] -> let* x = g x in let* (a, b) = g y in i64 (add x (-b, -a))
    | Oneg, [x] -> let* (a, b) = g x in i32 (-b, -a)
    | Omulimm n, [x] -> let* x = g x in i32 (mul x (int n))
    | Omullimm n, [x] -> let* x = g x in let* n = small n in i64 (mul x n)
    | Oandimm n, [x] when int n >= 0 ->
        Some (0, match g x with Some (lo, hi) when lo >= 0 -> min hi (int n) | _ -> int n)
    | Oandlimm n, [x] ->
        let* n = small n in if n < 0 then None else Some (0, match g x with Some (lo, hi) when lo >= 0 -> min hi n | _ -> n)
    | (Oand | Oandl), [x; y] ->
        (match nonneg x, nonneg y with
         | Some (_, a), Some (_, b) -> Some (0, min a b) | Some (_, a), None | None, Some (_, a) -> Some (0, a) | _ -> None)
    | (Oor | Oxor | Oorl | Oxorl), [x; y] ->
        let* (_, a) = nonneg x in let* (_, b) = nonneg y in Some (0, 1 lsl bits (max a b) - 1)
    | (Oorimm n | Oxorimm n), [x] when int n >= 0 -> let* (_, a) = nonneg x in Some (0, 1 lsl bits (max a (int n)) - 1)
    | Oshlimm n, [x] when int n < 20 -> let* x = g x in i32 (mul x (1 lsl int n))
    | Oshllimm n, [x] when int n < 20 -> let* x = g x in i64 (mul x (1 lsl int n))
    | Oshrimm n, [x] -> Some (shr (int n) (Option.value (g x) ~default:(min32, max32)))
    | Oshruimm n, [x] when int n > 0 -> Some (match nonneg x with Some x -> shr (int n) x | None -> (0, (1 lsl (32 - int n)) - 1))
    | Oshruimm n, [x] -> g x
    | Oshrlimm n, [x] -> let* x = g x in Some (shr (int n) x)
    | Oshrluimm n, [x] -> (match nonneg x with Some x -> Some (shr (int n) x) | None when int n >= 32 -> Some (0, (1 lsl (64 - int n)) - 1) | None -> None)
    | Ocast8unsigned, [x] -> Some (match g x with Some (lo, hi) when lo >= 0 && hi < 256 -> (lo, hi) | _ -> (0, 255))
    | Ocast16unsigned, [x] -> Some (match g x with Some (lo, hi) when lo >= 0 && hi < 65536 -> (lo, hi) | _ -> (0, 65535))
    | Ocast8signed, [x] -> Some (match g x with Some (lo, hi) when lo >= -128 && hi < 128 -> (lo, hi) | _ -> (-128, 127))
    | Ocast16signed, [x] -> Some (match g x with Some (lo, hi) when lo >= -32768 && hi < 32768 -> (lo, hi) | _ -> (-32768, 32767))
    | Ocast32signed, [x] -> Some (Option.value (g x) ~default:(min32, max32))
    | Ocast32unsigned, [x] -> Some (Option.value (nonneg x) ~default:(0, 0xffffffff))
    | Olowlong, [x] -> let* x = g x in i32 x
    | Ocmp _, _ -> Some (0, 1)
    | Osel _, x :: y :: _ -> let* (a, b) = g x in let* (c, d) = g y in Some (min a c, max b d)
    | _ -> None in
    (match num with Some v -> `Num v | None -> `Unknown) in
  let forget r k = IM.remove (P.to_int r) (IM.remove (- P.to_int r) k) in
  let transfer n i k =
    let set r v = match v with
      | Some v -> IM.add (P.to_int r) v (forget r k)
      | None -> forget r k in
    match i with
    | Iop (o, args, r, _) ->
        (match eval k o args with
         | `Num v -> set r (Some v)
         | `Frame v -> IM.add (- P.to_int r) v (forget r k)
         | `Unknown -> forget r k)
    | Iload (Mint8unsigned, _, _, r, _) -> set r (Some (0, 255))
    | Iload (Mint8signed, _, _, r, _) -> set r (Some (-128, 127))
    | Iload (Mint16unsigned, _, _, r, _) -> set r (Some (0, 65535))
    | Iload (Mint16signed, _, _, r, _) -> set r (Some (-32768, 32767))
    | i -> List.fold_left (fun k r -> forget r k) k (Ursunroll.defs i) in
  (* what a comparison says of its registers; None: the branch is not taken *)
  let narrow k c args yes =
    let open Integers in
    let restrict r (lo, hi) k =
      let (a, b) = Option.value (IM.find_opt r k) ~default:(min_int, max_int) in
      let a = max a lo and b = min b hi in
      if a > b then None
      else Some (if a > -big && b < big then IM.add r (a, b) k else k) in
    let one signed (tlo, thi) cmp r (lo, hi) k =
      (* r cmp some number of [lo, hi] *)
      let full = (tlo, thi) in
      let known = IM.find_opt r k in
      let signed = signed || (match known with Some (a, _) -> a >= 0 | None -> false) in
      if signed then
        let k = match known with None -> IM.add r full k | Some _ -> k in
        match cmp with
        | Clt -> restrict r (min_int, hi - 1) k | Cle -> restrict r (min_int, hi) k
        | Cgt -> restrict r (lo + 1, max_int) k | Cge -> restrict r (lo, max_int) k
        | Ceq -> restrict r (lo, hi) k
        | Cne -> (match known with
            | Some (a, b) when lo = hi && a = lo -> restrict r (a + 1, b) k
            | Some (a, b) when lo = hi && b = lo -> restrict r (a, b - 1) k
            | _ -> Some k)
      else if lo < 0 then Some k
      else match cmp with
        | Clt -> restrict r (0, hi - 1) k | Cle -> restrict r (0, hi) k
        | Ceq -> restrict r (lo, hi) k
        | _ -> Some k in
    let t32 = (min32, max32) and t64 = (-big + 1, big - 1) in
    let cmpc c = if yes then c else negate_comparison c in
    let imm signed t c r n = one signed t (cmpc c) (P.to_int r) (n, n) k in
    let two signed t c x y =
      let c = cmpc c in
      let x = P.to_int x and y = P.to_int y in
      let x, y, signed = if IM.mem (- x) k && IM.mem (- y) k then - x, - y, true else x, y, signed in
      let gx = IM.find_opt x k and gy = IM.find_opt y k in
      let k1 = match gy with Some v when signed || fst v >= 0 -> one signed t c x v k | _ -> Some k in
      match k1, gx with
      | Some k1, Some v when signed || fst v >= 0 -> one signed t (swap_comparison c) y v k1
      | k1, _ -> k1 in
    match c, args with
    | Ccompimm (c, n), [r] -> imm true t32 c r (int n)
    | Ccompuimm (c, n), [r] -> if int n >= 0 then imm false t32 c r (int n) else Some k
    | Ccomplimm (c, n), [r] -> (match small n, IM.find_opt (P.to_int r) k with Some n, Some _ -> imm true t64 c r n | _ -> Some k)
    | Ccompluimm (c, n), [r] -> (match small n with Some n when n >= 0 -> imm false t64 c r n | _ -> Some k)
    | Ccomp c, [x; y] -> two true t32 c x y
    | Ccompu c, [x; y] -> two false t32 c x y
    | Ccompl c, [x; y] when IM.mem (P.to_int x) k && IM.mem (P.to_int y) k -> two true t64 c x y
    | Ccomplu c, [x; y] -> two false t64 c x y
    | _ -> Some k in
  let marks =
    let l = ref [min32; -32768; -128; -1; 0; 1; 127; 255; 32767; 65535; max32] in
    let add n = l := (n - 1) :: n :: (n + 1) :: !l in
    let cond = function
      | Ccompimm (_, n) | Ccompuimm (_, n) -> add (int n)
      | Ccomplimm (_, n) | Ccompluimm (_, n) -> Option.iter add (small n)
      | _ -> () in
    PTree.fold (fun () _ i -> match i with
        | Icond (c, _, _, _) | Iop ((Ocmp c | Osel (c, _)), _, _, _) -> cond c
        | Iop (Ointconst n, _, _, _) -> add (int n)
        | _ -> ()) f.fn_code ();
    List.sort_uniq compare !l in
  let widen (a, b) (c, d) =
    let lo = if c >= a then a else List.fold_left (fun m x -> if x <= c then x else m) (-big) marks in
    let hi = if d <= b then b else (match List.find_opt (fun x -> x >= d) marks with Some x -> x | None -> big) in
    if lo > -big && hi < big then Some (lo, hi) else None in
  let inn : (int, (int * int) IM.t) Hashtbl.t = Hashtbl.create 997 in
  let visits = Hashtbl.create 997 in
  let work = Queue.create () and queued = Hashtbl.create 97 in
  let push n = if not (Hashtbl.mem queued n) then begin Hashtbl.replace queued n (); Queue.add n work end in
  let flow s k =
    let s = P.to_int s in
    match Hashtbl.find_opt inn s with
    | None -> Hashtbl.replace inn s k; push s
    | Some k0 ->
        let changed = ref false in
        let k' = IM.merge (fun r x y -> match x, y with
            | Some (a, b), Some (c, d) when c >= a && d <= b -> Some (a, b)
            | Some x, Some y ->
                changed := true;
                let v = 1 + Option.value (Hashtbl.find_opt visits (s, r)) ~default:0 in
                Hashtbl.replace visits (s, r) v;
                if v > 2000 then None else if v > 17 then widen x y
                else Some (min (fst x) (fst y), max (snd x) (snd y))
            | Some _, None -> changed := true; None
            | None, _ -> None) k0 k in
        if !changed then begin Hashtbl.replace inn s k'; push s end in
  Hashtbl.replace inn (P.to_int f.fn_entrypoint) IM.empty;
  push (P.to_int f.fn_entrypoint);
  while not (Queue.is_empty work) do
    let n = Queue.pop work in
    Hashtbl.remove queued n;
    let k = Hashtbl.find inn n in
    match PTree.get (P.of_int n) f.fn_code with
    | None -> ()
    | Some (Icond (c, args, s1, s2)) ->
        Option.iter (flow s1) (narrow k c args true);
        Option.iter (flow s2) (narrow k c args false)
    | Some i -> let k = transfer n i k in List.iter (fun s -> flow s k) (successors_instr i)
  done;
  (fun n -> Option.value (Hashtbl.find_opt inn n) ~default:IM.empty), eval

(* ---------- the frame ---------- *)

(* Where an access goes in the frame: a constant offset; [o + sc * r], with
   a register [r] of 64 bits in a range; an address between two offsets. *)
type place = Const of int | Index of int * int * P.t * int * int | Within of int * int

type kind = K32 | K64 | KF32 | KF64
let kind_of = function
  | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32 -> K32
  | Mint64 -> K64 | Mfloat32 -> KF32 | Mfloat64 -> KF64
  | Many32 | Many64 -> no "an access of any type"
let size ch = Z.to_int (Memdata.size_chunk ch)

(* A region of the frame that becomes registers: its first byte, its slots
   of [s] bytes each. *)
type region = { base: int; s: int; k: kind; slots: P.t array }

let place an rg eval sz z n a args =
  let v = aval an n in
  let anywhere = match eval (rg (P.to_int n)) (Oleal a) args with
    | `Frame (lo, hi) when lo <= sz - z && hi >= 0 -> Within (max 0 lo, min (sz - z) hi)
    | _ -> Within (0, sz - z) in
  let index o sc r =
    match IM.find_opt (P.to_int r) (rg (P.to_int n)) with
    | Some (lo, hi) -> Index (o, sc, r, lo, hi)
    | None -> anywhere in
  match address an n a args with
  | VD.Stk o -> Some (Const (ofs_of o))
  | VD.Stack ->
      Some (match a, args with
          | Aindexed2scaled (sc, o), [b; r] ->
              (match v b with VD.Ptr (VD.Stk c) -> index (ofs_of c + Z.to_int o) (Z.to_int sc) r | _ -> anywhere)
          | Aindexed2 o, [b; r] ->
              (match v b, v r with
               | VD.Ptr (VD.Stk c), _ -> index (ofs_of c + Z.to_int o) 1 r
               | _, VD.Ptr (VD.Stk c) -> index (ofs_of c + Z.to_int o) 1 b
               | _ -> anywhere)
          | _ -> anywhere)
  | VD.Ptop -> no "an access through an unknown pointer at %d" (P.to_int n)
  | _ -> None

(* Copies of structures from or to the frame, piece by piece. *)
let expand_copies an (f: coq_function) : coq_function =
  let b = builder f in
  let any = ref false in
  PTree.fold (fun () n i -> match i with
      | Ibuiltin (EF_memcpy (sz, al), [dst; src], _, s) when reached an n ->
          let frame = function
            | BA_addrstack _ -> true | BA r -> of_frame an n r | _ -> false in
          if frame dst || frame src then begin
            let sz = Z.to_int sz and al = min 8 (Z.to_int al) in
            if sz > 1024 then no "a copy of %d bytes" sz;
            let at o = function
              | BA_addrstack c -> (Ainstack (Integers.Ptrofs.add c (Integers.Ptrofs.repr (Z.of_sint o))), [])
              | BA_addrglobal (id, c) -> (Aglobal (id, Integers.Ptrofs.add c (Integers.Ptrofs.repr (Z.of_sint o))), [])
              | BA r -> (Aindexed (Z.of_sint o), [r])
              | _ -> no "a copy with an unusual address" in
            let rec pieces o =
              if o >= sz then [] else
                let z = if al >= 8 && sz - o >= 8 then 8 else if al >= 4 && sz - o >= 4 then 4
                  else if al >= 2 && sz - o >= 2 then 2 else 1 in
                let ch = match z with 8 -> Mint64 | 4 -> Mint32 | 2 -> Mint16unsigned | _ -> Mint8unsigned in
                let t = fresh b in
                let (a1, l1) = at o src and (a2, l2) = at o dst in
                (fun s -> Iload (ch, a1, l1, t, s)) :: (fun s -> Istore (ch, a2, l2, t, s)) :: pieces (o + z) in
            put b n (pieces 0) s; any := true
          end
      | _ -> ()) f.fn_code ();
  if !any then { f with fn_code = b.code } else f

let callee = function
  | Datatypes.Coq_inr id -> Camlcoq.extern_atom id
  | _ -> "a pointer"

let escapes an (f: coq_function) =
  let fr n r = of_frame an n r in
  let rec arg n = function
    | BA r -> fr n r | BA_addrstack _ | BA_loadstack _ -> true
    | BA_splitlong (a, b) | BA_addptr (a, b) -> arg n a || arg n b
    | _ -> false in
  PTree.fold (fun () n i ->
      if reached an n then match i with
        | Istore (_, _, _, src, _) when fr n src -> no "the address is stored"
        | Icall (_, ros, args, _, _) | Itailcall (_, ros, args) when List.exists (fr n) args ->
            no "the address is passed to %s" (callee ros)
        | Ibuiltin (ef, args, _, _) when List.exists (arg n) args -> no "the address is passed to a builtin"
        | Ireturn (Some r) when fr n r -> no "the address is returned"
        | _ -> ()) f.fn_code ()

(* [r] := the value of the slots lo .. hi at index [i] (a 32-bit register) *)
let select b ty (slots: P.t array) lo hi i dst =
  let code = ref [] in
  let add i = code := i :: !code in
  let rec bits k = if 1 lsl k > hi then k else bits (k + 1) in
  let rec go a k =    (* slots a .. a + 2^k - 1 *)
    if a > hi || a + (1 lsl k) <= lo then None
    else if k = 0 then Some slots.(a)
    else match go a (k - 1), go (a + (1 lsl (k - 1))) (k - 1) with
      | Some x, Some y ->
          let r = fresh b in
          add (op (Osel (Cmasknotzero (ci (1 lsl (k - 1))), ty)) [y; x; i] r); Some r
      | Some x, None | None, Some x -> Some x
      | None, None -> None in
  (match go 0 (bits 0) with
   | Some r -> add (op Omove [r] dst)
   | None -> no "an index that is never in range");
  List.rev !code

let ty_of = function K32 -> Tint | K64 -> Tlong | KF32 -> Tsingle | KF64 -> Tfloat

let log2 s = match s with 1 -> 0 | 2 -> 1 | 4 -> 2 | _ -> 3

(* the byte offset from the region's start, in a 32-bit register *)
let byte_offset b g a args = function
  | Const _ -> assert false
  | Index (o, sc, r, _, _) ->
      let t = fresh b and d = fresh b in
      [op Olowlong [r] t; op (Olea (Ascaled (Z.of_sint sc, Z.of_sint (o - g.base)))) [t] d], d
  | Within _ ->
      let p = fresh b and q = fresh b and d = fresh b and t = fresh b in
      [op (Oleal a) args p; op (Oleal (Ainstack (Integers.Ptrofs.repr (Z.of_sint g.base)))) [] q;
       op Osubl [p; q] d; op Olowlong [d] t], t

(* the slot's index, and the slots that it can be *)
let slot_index b g a args pl =
  let n = Array.length g.slots in
  let clip lo hi = (max 0 lo, min (n - 1) hi) in
  match pl with
  | Index (o, sc, r, lo, hi) when sc mod g.s = 0 && (o - g.base) mod g.s = 0 ->
      let m = sc / g.s and k = (o - g.base) / g.s in
      let t = fresh b in
      let first = op Olowlong [r] t in
      let l, i = if m = 1 && k = 0 then [first], t
        else let d = fresh b in [first; op (Olea (Ascaled (Z.of_sint m, Z.of_sint k))) [t] d], d in
      l, i, clip (lo * m + k) (hi * m + k)
  | _ ->
      let l, d = byte_offset b g a args pl in
      let i = fresh b in
      let lo, hi = match pl with
        | Index (o, sc, _, lo, hi) -> clip ((o + sc * lo - g.base) / g.s) ((o + sc * hi - g.base) / g.s)
        | Within (lo, hi) -> clip ((lo - g.base) / g.s) ((hi - g.base) / g.s)
        | _ -> (0, n - 1) in
      l @ [op (Oshruimm (ci (log2 g.s))) [d] i], i, (lo, hi)

let narrow_load ch = match ch with
  | Mint8signed -> Ocast8signed | Mint8unsigned -> Ocast8unsigned
  | Mint16signed -> Ocast16signed | Mint16unsigned -> Ocast16unsigned | _ -> Omove
let zero_ext z = match z with 1 -> Ocast8unsigned | 2 -> Ocast16unsigned | _ -> Omove

let load b g ch a args pl dst =
  let z = size ch in
  if z = g.s then
    match pl with
    | Const o -> [op (narrow_load ch) [g.slots.((o - g.base) / g.s)] dst]
    | _ ->
        let l, i, (lo, hi) = slot_index b g a args pl in
        let t = fresh b in
        l @ select b (ty_of g.k) g.slots lo hi i t @ [op (narrow_load ch) [t] dst]
  else if z > g.s then
    match pl with
    | Const o when g.k = K32 ->
        let k = (o - g.base) / g.s and m = z / g.s in
        let long = z = 8 in
        let part j =
          let r = g.slots.(k + j) and sh = 8 * g.s * j in
          if long then begin
            let e = fresh b and t = fresh b in
            [op Ocast32unsigned [r] e; op (if sh = 0 then Omove else Oshllimm (ci sh)) [e] t], t
          end else begin
            let t = fresh b in [op (if sh = 0 then Omove else Oshlimm (ci sh)) [r] t], t
          end in
        let rec sum j l acc =
          if j = m then l, acc else
            let (l', t) = part j in
            let r = fresh b in sum (j + 1) (l @ l' @ [op (if long then Oorl else Oor) [acc; t] r]) r in
        let (l0, t0) = part 0 in
        let (l, r) = sum 1 l0 t0 in
        l @ [op (narrow_load ch) [r] dst]
    | _ -> no "a wide access at a variable index"
  else begin
    (* part of a slot *)
    let w = fresh b in
    let get, shift = match pl with
      | Const o ->
          let d = o - g.base in
          [op Omove [g.slots.(d / g.s)] w], `C (8 * (d mod g.s))
      | _ ->
          let l, i, (lo, hi) = slot_index b { g with s = g.s } a args pl in
          let l2, d = byte_offset b g a args pl in
          let m = fresh b and sh = fresh b in
          l @ select b (ty_of g.k) g.slots lo hi i w
          @ l2 @ [op (Oandimm (ci (g.s - 1))) [d] m; op (Oshlimm (ci 3)) [m] sh], `R sh in
    let t = fresh b in
    let sh = match g.k, shift with
      | K64, `C k -> [op (Oshrluimm (ci k)) [w] t] | K64, `R r -> [op Oshrlu [w; r] t]
      | _, `C k -> [op (Oshruimm (ci k)) [w] t] | _, `R r -> [op Oshru [w; r] t] in
    let u = fresh b in
    get @ sh @ [op (if g.k = K64 then Olowlong else Omove) [t] u; op (narrow_load ch) [u] dst]
  end

(* slot[i] := v, for i in lo .. hi *)
let write b g lo hi i v =
  List.init (hi - lo + 1) (fun j ->
      let r = g.slots.(lo + j) in
      op (Osel (Ccompuimm (Integers.Ceq, ci (lo + j)), ty_of g.k)) [v; r; i] r)

let store b g ch a args pl src =
  let z = size ch in
  if z = g.s then begin
    let v = fresh b in
    let nv = op (if g.k = K32 then zero_ext z else Omove) [src] v in
    match pl with
    | Const o -> [op (if g.k = K32 then zero_ext z else Omove) [src] g.slots.((o - g.base) / g.s)]
    | _ ->
        let l, i, (lo, hi) = slot_index b g a args pl in
        (l @ [nv]) @ write b g lo hi i v
  end else if z > g.s then
    match pl with
    | Const o when g.k = K32 ->
        let k = (o - g.base) / g.s and m = z / g.s in
        List.concat (List.init m (fun j ->
            let sh = 8 * g.s * j and r = g.slots.(k + j) in
            let t = fresh b in
            if z = 8 then
              let u = fresh b in
              [op (if sh = 0 then Omove else Oshrluimm (ci sh)) [src] t; op Olowlong [t] u; op (zero_ext g.s) [u] r]
            else [op (if sh = 0 then Omove else Oshruimm (ci sh)) [src] t; op (zero_ext g.s) [t] r]))
    | _ -> no "a wide access at a variable index"
  else begin
    (* part of a slot: old & ~(mask << sh) | (v << sh) *)
    let v32 = fresh b in
    let nv = [op (zero_ext z) [src] v32] in
    let long = g.k = K64 in
    let v = fresh b in
    let nv = nv @ [op (if long then Ocast32unsigned else Omove) [v32] v] in
    let mask = if z = 4 then 0xffffffff else (1 lsl (8 * z)) - 1 in
    let m = fresh b in
    let nv = nv @ [op (if long then Olongconst (Integers.Int64.repr (Z.of_sint mask)) else Ointconst (ci mask)) [] m] in
    let shl r sh d = match sh with
      | `C k -> op (if long then Oshllimm (ci k) else Oshlimm (ci k)) [r] d
      | `R s -> op (if long then Oshll else Oshl) [r; s] d in
    let merge old sh d =
      let m1 = fresh b and m2 = fresh b and v1 = fresh b and o1 = fresh b in
      [shl m sh m1; op (if long then Onotl else Onot) [m1] m2; shl v sh v1;
       op (if long then Oandl else Oand) [old; m2] o1; op (if long then Oorl else Oor) [o1; v1] d] in
    match pl with
    | Const o ->
        let d = o - g.base in
        let r = g.slots.(d / g.s) in
        nv @ merge r (`C (8 * (d mod g.s))) r
    | _ ->
        let l, i, (lo, hi) = slot_index b g a args pl in
        let l2, d = byte_offset b g a args pl in
        let w = fresh b and x = fresh b and md = fresh b and sh = fresh b in
        nv @ l @ select b (ty_of g.k) g.slots lo hi i w
        @ l2 @ [op (Oandimm (ci (g.s - 1))) [d] md; op (Oshlimm (ci 3)) [md] sh]
        @ merge w (`R sh) x @ write b g lo hi i x
  end

let frame (rm: VD.romem) (f0: coq_function) : coq_function =
  if !frame_words = 0 || Z.to_int f0.fn_stacksize = 0 then f0 else
  try
    let sz = Z.to_int f0.fn_stacksize in
    let f = expand_copies (ValueAnalysis.analyze rm f0) f0 in
    let an = ValueAnalysis.analyze rm f in
    escapes an f;
    let rg, eval = ranges f an in
    let accs = PTree.fold (fun l n i ->
        if not (reached an n) then l else
        match i with
        | Iload (ch, a, args, _, _) | Istore (ch, a, args, _, _) ->
            (match place an rg eval sz (size ch) n a args with
             | Some pl ->
                 let z = size ch in
                 let lo, hi = match pl with
                   | Const o -> (o, o + z)
                   | Index (o, sc, _, a, b) -> (max 0 (o + sc * a), min sz (o + sc * b + z))
                   | Within (a, b) -> (a, b + z) in
                 if lo < 0 || hi > sz || lo >= hi then no "an access outside of the frame at %d" (P.to_int n);
                 say "  %d: %s %d to %d" (P.to_int n) (match pl with Const _ -> "constant" | Index _ -> "index" | _ -> "within") lo hi;
                 (match pl with Within (a, b) when b - a >= sz - z && b > a -> say "  %d: anywhere" (P.to_int n) | _ -> ());
                 (n, i, ch, a, args, pl, lo, hi) :: l
             | None -> l)
        | _ -> l) f.fn_code [] in
    (* regions: overlapping ranges, joined *)
    let sorted = List.sort (fun (_, _, _, _, _, _, a, _) (_, _, _, _, _, _, b, _) -> compare a b) accs in
    let groups = List.fold_left (fun gs ((_, _, _, _, _, _, lo, hi) as x) ->
        match gs with
        | (glo, ghi, l) :: gs when lo < ghi -> (glo, max ghi hi, x :: l) :: gs
        | gs -> (lo, hi, [x]) :: gs) [] sorted in
    let b = builder f in
    let first_slot = b.reg in
    let shape (glo, ghi, l) =
      try
        let chs = List.map (fun (_, _, ch, _, _, _, _, _) -> ch) l in
        let ks = List.sort_uniq compare (List.map kind_of chs) in
        let zs = List.sort_uniq compare (List.map size chs) in
        let small = List.hd zs and large = List.hd (List.rev zs) in
        (match ks with [_] | [K32; K64] -> () | _ -> no "numbers and floating point in one place");
        let wide_index = List.exists (fun (_, _, ch, _, _, pl, _, _) ->
            size ch > small && (match pl with Const _ -> false | _ -> true)) l in
        let s = if wide_index then large else small in
        let k = match ks with [k] -> k | _ -> if s = 8 then K64 else K32 in
        let base = glo - glo mod s in
        List.iter (fun (n, _, ch, _, _, pl, _, _) -> match pl with
            | Const o when o mod (size ch) <> 0 -> no "not aligned"
            | _ -> ()) l;
        let n = (ghi - base + s - 1) / s in
        Some (n, base, s, k, l)
      with No e -> say "%s: bytes %d to %d stay in memory: %s" !name glo ghi e; None in
    let shapes = List.sort compare (List.filter_map (fun g -> Option.map (fun ((n, _, _, _, _) as x) -> (n, x)) (shape g)) groups
                                    |> List.map (fun (n, x) -> (n, x))) in
    let left = ref !frame_words and used = ref [] in
    List.iter (fun (n, (_, base, s, k, l)) ->
        if n <= !left then begin
          left := !left - n;
          let g = { base; s; k; slots = Array.init n (fun _ -> fresh b) } in
          used := g :: !used;
          List.iter (fun (n, i, ch, a, args, pl, _, _) ->
              match i with
              | Iload (_, _, _, dst, s) -> put b n (load b g ch a args pl dst) s
              | Istore (_, _, _, src, s) -> put b n (store b g ch a args pl src) s
              | _ -> ()) l;
          say "%s: bytes %d to %d in %d registers of %d bytes (%d accesses, %d at a variable index)" !name base (base + n * s) n s
            (List.length l) (List.length (List.filter (fun (_, _, _, _, _, pl, _, _) -> match pl with Const _ -> false | _ -> true) l))
        end else say "%s: bytes %d to %d stay in memory: %d registers" !name base (base + n * s) n)
      shapes;
    if !used = [] then f0 else begin
      (* what is read before it is written is undefined in the source; here 0,
         or the CPU would have to send it *)
      let entry = b.node in
      b.node <- P.succ entry;
      put b entry (List.concat_map (fun g -> Array.to_list (Array.map (fun r ->
          op (match g.k with
              | K32 -> Ointconst Integers.Int.zero | K64 -> Olongconst Integers.Int64.zero
              | KF32 -> Osingleconst Floats.Float32.zero | KF64 -> Ofloatconst Floats.Float.zero) [] r) g.slots)) !used)
        f.fn_entrypoint;
      ignore first_slot;
      { f with fn_code = b.code; fn_entrypoint = entry }
    end
  with No e -> say "%s: the frame (%d bytes) stays in memory: %s" !name (Z.to_int f0.fn_stacksize) e; f0

(* ---------- tables ---------- *)

let init_bytes l =
  let b = Buffer.create 256 in
  let le n v = for i = 0 to n - 1 do Buffer.add_char b (Char.chr (Int64.to_int (Int64.logand (Int64.shift_right_logical v (8 * i)) 255L))) done in
  let ok = List.for_all (function
      | Init_int8 n -> le 1 (Int64.of_int32 (Camlcoq.camlint_of_coqint n)); true
      | Init_int16 n -> le 2 (Int64.of_int32 (Camlcoq.camlint_of_coqint n)); true
      | Init_int32 n -> le 4 (Int64.of_int32 (Camlcoq.camlint_of_coqint n)); true
      | Init_int64 n -> le 8 (Camlcoq.camlint64_of_coqint n); true
      | Init_space n -> for _ = 1 to Z.to_int n do Buffer.add_char b '\000' done; true
      | _ -> false) l in
  if ok then Some (Buffer.contents b) else None

(* the const globals that can be tables *)
let consts : (P.t, string) Hashtbl.t = Hashtbl.create 16

let set_program (p: RTL.program) =
  Hashtbl.reset consts;
  if !table_bytes > 0 then
    List.iter (fun (id, gd) -> match gd with
        | Gvar v when v.gvar_readonly && not v.gvar_volatile
                      && ValueAnalysis.definitive_initializer v.gvar_init ->
            (match init_bytes v.gvar_init with
             | Some s when String.length s > 0 && String.length s <= !table_bytes -> Hashtbl.replace consts id s
             | _ -> ())
        | _ -> ()) p.prog_defs

(* A lookup is an [Iop] with the address [table + ofs + sc * r]
   (Abasedscaled, which x86-64 code never has), whose value here is the 8
   bytes there: a marker for [table_read], not what RTL says of it. *)
let tables (rm: VD.romem) (f: coq_function) : coq_function =
  if !table_bytes = 0 || Hashtbl.length consts = 0 then f else begin
    let an = ValueAnalysis.analyze rm f in
    let b = builder f in
    let count = ref 0 and kept = ref 0 in
    PTree.fold (fun () n i -> match i with
        | Iload (ch, a, args, dst, s) when reached an n ->
            let v = aval an n in
            (match address an n a args with
             | VD.Gl (id, _) | VD.Glo id when Hashtbl.mem consts id ->
                 let lookup sc ofs r t = op (Oleal (Abasedscaled (Z.of_sint sc, id, Integers.Ptrofs.repr (Z.of_sint ofs)))) [r] t in
                 let t = fresh b in
                 let at = match a, args with
                   | Aindexed2scaled (sc, o), [x; r] ->
                       (match v x with VD.Ptr (VD.Gl (_, c)) -> Some (Z.to_int sc, ofs_of c + Z.to_int o, r) | _ -> None)
                   | Aindexed2 o, [x; y] ->
                       (match v x, v y with
                        | VD.Ptr (VD.Gl (_, c)), _ -> Some (1, ofs_of c + Z.to_int o, y)
                        | _, VD.Ptr (VD.Gl (_, c)) -> Some (1, ofs_of c + Z.to_int o, x)
                        | _ -> None)
                   | _ -> None in
                 let get = match at with
                   | Some (sc, o, r) -> [lookup sc o r t]
                   | None ->
                       (* the address, less that of the table *)
                       let p = fresh b and q = fresh b and d = fresh b in
                       [op (Oleal a) args p; op (Oleal (Aglobal (id, Integers.Ptrofs.zero))) [] q; op Osubl [p; q] d; lookup 1 0 d t] in
                 let conv = match ch with
                   | Mint64 -> Some [op Omove [t] dst]
                   | Mint8signed | Mint8unsigned | Mint16signed | Mint16unsigned | Mint32 ->
                       let u = fresh b in Some [op Olowlong [t] u; op (narrow_load ch) [u] dst]
                   | _ -> None in
                 (match conv with
                  | Some c -> incr count; put b n (get @ c) s
                  | None -> incr kept)
             | _ -> ())
        | _ -> ()) f.fn_code ();
    if !count > 0 || !kept > 0 then say "%s: %d lookups, %d loads of floating-point constants kept" !name !count !kept;
    { f with fn_code = b.code }
  end

(* The lookup of an operation: the table, and the expression of its offset. *)
let table_read o args =
  match o, args with
  | Oleal (Abasedscaled (sc, id, ofs)), [r] ->
      let c z = HWBase.z64c z in
      Some (id, HWBase.bin KIR.KPlus (HWBase.bin KIR.KMul (HWBase.rd r) (c sc)) (c (Integers.Ptrofs.signed ofs)))
  | _ -> None

let table_bytes_of id = Hashtbl.find_opt consts id
let size_limit = let n = Camlcoq.Nat.of_int 3000 in fun () -> n

let current = ref None
let frame (_: RTL.program) id rm f = name := Camlcoq.extern_atom id; frame rm f
let tables p id rm f =
  (match !current with Some q when q == p -> () | _ -> current := Some p; set_program p);
  name := Camlcoq.extern_atom id; tables rm f
