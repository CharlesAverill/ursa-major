(* *********************************************************************)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  The reader of .kir files, one for both programs.  ccomp writes the *)
(*  designs (PrintKIR.ml), reads them back with this file, and fails   *)
(*  if they are not the ones that it has in memory, which the theorems *)
(*  are about.  ursa-hwgen reads them with this file, too.  So neither *)
(*  the printer nor this reader is trusted: if one of them is wrong in *)
(*  a way that matters for a design, there is no circuit.              *)
(*                                                                     *)
(*  The two programs have KIR from different extractions, with other   *)
(*  numbers: hence the functor.                                        *)
(* *********************************************************************)

type sexp = A of string | L of sexp list

exception Bad of string
let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

(* All of the expressions of a text.  Atoms are words, or strings as %S
   writes them. *)
let parse (s: string) : sexp list =
  let n = String.length s in
  let rec go i cur stack =
    if i >= n then (if stack <> [] then bad "a parenthesis is not closed"; List.rev cur)
    else match s.[i] with
      | ' ' | '\n' | '\t' | '\r' -> go (i + 1) cur stack
      | '(' -> go (i + 1) [] (cur :: stack)
      | ')' -> (match stack with [] -> bad "a parenthesis too many" | c :: st -> go (i + 1) (L (List.rev cur) :: c) st)
      | '"' ->
          let j = ref (i + 1) in
          while !j < n && s.[!j] <> '"' do j := !j + (if s.[!j] = '\\' then 2 else 1) done;
          if !j >= n then bad "a string is not closed";
          go (!j + 1) (A (Scanf.unescaped (String.sub s (i + 1) (!j - i - 1))) :: cur) stack
      | _ ->
          let j = ref i in
          while !j < n && not (String.contains " \n\t\r()\"" s.[!j]) do incr j done;
          go !j (A (String.sub s i (!j - i)) :: cur) stack in
  go 0 [] []

module type KIR = sig
  type nat
  val nat: int -> nat
  type positive
  val pos: string -> positive          (* of a decimal *)
  type z
  val z: string -> z
  type kreg = KRcmd | KRstatus | KRpc | KRret | KRpseudo of positive | KRext of z * z * z
  type kunop = KNot | KSExt of nat | KZExt of nat | KSlice of nat * nat
  type kbinop =
    | KAnd | KOr | KXor | KLsl | KLsr | KAsr | KPlus | KMinus | KMul | KMulFull | KConcat | KEq | KNe
    | KLt of bool | KLe of bool | KGt of bool | KGe of bool
  type kexpr =
    | KEconst of nat * z
    | KEread of kreg
    | KEunop of kunop * kexpr
    | KEbinop of kbinop * kexpr * kexpr
    | KEmux of kexpr * kexpr * kexpr
    | KEext of z * kexpr * kexpr
  type kaction =
    | KAskip
    | KAwrite of kreg * kexpr
    | KAseq of kaction * kaction
    | KAif of kexpr * kaction * kaction
end

module Read (K: KIR) = struct
  open K

  (* What a circuit and its wrapper are made of: all of KIR.kdesign but the
     name.  A store: node, bytes, register, next node. *)
  type design = {
    pcwidth: nat; entry: positive; regs: positive list; upcalls: positive list;
    stores: (positive * int * positive * positive) list; port: positive list; rule: kaction
  }

  let atom = function A a -> a | L _ -> bad "a list where a word should be"
  let int s = match int_of_string_opt (atom s) with Some n when n >= 0 -> n | _ -> bad "bad number %s" (atom s)
  let positive s = pos (atom s)

  let reg = function
    | A "cmd" -> KRcmd | A "status" -> KRstatus | A "pc" -> KRpc | A "ret" -> KRret
    | L [A "r"; n] -> KRpseudo (positive n)
    | _ -> bad "bad register"

  let binop = function
    | "and" -> KAnd | "or" -> KOr | "xor" -> KXor | "lsl" -> KLsl | "lsr" -> KLsr | "asr" -> KAsr
    | "plus" -> KPlus | "minus" -> KMinus | "mul" -> KMul | "mulfull" -> KMulFull | "concat" -> KConcat
    | "eq" -> KEq | "ne" -> KNe
    | "lts" -> KLt true | "ltu" -> KLt false | "les" -> KLe true | "leu" -> KLe false
    | "gts" -> KGt true | "gtu" -> KGt false | "ges" -> KGe true | "geu" -> KGe false
    | s -> bad "unknown operator %s" s

  let rec expr = function
    | L [A "const"; w; v] -> KEconst (nat (int w), z (atom v))
    | L [A "read"; r] -> KEread (reg r)
    | L [A "not"; e] -> KEunop (KNot, expr e)
    | L [A "sext"; w; e] -> KEunop (KSExt (nat (int w)), expr e)
    | L [A "zext"; w; e] -> KEunop (KZExt (nat (int w)), expr e)
    | L [A "slice"; o; w; e] -> KEunop (KSlice (nat (int o), nat (int w)), expr e)
    | L [A "mux"; c; a; b] -> let c = expr c in let a = expr a in KEmux (c, a, expr b)
    | L [A "ext"; f; a; b] -> let a = expr a in KEext (z (atom f), a, expr b)
    | L [A op; a; b] -> let a = expr a in KEbinop (binop op, a, expr b)
    | _ -> bad "bad expression"

  let rec action = function
    | L [A "skip"] -> KAskip
    | L [A "write"; r; e] -> KAwrite (reg r, expr e)
    | L [A "seq"; a; b] -> let a = action a in KAseq (a, action b)
    | L [A "if"; c; a; b] -> let c = expr c in let a = action a in KAif (c, a, action b)
    | _ -> bad "bad action"

  let design = function
    | L (A "design" :: fields) ->
        let all k = List.filter_map (function L (A k' :: l) when k' = k -> Some l | _ -> None) fields in
        let one k = match all k with [l] -> l | l -> bad "%d fields %s" (List.length l) k in
        let single k = match one k with [x] -> x | _ -> bad "bad field %s" k in
        { pcwidth = nat (int (single "pcwidth")); entry = positive (single "entry");
          regs = List.map positive (one "regs"); upcalls = List.map positive (one "upcalls");
          stores = List.map (function [n; b; r; s] -> (positive n, int b, positive r, positive s) | _ -> bad "bad store") (all "store");
          port = List.map positive (one "port"); rule = action (single "rule") }
    | _ -> bad "not a design"

  let designs (text: string) : design list = List.map design (parse text)
end
