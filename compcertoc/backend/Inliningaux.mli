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

(* Inlining heuristics *)

type inlining_info

val inlining_analysis: RTL.program -> inlining_info

val should_inline: inlining_info -> AST.ident -> RTL.coq_function -> bool

(* Ursa Major: the hardware inlining analysis (-fhw-inline) and the set it
   computes, the functions to inline into hardware functions (the oracle
   of HWInline, through Urshwinline) *)
val hw_inline_analysis: RTL.program -> unit
val hw_inline_set: (AST.ident, unit) Hashtbl.t
