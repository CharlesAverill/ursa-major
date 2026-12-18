(* Ursa Major: auxiliary OCaml definitions used by the extracted code. *)

(* Functions marked __attribute__((hardware)), filled by C2C. *)
let hw_functions : (AST.ident, unit) Hashtbl.t = Hashtbl.create 7

let is_hardware_function (id: AST.ident) : bool = Hashtbl.mem hw_functions id

(* -fno-hardware: ignore the attribute (all-software reference build). *)
let option_hardware_off = ref false
