(* Ursa Major: what the OCaml parts need to know of the CPU's operations
   (AArch64).  One file per CPU, as for HWArch.v. *)

(* the address of a stack slot / of a global, computed by an operation *)
let stack_addr = function Op.Oaddrstack ofs -> Some ofs | _ -> None
let global_addr = function Op.Oaddrsymbol (id, ofs) -> Some (id, ofs) | _ -> None
let is_base op = stack_addr op <> None || global_addr op <> None

(* a register plus a constant *)
let is_addr_plus = function Op.Oaddlimm _ -> true | _ -> false
let addr_plus_zero = Op.Aindexed Integers.Int64.zero
