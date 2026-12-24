(* Ursa Major: auxiliary OCaml definitions used by the extracted code. *)

(* Functions marked __attribute__((hardware)), filled by C2C. *)
let hw_functions : (AST.ident, unit) Hashtbl.t = Hashtbl.create 7

let is_hardware_function (id: AST.ident) : bool = Hashtbl.mem hw_functions id

(* -fno-hardware: ignore the attribute (all-software reference build). *)
let option_hardware_off = ref false

(* -fhardware-functions=f,g,...: also treat these functions as hardware,
   without editing the source ("*" = every function except main and
   variadic functions).  Used by the differential fuzzer. *)
let hw_names : (string, unit) Hashtbl.t = Hashtbl.create 7
let hw_all = ref false

let add_hw_names (s: string) =
  List.iter (fun n -> if n = "*" then hw_all := true
                      else if n <> "" then Hashtbl.replace hw_names n ())
    (String.split_on_char ',' s)

let selected_by_name (name: string) (vararg: bool) : bool =
  not vararg && name <> "main" && (!hw_all || Hashtbl.mem hw_names name)

(* MMIO unit numbers: a hash of the source file and the function name,
   in [1, 2^30).  Unit numbers of separately compiled files must differ;
   the simulated bus aborts at start-up on a collision. *)
let current_source = ref ""

let unit_id_of (name: string) : int =
  1 + (Hashtbl.hash (!current_source ^ "\000" ^ name) mod 0x3fff_ffff)

(* -fno-hardware-verilog: generate only the simulation model (faster). *)
let option_no_verilog = ref false
(* -fhw-constant-time=SPEC: passed on to ursa-hwgen (ursa/hwgen/ct.ml) *)
let option_hw_constant_time : string list ref = ref []

(* -fhw-fast, -fhw-chain=N, -fno-hw-memport: the unverified fast
   translation (HWFast.v): chaining of up to depth N per cycle, memory
   port. *)
let option_hw_fast = ref false
let option_hw_depth = ref 8
let option_hw_branches = ref 2
(* the unit loads and computes in floating point within the cycle
   (HWFast.o_ext, proved), unless it has the memory ports (unproved) *)
let option_hw_ext = ref true
(* the last cycle of a call clears the unit's registers (HWFast.o_erase, UrsaErase) *)
(* None: only if a unit is checked for constant time *)
let option_hw_erase : bool option ref = ref None
let hw_erase () = match !option_hw_erase with
  | Some b -> b
  | None -> !option_hw_constant_time <> []
let option_hw_memport = ref false
let option_hw_lports = ref 2   (* -fhw-load-ports=N: loads in flight at once *)
let option_hw_fports = ref 0   (* -fhw-fpu[=N]: floating-point unit ports *)
let option_hw_sports = ref 1   (* -fhw-store-ports=N: stores per cycle *)
let option_hw_partition = ref 0   (* -fhw-partition=N: frames of up to N slots in registers *)
let option_hw_narrow = ref false   (* -fhw-narrow: 32-bit registers for 32-bit values *)
let option_hw_simp = ref false   (* -fhw-simp: simplify the composed expressions (KIRsimp.v) *)
let option_hw_localmem = ref false   (* -fhw-local-mem: frame BRAM and constant ROMs *)
let option_hw_localglobals = ref false   (* -fhw-local-globals: also writable globals (copy-in, write-back) *)

(* -fno-hw-inline: do not inline the callees of hardware functions into
   them (backend/Inliningaux.ml; a heuristic, the compiler stays verified). *)
let option_hw_inline = ref false   (* -fhw-inline: opt-in *)
let option_hw_inline_loops = ref false   (* -fhw-inline-loops: also callees with loops *)
let option_hw_inline_size = ref 400   (* -fhw-inline-size=N *)
