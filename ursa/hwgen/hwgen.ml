(* *********************************************************************)
(*                                                                     *)
(*              Ursa Major: heterogeneous CompCert                     *)
(*                                                                     *)
(*  ursa-hwgen: KIR designs (from ccomp) -> Koika -> {Cuttlesim C++,   *)
(*  Verilog} + the MMIO bus that connects the compiled software to     *)
(*  the simulated hardware units.                                      *)
(*                                                                     *)
(*  Usage: ursa-hwgen prog.kir -o prog.ursa/                           *)
(*                                                                     *)
(*  The KIR -> Koika step is the proved conversion, extracted from     *)
(*  ursa/theories-oc/KoikaPackage.v; everything after it (circuit      *)
(*  compilation, C++ and Verilog printing) is Koika's own.             *)
(*                                                                     *)
(* *********************************************************************)

module S = Sexplib0.Sexp

let fail fmt = Printf.ksprintf (fun s -> prerr_endline ("ursa-hwgen: " ^ s); exit 2) fmt

(* ---------- KIR designs as read from the .kir file ---------- *)

type design = {
  name: string;
  unit_id: int;
  pcw: int;
  entry: int;
  regs: int list;
  port: int list;                 (* the registers that the CPU reads or writes *)
  upcalls: int list;
  stores: (int * int * int * int) list;   (* stores for the adapter: node, size, register, next node *)
  descs: (int * string) list;
  kinds: (int * string) list;     (* upcall node -> kind (load, store, call, ...) *)
  memport: int list;              (* lreq laddr lsize rdata resp sreq saddr sdata ssize (HWFast.v), or [] *)
  loadports: int list list;
  fpuports: int list list;
  storeports: int list list;      (* extra store ports: req addr data size (HWFast.sport_of 1, 2, ...) *)        (* FPU ports: req op a b res resp (HWFast.fport_of 0, 1, ...) *)
  regions: (string * int * int * int) list;  (* on-chip memories: kind (frame|rom), base register, offset, size *)       (* extra load ports: req addr size data resp (HWFast.lport_of 1, 2, ...) *)
  params: int list;               (* the registers of the parameters, in order *)
  fast: bool;                     (* made with -fhw-fast *)
  bases: int list;                (* those that the CPU sets to addresses of the frame and of globals *)
  names: string list;             (* the names of the parameters *)
  decls: string list;             (* and their declarations, with the types *)
  services: (int * string * int list list * string) list;  (* upcalls: node, kind, registers (PrintKIR.service), callee *)
  tables: (int * string) list;    (* lookups in constant tables (HWLocal): the code of KEext, the bytes *)
  rule: S.t;
}

let atom = function S.Atom a -> a | s -> fail "expected atom, got %s" (S.to_string s)
let int_of s = int_of_string (atom s)

let parse_design (s: S.t) : design =
  match s with
  | S.List (S.Atom "design" :: fields) ->
      let d = ref { name = ""; unit_id = 0; pcw = 1; entry = 1; regs = []; port = []; upcalls = []; stores = [];
                    descs = []; kinds = []; memport = []; loadports = []; fpuports = []; storeports = []; regions = []; params = []; fast = false; bases = []; names = []; decls = []; services = []; tables = []; rule = S.List [] } in
      List.iter (function
          | S.List [S.Atom "name"; n] -> d := { !d with name = atom n }
          | S.List [S.Atom "unit"; n] -> d := { !d with unit_id = int_of n }
          | S.List [S.Atom "pcwidth"; n] -> d := { !d with pcw = int_of n }
          | S.List [S.Atom "entry"; n] -> d := { !d with entry = int_of n }
          | S.List (S.Atom "regs" :: rs) -> d := { !d with regs = List.map int_of rs }
          | S.List (S.Atom "port" :: rs) -> d := { !d with port = List.map int_of rs }
          | S.List (S.Atom "params" :: rs) -> d := { !d with params = List.map int_of rs }
          | S.List (S.Atom "param-names" :: l) -> d := { !d with names = List.map atom l }
          | S.List (S.Atom "param-decls" :: l) -> d := { !d with decls = List.map atom l }
          | S.List (S.Atom "service" :: n :: k :: rest) ->
              let l = List.filter_map (function S.List rs -> Some (List.map int_of rs) | S.Atom _ -> None) rest
              and g = List.filter_map (function S.Atom g -> Some g | S.List _ -> None) rest in
              d := { !d with services = (int_of n, atom k, l, String.concat "" g) :: !d.services }
          | S.List (S.Atom "bases" :: rs) -> d := { !d with fast = true; bases = List.map int_of rs }
          | S.List (S.Atom "upcalls" :: rs) -> d := { !d with upcalls = List.map int_of rs }
          | S.List [S.Atom "store"; n; z; r; s] ->
              d := { !d with stores = (int_of n, int_of z, int_of r, int_of s) :: !d.stores }
          | S.List [S.Atom "upcall-desc"; n; txt] ->
              d := { !d with descs = (int_of n, atom txt) :: !d.descs }
          | S.List [S.Atom "upcall-kind"; n; k] ->
              d := { !d with kinds = (int_of n, atom k) :: !d.kinds }
          | S.List (S.Atom "memport" :: rs) when List.length rs = 9 ->
              d := { !d with memport = List.map int_of rs }
          | S.List [S.Atom "region"; k; r; o; z] ->
              d := { !d with regions = !d.regions @ [(atom k, int_of r, int_of o, int_of z)] }
          | S.List (S.Atom ("narrow" | "internal" | "memout" | "memin") :: _) -> ()   (* for synthesis wrappers (comparison/ursa_bus.py) *)
          | S.List (S.Atom "storeport" :: rs) when List.length rs = 4 ->
              d := { !d with storeports = !d.storeports @ [List.map int_of rs] }
          | S.List (S.Atom "fpuport" :: rs) when List.length rs = 6 ->
              d := { !d with fpuports = !d.fpuports @ [List.map int_of rs] }
          | S.List (S.Atom "loadport" :: rs) when List.length rs = 5 ->
              d := { !d with loadports = !d.loadports @ [List.map int_of rs] }
          | S.List [S.Atom "table"; c; h] ->
              let h = atom h in
              let bytes = String.init (String.length h / 2) (fun i -> Char.chr (int_of_string ("0x" ^ String.sub h (2 * i) 2))) in
              d := { !d with tables = (int_of c, bytes) :: !d.tables }
          | S.List [S.Atom "rule"; r] -> d := { !d with rule = r }
          | s -> fail "unexpected design field %s" (S.to_string s))
        fields;
      !d
  | s -> fail "expected (design ...), got %s" (S.to_string s)

let slot_name _d r = Printf.sprintf "x%d" r

(* ---------- KIR, as the proved definitions have it ----------

   The design is read into the KIR syntax extracted with the package
   builder (ursa/theories-oc/KoikaPackage.v, extracted to Ursa_koika).  What is not
   in the theorems (names, what an upcall does) is read by [parse_design]. *)

module K = Ursa_koika

let rec pos_of_z (v: Z.t) : K.positive =
  if Z.equal v Z.one then K.XH
  else if Z.is_odd v then K.XI (pos_of_z (Z.shift_right v 1))
  else K.XO (pos_of_z (Z.shift_right v 1))

let rec z_of_pos : K.positive -> Z.t = function
  | K.XH -> Z.one
  | K.XO p -> Z.shift_left (z_of_pos p) 1
  | K.XI p -> Z.succ (Z.shift_left (z_of_pos p) 1)

let pos_of_int n = if n <= 0 then fail "bad positive %d" n else pos_of_z (Z.of_int n)

let kz_of_z (v: Z.t) : K.z =
  match Z.sign v with 0 -> K.Z0 | 1 -> K.Zpos (pos_of_z v) | _ -> K.Zneg (pos_of_z (Z.neg v))

let z_of_kz : K.z -> Z.t = function
  | K.Z0 -> Z.zero | K.Zpos p -> z_of_pos p | K.Zneg p -> Z.neg (z_of_pos p)

(* The reader of the designs is that of ccomp (ursa/ocaml/KirText.ml): ccomp
   has read this file with it, and got its own designs back. *)
module Reader = KirText.Read (struct
  type nat = int
  let nat n = n
  type positive = K.positive
  let pos s = match Z.of_string s with v when Z.sign v > 0 -> pos_of_z v | _ -> raise (KirText.Bad ("not positive: " ^ s))
  type z = K.z
  let z s = kz_of_z (Z.of_string s)
  type kreg = K.kreg = KRcmd | KRstatus | KRpc | KRret | KRpseudo of positive | KRext of z * z * z
  type kunop = K.kunop = KNot | KSExt of nat | KZExt of nat | KSlice of nat * nat
  type kbinop = K.kbinop =
    | KAnd | KOr | KXor | KLsl | KLsr | KAsr | KPlus | KMinus | KMul | KMulFull | KConcat | KEq | KNe
    | KLt of bool | KLe of bool | KGt of bool | KGe of bool
  type kexpr = K.kexpr =
    | KEconst of nat * z
    | KEread of kreg
    | KEunop of kunop * kexpr
    | KEbinop of kbinop * kexpr * kexpr
    | KEmux of kexpr * kexpr * kexpr
    | KEext of z * kexpr * kexpr
  type kaction = K.kaction =
    | KAskip
    | KAwrite of kreg * kexpr
    | KAseq of kaction * kaction
    | KAif of kexpr * kaction * kaction
end)

let binops = [
  "and", K.KAnd; "or", K.KOr; "xor", K.KXor; "lsl", K.KLsl; "lsr", K.KLsr; "asr", K.KAsr;
  "plus", K.KPlus; "minus", K.KMinus; "mul", K.KMul; "mulfull", K.KMulFull;
  "concat", K.KConcat; "eq", K.KEq; "ne", K.KNe;
  "lts", K.KLt true; "ltu", K.KLt false; "les", K.KLe true; "leu", K.KLe false;
  "gts", K.KGt true; "gtu", K.KGt false; "ges", K.KGe true; "geu", K.KGe false ]

(* The printer of ursa/ocaml/PrintKIR.ml, on the extracted syntax. *)
let atomi n = S.Atom (string_of_int n)

let sexp_of_kreg = function
  | K.KRcmd -> S.Atom "cmd" | K.KRstatus -> S.Atom "status" | K.KRpc -> S.Atom "pc"
  | K.KRret -> S.Atom "ret" | K.KRpseudo p -> S.List [S.Atom "r"; S.Atom (Z.to_string (z_of_pos p))]
  | K.KRext _ -> assert false   (* not a register *)

let rec sexp_of_kexpr = function
  | K.KEconst (w, v) -> S.List [S.Atom "const"; atomi w; S.Atom (Z.to_string (z_of_kz v))]
  | K.KEread r -> S.List [S.Atom "read"; sexp_of_kreg r]
  | K.KEunop (K.KNot, e) -> S.List [S.Atom "not"; sexp_of_kexpr e]
  | K.KEunop (K.KSExt w, e) -> S.List [S.Atom "sext"; atomi w; sexp_of_kexpr e]
  | K.KEunop (K.KZExt w, e) -> S.List [S.Atom "zext"; atomi w; sexp_of_kexpr e]
  | K.KEunop (K.KSlice (o, w), e) -> S.List [S.Atom "slice"; atomi o; atomi w; sexp_of_kexpr e]
  | K.KEbinop (op, a, b) ->
      let name = fst (List.find (fun (_, o) -> o = op) binops) in
      S.List [S.Atom name; sexp_of_kexpr a; sexp_of_kexpr b]
  | K.KEmux (c, a, b) -> S.List [S.Atom "mux"; sexp_of_kexpr c; sexp_of_kexpr a; sexp_of_kexpr b]
  | K.KEext (f, a, b) -> S.List [S.Atom "ext"; S.Atom (Z.to_string (z_of_kz f)); sexp_of_kexpr a; sexp_of_kexpr b]

let rec sexp_of_kaction = function
  | K.KAskip -> S.List [S.Atom "skip"]
  | K.KAwrite (r, e) -> S.List [S.Atom "write"; sexp_of_kreg r; sexp_of_kexpr e]
  | K.KAseq (a, b) -> S.List [S.Atom "seq"; sexp_of_kaction a; sexp_of_kaction b]
  | K.KAif (c, a, b) -> S.List [S.Atom "if"; sexp_of_kexpr c; sexp_of_kaction a; sexp_of_kaction b]

(* A design as text, for check_verilog.py: what the theorems call its netlist is
   Kôika's, of this rule.  [codes]: those of the loads q0, q1.. *)
let design_text (d: K.kdesign) codes : string =
  let regs = List.map (fun p -> atomi (Z.to_int (z_of_pos p))) d.K.kd_regs in
  S.to_string_hum (S.List [S.Atom "design"; S.List [S.Atom "pcwidth"; atomi d.K.kd_pc_width];
    S.List (S.Atom "regs" :: regs);
    S.List (S.Atom "loads" :: List.map atomi codes); S.List [S.Atom "rule"; sexp_of_kaction d.K.kd_rule]]) ^ "\n"

(* The lookups in constant tables (HWLocal, a prototype: not proved).  In
   the circuit, a lookup is a tree of multiplexers over the table's 64-bit
   words, by the bits of the offset, and a shift by what is left of it. *)
let lookup bytes (a: K.kexpr) : K.kexpr =
  let n = (String.length bytes + 7) / 8 in
  let word i =
    let v = ref Z.zero in
    for j = 7 downto 0 do
      let k = 8 * i + j in
      v := Z.add (Z.shift_left !v 8) (Z.of_int (if k < String.length bytes then Char.code bytes.[k] else 0))
    done; !v in
  let const v = K.KEconst (64, kz_of_z v) in
  let bit k = K.KEunop (K.KSlice (k, 1), a) in
  let rec bits k = if 1 lsl k >= n then k else bits (k + 1) in
  let rec go i k =
    if i >= n then None
    else if k = 0 then Some (`C (word i))
    else match go i (k - 1), go (i + (1 lsl (k - 1))) (k - 1) with
      | Some (`C x), Some (`C y) when Z.equal x y -> Some (`C x)
      | Some x, Some y ->
          let e = function `C v -> const v | `E e -> e in
          Some (`E (K.KEmux (bit (3 + k - 1), e y, e x)))
      | x, None -> x
      | None, y -> y in
  let w = match go 0 (bits 0) with Some (`C v) -> const v | Some (`E e) -> e | None -> const Z.zero in
  K.KEbinop (K.KLsr, w, K.KEbinop (K.KConcat, K.KEunop (K.KSlice (0, 3), a), K.KEconst (3, K.Z0)))

let with_lookups d (rule: K.kaction) : K.kaction =
  let rec ex = function
    | (K.KEconst _ | K.KEread _) as e -> e
    | K.KEunop (o, a) -> K.KEunop (o, ex a)
    | K.KEbinop (o, a, b) -> K.KEbinop (o, ex a, ex b)
    | K.KEmux (c, a, b) -> K.KEmux (ex c, ex a, ex b)
    | K.KEext (f, a, b) ->
        match List.assoc_opt (Z.to_int (z_of_kz f)) d.tables with
        | Some t -> lookup t (ex a)
        | None -> K.KEext (f, ex a, ex b) in
  let rec act = function
    | K.KAskip -> K.KAskip
    | K.KAwrite (r, e) -> K.KAwrite (r, ex e)
    | K.KAseq (a, b) -> K.KAseq (act a, act b)
    | K.KAif (c, a, b) -> K.KAif (ex c, act a, act b) in
  if d.tables = [] then rule else act rule

let kir_designs : (string, (int * Reader.design) list) Hashtbl.t = Hashtbl.create 17

(* [~sim]: for the C++ model, which looks the tables up itself (ext_N) *)
let kdesign_of ?(sim=false) (d: design) : K.kdesign =
  let k = match Hashtbl.find_opt kir_designs d.name with Some l -> List.assoc d.unit_id l | None -> fail "%s: no design" d.name in
  let rule = k.Reader.rule in
  if sexp_of_kaction rule <> d.rule then
    fail "%s: the design read does not print back to the text ccomp wrote" d.name;
  let rule = if sim then rule else with_lookups d rule in
  let p = pos_of_int in
  if (k.Reader.pcwidth, k.Reader.regs, k.Reader.entry, k.Reader.upcalls, k.Reader.port, k.Reader.stores)
     <> (d.pcw, List.map p d.regs, p d.entry, List.map p d.upcalls, List.map p d.port, List.rev_map (fun (n, z, r, s) -> (p n, z, p r, p s)) d.stores) then
    fail "%s: the two readers disagree" d.name;
  { K.kd_name = pos_of_int (max 1 d.unit_id); kd_pc_width = k.Reader.pcwidth;
    kd_regs = k.Reader.regs; kd_entry = k.Reader.entry; kd_rule = rule;
    kd_upcalls = k.Reader.upcalls;
    kd_stores = [];   (* the adapter's, not part of the circuit: kd_stores *)
    kd_port = k.Reader.port }

(* ---------- KIR -> Kôika: the proved conversion ----------

   KoikaPackage.kpackage: the rule is KoikaUnit.krule (KIRopt's 64-bit
   multiplications, then KIRtoKoika.conva), with the reset state, the
   register widths and the scheduler of the proofs (KoikaUnit.krel_cycle).
   Kôika's backends take it as their own package type (Obj.magic: the
   records are field-for-field copies of koika/coq/Interop.v's). *)

(* Unique per unit, so that the C++ models of same-named (static)
   functions of different files do not clash at link time. *)
(* C++ reserves identifiers containing "__" and Koika renames them, so
   runs of underscores are collapsed (the unit id keeps names unique). *)
let modname d =
  let parts = List.filter (( <> ) "") (String.split_on_char '_' d.name) in
  Printf.sprintf "ursa_%s_%x" (String.concat "_" parts) d.unit_id

let coq_string s = List.init (String.length s) (String.get s)

let rec int_of_pos : K.positive -> int = function
  | K.XH -> 1 | K.XO p -> 2 * int_of_pos p | K.XI p -> 2 * int_of_pos p + 1

(* The unit; with [~port], with its bus port (UrsaBusPort.bus_design), for
   the Verilog.  The C++ model's registers are read and written directly. *)
let package ?(port=false) d : (unit, char list, unit, unit, int, K.z) Cuttlebone.Extr.koika_package_t =
  let kd = kdesign_of ~sim:(not port) d in
  if port && not (K.bus_ok kd) then fail "%s: the design cannot have a bus port (UrsaBusNet.bus_ok)" d.name;
  if port && not (K.port_ok kd) then fail "%s: a register of the bus port has an index of more than 16 bits (UrsaReqs.port_ok)" d.name;
  if port && not (K.reqs_ok kd) then fail "%s: a load that the adapter cannot make (UrsaReqs.reqs_ok)" d.name;
  let kd = if port then K.bus_design kd else kd in
  if not (K.kd_wf kd) then fail "%s: the design is not well-sized (KIRwf.kd_wf)" d.name;
  match K.kpackage (coq_string (modname d)) kd with
  | Some kp -> Obj.magic kp
  | None -> fail "%s: the design does not convert to Kôika" d.name

(* The stores that the adapter makes for the unit (RTLtoKIR, kd_stores). *)
let kd_stores d =
  let chunk = function 1 -> K.Mint8unsigned | 2 -> K.Mint16unsigned | 4 -> K.Mint32 | 8 -> K.Mint64
    | z -> fail "%s: a store of %d bytes" d.name z in
  List.rev_map (fun (n, z, r, s) -> (pos_of_int n, ((chunk z, pos_of_int r), pos_of_int s))) d.stores

(* The wrapper of the unit (UrsaWrapper.wrap): [reqs], the codes of its loads,
   in the order of the ports of the unit's circuit. *)
let wrapper d ~reread ~single name reqs : (unit, char list, unit, unit, int, K.z) Cuttlebone.Extr.koika_package_t * K.kdesign =
  let codes = List.map (fun c -> kz_of_z (Z.of_int c)) reqs and stores = kd_stores d in
  let waits = d.fast || reqs <> [] || stores <> [] in
  let hold = kz_of_z (Z.of_int (if waits then Board.hold else 0)) and single = single && reqs <> [] in
  if not (K.wrap_ok codes stores hold reread waits single) then fail "%s: no wrapper for this unit (UrsaWrapper.wrap_ok)" d.name;
  match K.wrapper_package (coq_string name) codes stores hold reread waits single with
  | Some kp -> Obj.magic kp, K.wrap codes stores hold reread waits single
  | None -> fail "%s: the wrapper does not convert to Kôika" d.name

(* The poller (UrsaPoller.poller_design), the same for every unit. *)
let poller name : (unit, char list, unit, unit, int, K.z) Cuttlebone.Extr.koika_package_t =
  match K.poller_package (coq_string name) with
  | Some kp -> Obj.magic kp
  | None -> fail "%s: the poller does not convert to Kôika" name

(* The circuit that asks for the loads ahead (UrsaAhead.ahead_design). *)
let asker d name reqs : (unit, char list, unit, unit, int, K.z) Cuttlebone.Extr.koika_package_t * K.kdesign =
  let codes = List.map (fun c -> kz_of_z (Z.of_int c)) reqs in
  if not (K.ahead_ok codes) then fail "%s: not with -ahead (UrsaAhead.ahead_ok)" d.name;
  match K.ahead_package (coq_string name) codes with
  | Some kp -> Obj.magic kp, K.ahead_design codes
  | None -> fail "%s: the circuit of -ahead does not convert to Kôika" d.name

let sim_package : K.z Cuttlebone.Extr.sim_package_t = Obj.magic K.ksim
let verilog_package : K.z Cuttlebone.Extr.verilog_package_t = Obj.magic K.kverilog

(* ---------- MMIO bus (simulation) ---------- *)

(* Register indices, as in KIR.kreg_index *)
let idx_cmd = 0 and idx_status = 1 and idx_pc = 2 and idx_ret = 3
let idx_pseudo r = 16 + r

(* The bus.  Every C file with hardware functions gets its own
   ursa_sim.cpp; the units of all of them register, at start-up, in one
   registry (an [inline] function: a single instance in the program), and
   the __ursa_mmio_* entry points are weak, identical definitions. *)

(* Upcall kinds, in the order of ursa_unit_stats::kinds (ursa/ocaml/PrintKIR.ml). *)
let upcall_kinds =
  List.mapi (fun i k -> (k, i))
    ["load-stack"; "store-stack"; "load"; "store"; "call"; "builtin"; "cond"; "op"; "other"]

let rec ext_codes (s: S.t) : int list =
  match s with
  | S.List (S.Atom "ext" :: f :: l) -> int_of f :: List.concat_map ext_codes l
  | S.List l -> List.concat_map ext_codes l
  | S.Atom _ -> []

(* A unit whose Verilog, with its board wrapper (board.ml), runs in
   Verilator (URSA_VERILATOR=1, for tests): the same read and write
   functions as the C++ model, as AXI transactions; the memory answers from
   the process's own memory. *)
let bus_unit_verilated buf dir d =
  let p fmt = Printf.bprintf buf fmt in
  let m = modname d in
  let v = "V" ^ m in
  p "\n// ---------------- unit %d: %s (Verilog, Verilator) ----------------\n" d.unit_id d.name;
  (* one file for all the units: each brings Verilator's "precompiled" header *)
  p "#undef VL_PCH_INCLUDED\n#include \"%s/%s.h\"\n" v v;
  Array.iter (fun f -> if Filename.check_suffix f ".cpp" then p "#include \"%s/%s\"\n" v f)
    (let a = Sys.readdir (Filename.concat dir v) in Array.sort compare a; a);
  p "namespace %s_ns {\nstruct unit_t {\n  VerilatedContext cx; %s* t; std::uint64_t cycles = 0, words_read = 0, words_written = 0; unsigned wwait = 0; bool aw = false, w = false;\n" m v;
  p {|  std::uint64_t waddr = 0, wdata = 0; unsigned wstrb = 0;
  // the reads that are not answered: the address, and when the answer comes; at most URSA_READS of them (default: 1)
  struct read_t { std::uint64_t a, at; }; std::deque<read_t> reads;
  static std::size_t depth() { static const char* e = std::getenv("URSA_READS"); static std::size_t d = e && *e ? std::strtoul(e, nullptr, 0) : 1; return d ? d : 1; }
  // What AXI forbids: a valid signal that goes down, or whose data change, before it is taken; an answer that nobody asked for
  struct wire_t { bool on = false; std::uint64_t a = 0, b = 0; } har, haw, hw, hsr; bool hsb = false; int owed = 0, asked = 0;
  static void bad(const char* s) { std::fprintf(stderr, "AXI: %%s\n", s); std::abort(); }
  static void keep(wire_t& h, bool valid, bool taken, std::uint64_t a, std::uint64_t b, const char* s) {
    if (h.on && !(valid && a == h.a && b == h.b)) bad(s);
    h.on = valid && !taken; h.a = a; h.b = b;
  }
  static constexpr std::uint64_t junk = 0xdeadbeefdeadbeefull;   // on data and errors while the valid signal is low
  static bool now() { return ursa_jitter() < 5; }                // always without URSA_JITTER
  void tick() {
    // the memory: accepts at once (URSA_JITTER: or later, address and data each on its own), answers after URSA_MEM_LATENCY
    t->m_arready = reads.size() < depth() && now(); t->m_awready = !aw && now(); t->m_wready = !w && now(); t->s_bready = now(); t->eval();
    bool ar = t->m_arvalid && t->m_arready, awh = t->m_awvalid && t->m_awready, wh = t->m_wvalid && t->m_wready;
    bool rdone = t->m_rvalid && t->m_rready, bdone = t->m_bvalid && t->m_bready;
    std::uint64_t ra = t->m_araddr, wa = t->m_awaddr, wd = t->m_wdata; unsigned ws = t->m_wstrb;
    keep(har, t->m_arvalid, ar, ra, 0, "m_ar changed"); keep(haw, t->m_awvalid, awh, wa, 0, "m_aw changed"); keep(hw, t->m_wvalid, wh, wd, ws, "m_w changed");
    keep(hsr, t->s_rvalid, t->s_rready, t->s_rdata, t->s_rresp, "s_r changed");
    if (hsb && !t->s_bvalid) bad("s_bvalid went down"); hsb = t->s_bvalid && !t->s_bready;
    if (t->s_bvalid && !owed) bad("s_bvalid without a write"); if (t->s_rvalid && !asked) bad("s_rvalid without a read");
    if (t->s_bvalid && t->s_bready) owed--; if (t->s_rvalid && t->s_rready) asked--;
    if (t->s_awvalid && t->s_awready) owed++; if (t->s_arvalid && t->s_arready) asked++;
    t->CLK = 1; t->eval(); cx.timeInc(1);
    if (rdone) { t->m_rvalid = 0; t->m_rdata = junk; t->m_rresp = 3; reads.pop_front(); }
    if (bdone) { t->m_bvalid = 0; t->m_bresp = 3; aw = w = false; }
    if (!t->m_rvalid && !reads.empty() && cycles >= reads.front().at) { std::uint64_t x; URSA_TOUCH(reads.front().a, 8, false, "a wrapper") std::memcpy(&x, (const void*)(std::uintptr_t) reads.front().a, 8); t->m_rdata = x; t->m_rresp = 0; t->m_rvalid = 1; }
    if (ar) words_read++;
    if (ar) reads.push_back({ra, cycles + 1 + ursa_mem_latency() + ursa_jitter()});
    if (awh) { aw = true; waddr = wa; wwait = ursa_mem_latency() + ursa_jitter(); }
    if (wh) { if (!ws) bad("a store of no bytes: an access that the program did not make"); w = true; wdata = wd; wstrb = ws; words_written++; }
    if (aw && w && !t->m_bvalid && !bdone && !awh && !wh) { if (wwait) wwait--; else {
      for (int i = 0; i < 8; i++) if (wstrb >> i & 1) { URSA_TOUCH(waddr + i, 1, true, "a wrapper") ((unsigned char*)(std::uintptr_t) waddr)[i] = (unsigned char)(wdata >> (8 * i)); }
      t->m_bresp = 0; t->m_bvalid = 1; } }
    t->CLK = 0; t->eval(); cx.timeInc(1); cycles++;
  }
|};
  p "  unit_t() { t = new %s(&cx); t->CLK = 0; t->RST_N = 0; t->s_awvalid = t->s_wvalid = t->s_arvalid = 0; t->s_bready = 1; t->s_rready = 0; t->s_wstrb = 255; t->m_rvalid = t->m_bvalid = 0; t->m_rresp = t->m_bresp = 3; t->eval(); tick(); tick(); t->RST_N = 1; }\n" v;
  p {|  // URSA_JITTER: the unit runs on while the CPU does something else
  void pause() { for (unsigned n = ursa_jitter(); n; n--) tick(); }
  std::uint64_t read(int idx) {
    while (owed) tick();
    pause(); t->s_araddr = idx * 8; t->s_arvalid = 1; t->eval();
    while (!t->s_arready) tick();
    tick(); t->s_arvalid = 0; t->s_araddr = junk; t->eval();
    for (;;) {
      t->s_rready = now(); t->eval(); bool got = t->s_rvalid && t->s_rready; std::uint64_t v = t->s_rdata;
      if (got && t->s_rresp) bad("s_rresp: an error, and the memory had none");
      tick(); if (got) { t->s_rready = 0; return v; }
    }
  }
  // address and data come together, or either first; the next write need not wait for the answer
  void write(int idx, std::uint64_t v) {
    pause(); unsigned da = now() ? 0 : ursa_jitter(), dw = now() ? 0 : ursa_jitter(); bool a = false, d = false;
    while (!a || !d) {
      t->s_awvalid = !a && !da; t->s_wvalid = !d && !dw; t->s_awaddr = t->s_awvalid ? idx * 8 : junk; t->s_wdata = t->s_wvalid ? v : junk; t->eval();
      bool ah = t->s_awvalid && t->s_awready, dh = t->s_wvalid && t->s_wready;
      tick(); a |= ah; d |= dh; if (da) da--; if (dw) dw--;
    }
    t->s_awvalid = t->s_wvalid = 0; t->s_awaddr = t->s_wdata = junk; t->eval();
    if (now()) while (owed) tick();
  }
};
}
|};
  p "static ursa_unit_stats %s_stats;\n" m;
  p "static %s_ns::unit_t& %s_get() { static %s_ns::unit_t u; return u; }\n" m m m;
  p "static std::uint64_t %s_read(int idx) { %s_stats.reads++; auto& u = %s_get(); std::uint64_t c0 = u.cycles, v = u.read(idx);\n" m m m;
  (* as ursa/board/ursa_mmio.c: BUSY after -poll or [Board.hold] cycles *)
  p "  while (idx == %d && v == 1) { %s_stats.reads++; v = u.read(idx); }\n" idx_status m;
  p "  if (idx == %d) { %s_stats.cycles += u.cycles - c0; %s_stats.mem_loads = u.words_read; %s_stats.mem_stores = u.words_written; if (v == 2) %s_stats.upcalls++; }\n" idx_status m m m m;
  p "  if (ursa_trace()) std::fprintf(stderr, \"[ursa-v] %s read %%d = 0x%%llx (cycle %%llu)\\n\", idx, (unsigned long long) v, (unsigned long long) u.cycles);\n  return v; }\n" d.name;
  p "static void %s_write(int idx, std::uint64_t v) { %s_stats.writes++; if (idx == %d && v == 1) %s_stats.starts++;\n" m m idx_cmd m;
  p "  if (ursa_trace()) std::fprintf(stderr, \"[ursa-v] %s write %%d = 0x%%llx\\n\", idx, (unsigned long long) v);\n  %s_get().write(idx, v); }\n" d.name m;
  p "static const int %s_registered = ursa_register(%d, \"%s\", %s_read, %s_write, &%s_stats);\n" m d.unit_id d.name m m m

let bus_unit buf d =
  let p fmt = Printf.bprintf buf fmt in
  let m = modname d in
  p "\n// ---------------- unit %d: %s (Koika module %s) ----------------\n" d.unit_id d.name m;
  (* requests to the adapter (KIR.KEext, -fhw-ext): memory loads (code 256 +
     size) and floating-point operations, answered within the cycle.  The
     clock waits for the slowest answer of the cycle: [ext_stall]. *)
  let codes = List.sort_uniq compare (ext_codes d.rule) in
  p "namespace %s_ns {\n" m;
  p "static std::uint64_t ext_stall = 0;\nstatic ursa_unit_stats* ext_st = nullptr;\n";
  p "struct extfuns {\n";
  List.iter (fun c ->
      p "  bits<64> ext_%d(bits<128> v) {\n    std::uint64_t a = (std::uint64_t) (v.v >> 64), b = (std::uint64_t) v.v;\n" c;
      if List.mem_assoc c d.tables then begin
        let t = List.assoc c d.tables in
        p "    (void) b; static const unsigned char t[%d] = {" (String.length t + 8);
        String.iter (fun x -> p "%d," (Char.code x)) t;
        p "0};\n    std::uint64_t r = 0; if (a < %d) std::memcpy(&r, t + a, 8);\n" (String.length t)
      end else if c >= 256 then begin
        p "    (void) b; std::uint64_t r = 0; URSA_TOUCH(a, %d, false, \"%s\") std::memcpy(&r, (const void*)(std::uintptr_t) a, %d);\n" (c - 256) d.name (c - 256);
        p "    ext_stall = std::max(ext_stall, std::max<std::uint64_t>(1, ursa_mem_latency()));\n    if (ext_st) ext_st->mem_loads++;\n";
        p "    if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: load %d byte(s) at 0x%%llx -> 0x%%llx\\n\", (unsigned long long) a, (unsigned long long) r);\n" d.name (c - 256)
      end else begin
        p "    std::uint64_t r = ursa_fpu(\"%s\", %d, a, b);\n" d.name c;
        p "    ext_stall = std::max(ext_stall, ursa_fpu_latency(%d));\n    if (ext_st) ext_st->fpu_ops++;\n" c;
        p "    if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: fpu op %d -> 0x%%llx\\n\", (unsigned long long) r);\n" d.name c
      end;
      p "    return bits<64>::mk(r);\n  }\n") codes;
  p "};\n";
  p "struct unit_t final : public module_%s<extfuns> {\n" m;
  p "  std::uint64_t cycles = 0;\n";
  p "  std::uint64_t get(int idx) {\n    auto& s = this->Log.state;\n    switch (idx) {\n";
  p "    case %d: return (std::uint64_t) s.cmd.v;\n" idx_cmd;
  p "    case %d: return (std::uint64_t) s.status.v;\n" idx_status;
  p "    case %d: return (std::uint64_t) s.pc.v;\n" idx_pc;
  p "    case %d: return (std::uint64_t) s.ret.v;\n" idx_ret;
  List.iter (fun r -> p "    case %d: return (std::uint64_t) s.%s.v;\n" (idx_pseudo r) (slot_name d r)) d.regs;
  p "    default: ursa_bad_index(\"%s\", idx); return 0;\n    }\n  }\n" d.name;
  p "  template <typename S> static void set_in(S& s, int idx, std::uint64_t v) {\n    switch (idx) {\n";
  p "    case %d: s.cmd = decltype(s.cmd)::mk(v & 3); break;\n" idx_cmd;
  p "    case %d: s.status = decltype(s.status)::mk(v & 3); break;\n" idx_status;
  p "    case %d: s.pc = decltype(s.pc)::mk(v & ((1ull << %d) - 1)); break;\n" idx_pc d.pcw;
  p "    case %d: s.ret = decltype(s.ret)::mk(v); break;\n" idx_ret;
  List.iter (fun r -> let n = slot_name d r in
               p "    case %d: s.%s = decltype(s.%s)::mk(v); break;\n" (idx_pseudo r) n n) d.regs;
  p "    default: ursa_bad_index(\"%s\", idx);\n    }\n  }\n" d.name;
  p "  void set(int idx, std::uint64_t v) { set_in(this->Log.state, idx, v); set_in(this->log.state, idx, v); }\n";
  (match d.memport with
   | [lreq; laddr; lsize; rdata; resp; sreq; saddr; sdata; ssize] ->
       let ix = idx_pseudo in
       p "  // Memory adapter: services the unit's request registers between cycles\n";
       p "  // (HWFast.v): the store port first (posted), then the load port,\n";
       p "  // which answers after URSA_MEM_LATENCY cycles (the unit waits in the\n";
       p "  // load's state).\n";
       let lports = [lreq; laddr; lsize; rdata; resp] :: d.loadports in
       p "  ursa_unit_stats* st = nullptr;\n  std::uint64_t mem_wait[%d] = {0};\n" (List.length lports);
       p "  std::uint64_t fpu_wait[%d] = {0};\n" (max 1 (List.length d.fpuports));
       (* on-chip memories (-fhw-local-mem): a frame BRAM and constant ROMs,
          selected by address; bounds latched at START from the base
          registers; two accesses per memory per cycle (dual port), one
          cycle of latency *)
       let nreg = List.length d.regions in
       p "  // on-chip memories: %s\n" (String.concat ", " (List.map (fun (k, r, o, z) -> Printf.sprintf "%s x%d%+d [%d bytes]" k r (-o) z) d.regions));
       p "  std::uint64_t rlo[%d] = {0}, rhi[%d] = {0}; int rused[%d] = {0};\n" (max 1 nreg) (max 1 nreg) (max 1 nreg);
       (* copy-in at START and write-back at the end of the writable globals
          kept on chip: one 8-byte word per cycle, plus the latency *)
       let globals = List.filter (fun (k, _, _, _) -> k = "global") d.regions in
       let copy = List.fold_left (fun c (_, _, _, z) -> c + (z + 7) / 8) 0 globals in
       p "  std::uint64_t copy_in = 0; bool copied_out = true; bool dirty[%d] = {false};\n" (max 1 nreg);
       p "  void latch() {\n";
       if globals <> [] then
         p "    copy_in = %d + ursa_mem_latency(); copied_out = false; for (auto& x : dirty) x = false;\n" copy;
       List.iteri (fun i (_, r, o, z) ->
           p "    rlo[%d] = get(%d) - (std::uint64_t)(%d); rhi[%d] = rlo[%d] + %d;\n" i (ix r) o i i z) d.regions;
       p "  }\n";
       p "  int region(std::uint64_t a, std::uint64_t n) {\n";
       List.iteri (fun i _ -> p "    if (a >= rlo[%d] && a + n <= rhi[%d]) return %d;\n" i i i) d.regions;
       p "    return -1;\n  }\n";
       p "  static void check_size(std::uint64_t n) {\n";
       p "    if (n != 1 && n != 2 && n != 4 && n != 8) { std::fprintf(stderr, \"[ursa] %s: bad memory request size %%llu\\n\", (unsigned long long) n); std::abort(); }\n  }\n" d.name;
       p "  void mem_service() {\n";
       p "    for (int i = 0; i < %d; i++) rused[i] = 0;\n" (max 1 nreg);
       (* the stores, in port order (program order) *)
       List.iter (fun sp ->
           match sp with
           | [q; a; v; z] ->
               p "    if (get(%d) != 0) {\n" (ix q);
               p "      { int g = region(get(%d), get(%d)); if (g >= 0) { rused[g]++; dirty[g] = true; if (st) st->mem_local++; } }\n" (ix a) (ix z);
               p "      std::uint64_t a = get(%d), n = get(%d), v = get(%d);\n      check_size(n);\n" (ix a) (ix z) (ix v);
               p "      URSA_TOUCH(a, n, true, \"%s\") std::memcpy((void*)(std::uintptr_t) a, &v, n);\n" d.name;
               p "      if (st) st->mem_stores++;\n";
               p "      if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: store %%llu byte(s) at 0x%%llx <- 0x%%llx\\n\", (unsigned long long) n, (unsigned long long) a, (unsigned long long) v);\n" d.name;
               p "      set(%d, 0);\n    }\n" (ix q)
           | _ -> ()) ([sreq; saddr; sdata; ssize] :: d.storeports);
       p "    bool stalled = false;\n";
       (* load ports: independent, each with its own latency (pipelined memory) *)
       List.iteri (fun j lp ->
           match lp with
           | [q; a; z; v; r] ->
               p "    if (get(%d) != 0) {\n" (ix q);
               p "      int g = region(get(%d), get(%d));\n" (ix a) (ix z);
               p "      if (g >= 0) { if (rused[g] < 2) { rused[g]++; mem_wait[%d] = ursa_mem_wait(); if (st) st->mem_local++; } else { stalled = true; } }\n" j;
               p "      if (g >= 0 && mem_wait[%d] < ursa_mem_wait()) { }\n" j;
               p "      else if (mem_wait[%d] < ursa_mem_wait()) { mem_wait[%d]++; stalled = true; }\n" j j;
               p "      else {\n        mem_wait[%d] = 0;\n" j;
               p "        std::uint64_t a = get(%d), n = get(%d), v = 0;\n        check_size(n);\n" (ix a) (ix z);
               p "        URSA_TOUCH(a, n, false, \"%s\") std::memcpy(&v, (const void*)(std::uintptr_t) a, n);\n" d.name;
               p "        set(%d, v); set(%d, 1); set(%d, 0);\n" (ix v) (ix r) (ix q);
               p "        if (st) st->mem_loads++;\n";
               p "        if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: load (port %d) %%llu byte(s) at 0x%%llx -> 0x%%llx\\n\", (unsigned long long) n, (unsigned long long) a, (unsigned long long) v);\n" d.name j;
               p "      }\n    }\n"
           | _ -> ()) lports;
       (* FPU ports: the operation is computed with the host's IEEE-754
          arithmetic (SSE on x86-64, as the CPU's code), after a latency *)
       List.iteri (fun j fp ->
           match fp with
           | [q; o; a; b; r; rs] ->
               p "    if (get(%d) != 0) {\n" (ix q);
               p "      std::uint64_t op = get(%d);\n" (ix o);
               p "      if (fpu_wait[%d] + 1 < ursa_fpu_latency(op)) { fpu_wait[%d]++; if (st) st->fpu_busy_cycles++; }\n" j j;
               p "      else {\n        fpu_wait[%d] = 0;\n" j;
               p "        std::uint64_t v = ursa_fpu(\"%s\", op, get(%d), get(%d));\n" d.name (ix a) (ix b);
               p "        set(%d, v); set(%d, 1); set(%d, 0);\n" (ix r) (ix rs) (ix q);
               p "        if (st) st->fpu_ops++;\n";
               p "        if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: fpu (port %d) op %%llu -> 0x%%llx\\n\", (unsigned long long) op, (unsigned long long) v);\n" d.name j;
               p "      }\n    }\n"
           | _ -> ()) d.fpuports;
       p "    if (stalled && st) st->mem_stall_cycles++;\n";
       p "  }\n";
       p "  void step() {\n";
       p "    if (copy_in > 0) { copy_in--; cycles++; return; }\n";
       p "    this->cycle(); cycles++; mem_service();\n";
       (* write-back of the globals the unit wrote to (dirty) *)
       p "    if (!copied_out && get(%d) != 1) {\n      copied_out = true;\n" idx_status;
       List.iteri (fun i (k, _, _, z) ->
           if k = "global" then p "      if (dirty[%d]) cycles += %d + ursa_mem_latency();\n" i ((z + 7) / 8)) d.regions;
       p "    }\n";
       p "  }\n"
   | _ ->
       if codes = [] then p "  void step() { this->cycle(); cycles++; }\n"
       else p "  void step() {\n    ext_stall = 0; this->cycle(); cycles += 1 + ext_stall;\n    if (ext_st) ext_st->mem_stall_cycles += ext_stall;\n  }\n");
  if d.stores <> [] then begin
    (* the unit stopped with status 0 and an address in [ret] at a store
       (HWFast.xstore): perform it, then resume the unit at the next node *)
    p "  bool service_store() {\n    if (get(%d) != 0 || get(%d) != 0) return false;\n" idx_status idx_cmd;
    p "    std::uint64_t a = get(%d), v;\n    switch (get(%d)) {\n" idx_ret idx_pc;
    List.iter (fun (n, z, r, s) ->
        p "    case %d: v = get(%d); URSA_TOUCH(a, %d, true, \"%s\") std::memcpy((void*)(std::uintptr_t) a, &v, %d); set(%d, %d);\n" n (idx_pseudo r) z d.name z idx_pc s;
        p "      if (ursa_trace()) std::fprintf(stderr, \"[ursa]   hw %s: store %d byte(s) at 0x%%llx <- 0x%%llx\\n\", (unsigned long long) a, (unsigned long long) v);\n      break;\n" d.name z) d.stores;
    p "    default: return false;\n    }\n    set(%d, 2); cycles++;\n    if (ext_st) ext_st->mem_stores++;\n    return true;\n  }\n" idx_cmd
  end else p "  bool service_store() { return false; }\n";
  p "};\n}\n";
  p "static const char* %s_desc(std::uint64_t pc) {\n  switch (pc) {\n" m;
  List.iter (fun (n, txt) -> p "  case %d: return %S;\n" n txt) d.descs;
  p "  default: return \"?\";\n  }\n}\n";
  p "static int %s_kind(std::uint64_t pc) {\n  switch (pc) {\n" m;
  List.iter (fun (n, k) ->
      let i = match List.assoc_opt k upcall_kinds with Some i -> i | None -> List.length upcall_kinds - 1 in
      p "  case %d: return %d;\n" n i) d.kinds;
  p "  default: return %d;\n  }\n}\n" (List.length upcall_kinds - 1);
  p "static %s_ns::unit_t* %s_inst = nullptr;\n" m m;
  p "static ursa_unit_stats %s_stats;\n" m;
  p "static unsigned %s_base = 0;  // MMIO window on a real SoC (informative)\n" m;
  (if d.memport <> [] then
     p "static %s_ns::unit_t& %s_get() { if (!%s_inst) { %s_inst = new %s_ns::unit_t(); %s_inst->st = &%s_stats; } return *%s_inst; }\n" m m m m m m m m
   else
     p "static %s_ns::unit_t& %s_get() { if (!%s_inst) { %s_inst = new %s_ns::unit_t(); %s_ns::ext_st = &%s_stats; } return *%s_inst; }\n" m m m m m m m m);
  (* read *)
  p "static std::uint64_t %s_read(int idx) {\n  char nb[16];\n  auto& u = %s_get();\n" m m;
  p "  %s_stats.reads++;\n" m;
  p "  if (idx == %d) {\n" idx_status;
  p "    std::uint64_t c0 = u.cycles;\n";
  p "    auto t0 = std::chrono::steady_clock::now();\n";
  p "    // The CPU would spin here; the simulator just advances the clock.\n";
  p "    if (ursa_profile()) {\n";
  p "      while ((u.get(%d) == 1 || u.get(%d) != 0 || u.service_store()) && u.cycles - c0 < URSA_MAX_CYCLES) {\n" idx_status idx_cmd;
  p "        if (u.get(%d) == 1) %s_stats.pc_cycles[u.get(%d)]++;\n        u.step();\n      }\n" idx_status m idx_pc;
  p "    } else\n";
  p "    while ((u.get(%d) == 1 || u.get(%d) != 0 || u.service_store()) && u.cycles - c0 < URSA_MAX_CYCLES) u.step();\n" idx_status idx_cmd;
  p "    %s_stats.sim_ns += (std::uint64_t) std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - t0).count();\n" m;
  p "    %s_stats.cycles += u.cycles - c0;\n" m;
  p "    std::uint64_t st = u.get(%d);\n" idx_status;
  p "    if (st == 2) { %s_stats.upcalls++; %s_stats.kinds[%s_kind(u.get(%d))]++; }\n" m m m idx_pc;
  p "    if (ursa_trace()) {\n";
  p "      std::fprintf(stderr, \"[ursa]   hw %s: ran %%llu cycle(s) (total %%llu) -> status %%s\", (unsigned long long)(u.cycles - c0), (unsigned long long)u.cycles, ursa_status_name(st));\n" d.name;
  p "      if (st == 2) std::fprintf(stderr, \" at RTL node %%llu: %%s\", (unsigned long long)u.get(%d), %s_desc(u.get(%d)));\n" idx_pc m idx_pc;
  p "      std::fprintf(stderr, \"\\n\");\n    }\n";
  p "    return st;\n  }\n";
  p "  std::uint64_t v = u.get(idx);\n";
  p "  if (ursa_trace()) std::fprintf(stderr, \"[ursa]   cpu <- MMIO[0x%%08x] %s.%%s = 0x%%llx\\n\", %s_base + idx * 8, ursa_reg_name(idx, nb), (unsigned long long)v);\n" d.name m;
  p "  return v;\n}\n";
  (* write *)
  p "static void %s_write(int idx, std::uint64_t v) {\n  char nb[16];\n" m;
  p "  %s_stats.writes++;\n" m;
  p "  if (idx == %d && v == 1) %s_stats.starts++;\n" idx_cmd m;
  p "  if (idx == %d && v == 2) %s_stats.resumes++;\n" idx_cmd m;
  p "  if (ursa_trace()) {\n";
  p "    if (idx == %d) std::fprintf(stderr, \"[ursa] cpu -> MMIO[0x%%08x] %s.cmd = %%s\\n\", %s_base, v == 1 ? \"START\" : v == 2 ? \"RESUME\" : \"NONE\");\n" idx_cmd d.name m;
  p "    else std::fprintf(stderr, \"[ursa]   cpu -> MMIO[0x%%08x] %s.%%s = 0x%%llx\\n\", %s_base + idx * 8, ursa_reg_name(idx, nb), (unsigned long long)v);\n" d.name m;
  p "  }\n  %s_get().set(idx, v);\n" m;
  if d.memport <> [] then p "  if (idx == %d && v == 1) %s_get().latch();\n" idx_cmd m;
  p "}\n";
  p "static const int %s_registered = (%s_base = ursa_register(%d, \"%s\", %s_read, %s_write, &%s_stats), 1);\n"
    m m d.unit_id d.name m m m

let bus ?verilated buf (ds: design list) =
  let p fmt = Printf.bprintf buf fmt in
  p "// Generated by ursa-hwgen. Do not edit.\n";
  p "// MMIO bus connecting CompCert-compiled software to Cuttlesim models\n";
  p "// of the hardware units. Set URSA_TRACE=1 to see the protocol.\n";
  p "#include <chrono>\n#include <cstdint>\n#include <cstdio>\n#include <cstdlib>\n#include <cstring>\n#include <deque>\n#include <map>\n";
  (* tests: a header that sees each access of a circuit to memory (ursa/tests/saved.h) *)
  (match Sys.getenv_opt "URSA_WATCH" with
   | Some h when h <> "" -> p "#include \"%s\"\n" h
   | _ -> p "#define URSA_ENTER\n#define URSA_TOUCH(a, n, w, who)\n");
  List.iter (fun d -> p "#include \"%s.hpp\"\n" (modname d)) ds;
  Buffer.add_string buf {|
// ---- shared by all the hardware units of the program ----
// Performance counters of a unit, written at exit to the file named by
// URSA_STATS (format "ursa-stats-1", docs/performance.md).  A board's MMIO
// runtime writes the same format, with cycles from the unit's counter.
struct ursa_unit_stats {
  std::uint64_t starts = 0, resumes = 0, upcalls = 0, cycles = 0;
  std::uint64_t reads = 0, writes = 0, sim_ns = 0;
  std::uint64_t kinds[9] = {0};   // upcalls by kind, as in ursa_kind_names
  std::uint64_t mem_loads = 0, mem_stores = 0, mem_stall_cycles = 0;  // memory port
  std::uint64_t mem_local = 0;   // of which on-chip (-fhw-local-mem)
  std::uint64_t fpu_ops = 0, fpu_busy_cycles = 0;   // floating-point unit (-fhw-fpu)
  std::map<std::uint64_t, std::uint64_t> pc_cycles;  // URSA_PROFILE=1: busy cycles by state (RTL node)
};
static int ursa_profile() {
  static int p = -1;
  if (p < 0) { const char* e = std::getenv("URSA_PROFILE"); p = (e && *e && *e != '0') ? 1 : 0; }
  return p;
}
static const char* const ursa_kind_names[9] =
  {"load-stack", "store-stack", "load", "store", "call", "builtin", "cond", "op", "other"};
struct ursa_unit_entry {
  const char* name;
  std::uint64_t (*read)(int);
  void (*write)(int, std::uint64_t);
  ursa_unit_stats* stats;
};
inline std::map<int, ursa_unit_entry>& ursa_units();
inline void ursa_dump_stats() {
  const char* path = std::getenv("URSA_STATS");
  if (!path || !*path) return;
  std::FILE* f = std::fopen(path, "w");
  if (!f) return;
  std::fprintf(f, "{\"format\": \"ursa-stats-1\", \"target\": \"cuttlesim\", \"units\": [");
  bool first = true;
  for (auto& kv : ursa_units()) {
    const ursa_unit_stats& s = *kv.second.stats;
    std::fprintf(f, "%s\n {\"id\": %d, \"name\": \"%s\", \"starts\": %llu, \"resumes\": %llu, "
                 "\"upcalls\": %llu, \"cycles\": %llu, \"mmio_reads\": %llu, \"mmio_writes\": %llu, "
                 "\"sim_ns\": %llu, \"mem_loads\": %llu, \"mem_stores\": %llu, \"mem_stall_cycles\": %llu, \"mem_local\": %llu, \"fpu_ops\": %llu, "
                 "\"upcall_kinds\": {", first ? "" : ",", kv.first, kv.second.name,
                 (unsigned long long)s.starts, (unsigned long long)s.resumes,
                 (unsigned long long)s.upcalls, (unsigned long long)s.cycles,
                 (unsigned long long)s.reads, (unsigned long long)s.writes,
                 (unsigned long long)s.sim_ns, (unsigned long long)s.mem_loads,
                 (unsigned long long)s.mem_stores, (unsigned long long)s.mem_stall_cycles,
                 (unsigned long long)s.mem_local, (unsigned long long)s.fpu_ops);
    for (int k = 0; k < 9; k++)
      std::fprintf(f, "%s\"%s\": %llu", k ? ", " : "", ursa_kind_names[k], (unsigned long long)s.kinds[k]);
    std::fprintf(f, "}");
    if (!s.pc_cycles.empty()) {
      std::fprintf(f, ", \"pc_cycles\": {");
      bool f1 = true;
      for (auto& pc : s.pc_cycles) { std::fprintf(f, "%s\"%llu\": %llu", f1 ? "" : ", ", (unsigned long long)pc.first, (unsigned long long)pc.second); f1 = false; }
      std::fprintf(f, "}");
    }
    std::fprintf(f, "}");
    first = false;
  }
  std::fprintf(f, "\n]}\n");
  std::fclose(f);
}
inline std::map<int, ursa_unit_entry>& ursa_units() {
  static std::map<int, ursa_unit_entry> m;
  // registered after m is built, so it runs before m is destroyed
  static const bool dump_registered = (std::atexit(ursa_dump_stats), true);
  (void) dump_registered;
  return m;
}
inline unsigned ursa_register(int id, const char* name,
                              std::uint64_t (*rd)(int), void (*wr)(int, std::uint64_t),
                              ursa_unit_stats* stats) {
  auto& m = ursa_units();
  auto it = m.find(id);
  if (it != m.end()) {
    std::fprintf(stderr, "[ursa] hardware unit number %d is used by both %s and %s\n", id, it->second.name, name);
    std::abort();
  }
  unsigned slot = (unsigned) m.size();
  m[id] = ursa_unit_entry{name, rd, wr, stats};
  return 0x40000000u + slot * 0x10000u;
}
inline ursa_unit_entry& ursa_lookup(int id) {
  auto& m = ursa_units();
  auto it = m.find(id);
  if (it == m.end()) { std::fprintf(stderr, "[ursa] unknown hardware unit %d\n", id); std::abort(); }
  return it->second;
}
extern "C" {
__attribute__((weak)) int __ursa_mmio_read_i32(int unit, int idx) { URSA_ENTER return (int)(std::uint32_t) ursa_lookup(unit).read(idx); }
__attribute__((weak)) long long __ursa_mmio_read_i64(int unit, int idx) { URSA_ENTER return (long long) ursa_lookup(unit).read(idx); }
__attribute__((weak)) float __ursa_mmio_read_f32(int unit, int idx) { URSA_ENTER std::uint32_t b = (std::uint32_t) ursa_lookup(unit).read(idx); float f; std::memcpy(&f, &b, 4); return f; }
__attribute__((weak)) double __ursa_mmio_read_f64(int unit, int idx) { URSA_ENTER std::uint64_t b = ursa_lookup(unit).read(idx); double f; std::memcpy(&f, &b, 8); return f; }
__attribute__((weak)) void __ursa_mmio_write_i32(int unit, int idx, int v) { URSA_ENTER ursa_lookup(unit).write(idx, (std::uint64_t)(std::uint32_t) v); }
__attribute__((weak)) void __ursa_mmio_write_i64(int unit, int idx, long long v) { URSA_ENTER ursa_lookup(unit).write(idx, (std::uint64_t) v); }
__attribute__((weak)) void __ursa_mmio_write_f32(int unit, int idx, float v) { URSA_ENTER std::uint32_t b; std::memcpy(&b, &v, 4); ursa_lookup(unit).write(idx, b); }
__attribute__((weak)) void __ursa_mmio_write_f64(int unit, int idx, double v) { URSA_ENTER std::uint64_t b; std::memcpy(&b, &v, 8); ursa_lookup(unit).write(idx, b); }
}

// ---- local to this file ----
static void ursa_bad_index(const char* u, int idx) {
  std::fprintf(stderr, "[ursa] bad MMIO register %d for unit %s\n", idx, u); std::abort();
}
static int ursa_trace() {
  static int t = -1;
  if (t < 0) { const char* e = std::getenv("URSA_TRACE"); t = (e && *e && *e != '0') ? 1 : 0;
    if (t) std::setvbuf(stdout, nullptr, _IONBF, 0); /* interleave program output with the trace */ }
  return t;
}
static const std::uint64_t URSA_MAX_CYCLES = 1ull << 40;
// Latency of a load through a unit's memory port, in cycles beyond the
// first (URSA_MEM_LATENCY; 0: a single-cycle on-chip memory).
// URSA_JITTER=SEED (Verilog only): random delays, up to 7 cycles
static unsigned ursa_jitter() {
  static const char* e = std::getenv("URSA_JITTER");
  static std::uint64_t x = e ? std::strtoull(e, nullptr, 10) * 2654435761u + 1 : 0;
  if (!e) return 0;
  x ^= x << 13; x ^= x >> 7; x ^= x << 17; return (unsigned) (x >> 20) & 7;
}
static std::uint64_t ursa_mem_latency() {
  static long long l = -1;
  if (l < 0) { const char* e = std::getenv("URSA_MEM_LATENCY"); l = (e && *e) ? std::atoll(e) : 0; if (l < 0) l = 0; }
  return (std::uint64_t) l;
}
// A load issued (request registers written) in cycle t has its data usable
// in cycle t + URSA_MEM_LATENCY (at least t + 1): the request registers are
// the memory's input registers, as in Bambu's memory model.  The adapter
// runs after each cycle, so it waits latency - 1 cycles before answering.
static std::uint64_t ursa_mem_wait() {
  std::uint64_t l = ursa_mem_latency();
  return l > 0 ? l - 1 : 0;
}
// The floating-point unit (-fhw-fpu; operation codes of HWFast.fpu_op).
// Doubles are IEEE bits; singles and ints are zero-extended 32 bits.
// Out-of-range conversions give x86's "integer indefinite" (the result is
// undefined in CompCert's semantics).  Latencies are those of pipelined
// FloPoCo/HardFloat operators at about 100-150 MHz.
static std::uint64_t ursa_fpu_latency(std::uint64_t op) {
  switch (op) {
  case 1: case 2: case 3: case 5: case 6: case 7: return 3;   // add, sub, mul
  case 4: return 20; case 8: return 10;                        // div
  case 9: case 10: case 11: case 12: case 13: case 14:
  case 15: case 16: case 17: case 18: return 2;                // conversions
  default: return 1;                                           // neg, abs, min, max, compare
  }
}
static double ursa_d(std::uint64_t x) { double d; std::memcpy(&d, &x, 8); return d; }
static float ursa_s(std::uint64_t x) { std::uint32_t w = (std::uint32_t) x; float f; std::memcpy(&f, &w, 4); return f; }
static std::uint64_t ursa_bd(double d) { std::uint64_t x; std::memcpy(&x, &d, 8); return x; }
static std::uint64_t ursa_bs(float f) { std::uint32_t w; std::memcpy(&w, &f, 4); return w; }
static std::uint64_t ursa_i32(double d) {
  if (!(d > -2147483649.0 && d < 2147483648.0)) return 0x80000000u;
  return (std::uint32_t) (std::int32_t) d;
}
static std::uint64_t ursa_i64(double d) {
  if (!(d >= -9223372036854775808.0 && d < 9223372036854775808.0)) return 0x8000000000000000ull;
  return (std::uint64_t) (std::int64_t) d;
}
static std::uint64_t ursa_i64s(float f) {
  if (!(f >= -9223372036854775808.0f && f < 9223372036854775808.0f)) return 0x8000000000000000ull;
  return (std::uint64_t) (std::int64_t) f;
}
static bool ursa_cmp(int c, double a, double b) {
  switch (c) { case 0: return a == b; case 1: return a != b; case 2: return a < b;
               case 3: return a <= b; case 4: return a > b; default: return a >= b; }
}
static std::uint64_t ursa_fpu(const char* unit, std::uint64_t op, std::uint64_t a, std::uint64_t b) {
  switch (op) {
  case 1: return ursa_bd(ursa_d(a) + ursa_d(b));
  case 2: return ursa_bd(ursa_d(a) - ursa_d(b));
  case 3: return ursa_bd(ursa_d(a) * ursa_d(b));
  case 4: return ursa_bd(ursa_d(a) / ursa_d(b));
  case 5: return ursa_bs(ursa_s(a) + ursa_s(b));
  case 6: return ursa_bs(ursa_s(a) - ursa_s(b));
  case 7: return ursa_bs(ursa_s(a) * ursa_s(b));
  case 8: return ursa_bs(ursa_s(a) / ursa_s(b));
  case 9: return ursa_bs((float) ursa_d(a));
  case 10: return ursa_bd((double) ursa_s(a));
  case 11: return ursa_i32(ursa_d(a));
  case 12: return ursa_bd((double) (std::int32_t) (std::uint32_t) a);
  case 13: return ursa_i32((double) ursa_s(a));
  case 14: return ursa_bs((float) (std::int32_t) (std::uint32_t) a);
  case 15: return ursa_i64(ursa_d(a));
  case 16: return ursa_bd((double) (std::int64_t) a);
  case 17: return ursa_i64s(ursa_s(a));
  case 18: return ursa_bs((float) (std::int64_t) a);
  case 19: return a ^ 0x8000000000000000ull;
  case 20: return a & 0x7fffffffffffffffull;
  case 21: return (a ^ 0x80000000u) & 0xffffffffu;
  case 22: return a & 0x7fffffffu;
  case 23: return ursa_d(a) > ursa_d(b) ? a : b;   // Op.float_max
  case 24: return ursa_d(a) < ursa_d(b) ? a : b;   // Op.float_min
  default:
    if (op >= 32 && op < 64) {
      int c = (int) (op & 7);
      bool r = op < 48 ? ursa_cmp(c, ursa_d(a), ursa_d(b)) : ursa_cmp(c, ursa_s(a), ursa_s(b));
      if ((op >= 40 && op < 48) || op >= 56) r = !r;
      return r ? 1 : 0;
    }
    std::fprintf(stderr, "[ursa] %s: bad FPU operation %llu\n", unit, (unsigned long long) op);
    std::abort();
  }
}
static const char* ursa_reg_name(int idx, char* buf) {
  switch (idx) { case 0: return "cmd"; case 1: return "status"; case 2: return "pc"; case 3: return "ret"; }
  std::snprintf(buf, 16, "x%d", idx - 16); return buf;
}
static const char* ursa_status_name(std::uint64_t s) {
  switch (s) { case 0: return "IDLE"; case 1: return "BUSY"; case 2: return "UPCALL"; default: return "DONE"; }
}
|};
  match verilated with
  | None -> List.iter (fun d -> bus_unit buf d) ds
  | Some dir ->
      p "#include \"verilated.cpp\"\n#include \"verilated_threads.cpp\"\n#include \"verilated_dpi.cpp\"\n";
      p "extern \"C\" unsigned long long ursa_fpu_dpi(int op, unsigned long long a, unsigned long long b) { return ursa_fpu(\"fpu\", op, a, b); }\n";
      List.iter (fun d -> bus_unit_verilated buf dir d) ds

(* ---------- constant time (ct.ml) ---------- *)

(* the registers that the CPU sets to addresses of globals: name, register,
   offset (from the text of the instruction, PrintRTL) *)
let globals_of (d: design) =
  let re = Str.regexp "[^x]*x\\([0-9]+\\) = &?\\([A-Za-z_$][A-Za-z0-9_$.]*\\)\\( [+] \\(-?[0-9]+\\)\\)?" in
  List.filter_map (fun (_, s) ->
      if Str.string_match re s 0 then
        let r = int_of_string (Str.matched_group 1 s) and g = Str.matched_group 2 s in
        let o = try int_of_string (Str.matched_group 4 s) with Not_found -> 0 in
        if List.mem r d.bases && g <> "stack" then Some (g, r, o) else None
      else None) d.descs

let constant_time specs (ds: design list) =
  let fail m = fail "%s" m in
  try
  List.iter (fun s ->
      let sp = Ct.parse_spec s in
      match List.filter (fun d -> d.name = sp.Ct.fn) ds with
      | [] -> fail (Printf.sprintf "-constant-time: there is no unit %s" sp.Ct.fn)
      | l ->
          List.iter (fun d ->
              if d.memport <> [] then fail (Printf.sprintf "%s: constant time: not for the old memory ports (-fhw-memport)" d.name);
              let kd = { (kdesign_of d) with K.kd_stores = kd_stores d } in
              List.iter print_endline (Ct.describe_public ~names:d.names ~decls:d.decls ~arity:(List.length d.params) sp);
              match Ct.check kd ~pos:pos_of_int ~params:d.params ~names:d.names ~bases:d.bases ~globals:(globals_of d) ~services:d.services sp with
              | Ok m -> Printf.printf "%s: %s\n%!" d.name m
              | Error m -> fail (Printf.sprintf "%s: constant time: rejected: %s" d.name m)) l)
    specs
  with Ct.Bad m -> fail m

(* ---------- main ---------- *)

let () =
  let input = ref "" and outdir = ref "" and verilog = ref true
  and ct = ref [] and reread = ref (Sys.getenv_opt "URSA_REREAD" <> Some "0") and poll = ref (Sys.getenv_opt "URSA_POLL" = Some "1") and ahead = ref (Sys.getenv_opt "URSA_AHEAD" = Some "1") and designs_too = ref false in
  Arg.parse
    [ "-o", Arg.Set_string outdir, "DIR output directory";
      "-no-verilog", Arg.Clear verilog, " do not generate Verilog";
      "-designs", Arg.Set designs_too, " also write the designs that the theorems are about, NAME_core.design etc., for check_verilog.py";
      "-constant-time", Arg.String (fun s -> ct := s :: !ct), "FUNC[:public=x,y,...][:mem=x+k,...][:result=g,...][:release=g,...][:keep][:with-calls] check that the cycles and the addresses of a unit, and what it gives to the CPU, depend on these parameters only (docs/constant-time.md)";
      "-no-reread", Arg.Clear reread, " the board wrapper goes on under the same read of the CPU after a store of a unit: fewer reads, not covered by ursa_board (UrsaWrapper; also URSA_REREAD=0)";
      "-ahead", Arg.Set ahead, " a circuit between the wrapper and the memory asks for all loads of a clock cycle before the first is answered; for a memory bus that takes several reads (docs/correctness.md section 6a; also URSA_AHEAD=1). Not with -poll";
      "-poll", Arg.Set poll, " the board wrapper answers each read of the status within 32 cycles, and the unit runs between the reads; the MMIO functions have to loop (ursa/board/ursa_mmio.c, -DURSA_POLL; docs/polling.md; also URSA_POLL=1). Not for units with floating point" ]
    (fun s -> input := s) "ursa-hwgen prog.kir -o DIR";
  if !input = "" || !outdir = "" then fail "usage: ursa-hwgen prog.kir -o DIR";
  let text = In_channel.with_open_text !input In_channel.input_all in
  let sexps = match Parsexp.Many.parse_string text with
    | Ok l -> l | Error e -> fail "parse error: %s" (Parsexp.Parse_error.message e) in
  let designs = List.map parse_design sexps in
  let kir = try Reader.designs text with KirText.Bad e -> fail "%s" e in
  if List.length kir <> List.length designs then fail "the two readers disagree";
  List.iter2 (fun d k -> Hashtbl.replace kir_designs d.name ((d.unit_id, k) :: Option.value ~default:[] (Hashtbl.find_opt kir_designs d.name))) designs kir;
  if Sys.getenv_opt "URSA_HWGEN_STATS" <> None then
    List.iter (fun d ->
        Printf.eprintf "ursa-hwgen: %s: %d registers\n" d.name (List.length d.regs)) designs;
  if !poll && !ahead then fail "-ahead: not with -poll";
  if !ahead && not !reread then fail "-ahead: not with -no-reread";
  if !poll && not !reread then fail "-poll needs the wrapper that answers after each store: not with -no-reread";
  constant_time (List.rev !ct) designs;
  (try Sys.mkdir !outdir 0o755 with Sys_error _ -> ());
  List.iter (fun d ->
      let kp = package d in
      Backends.Cpp.main !outdir `Hpp (Backends.Cpp.input_of_sim_package kp sim_package);
      let port = d.memport = [] in   (* not for the old memory ports *)
      if !verilog then
        Backends.Rtl.main !outdir (modname d)
          (Cuttlebone.Graphs.graph_of_verilog_package (package ~port d) verilog_package);
      (* the unit with its board wrapper (not for the old memory ports) *)
      if !verilog && d.memport = [] then begin
        let m = modname d and kd = kdesign_of d in
        let file s = Filename.concat !outdir (m ^ s ^ ".v") in
        let read s = In_channel.with_open_text (file s) In_channel.input_all in
        let srcs = List.sort_uniq compare (List.map (fun (_, _, r, _) -> r) d.stores) in
        let core, reqs = Board.core ~name:m ~pcw:d.pcw ~rd:(int_of_pos (K.rdreg kd)) ~srcs (read "") in
        let text =
          if List.exists (fun c -> c < 256) reqs then begin
            if !poll then Printf.eprintf "ursa-hwgen: %s: floating point: a wrapper without -poll\n" d.name;
            Boardfp.top ~reread:!reread ~name:m ~pcw:d.pcw ~srcs ~stores:d.stores ~reqs ~core
          end else begin
            (* The theorems are for every order of the loads on the ports
               (UrsaAdapterUnit.load_order), if each is a load of the design, and
               there at most as often: checked for their sizes. *)
            let count c l = List.length (List.filter (( = ) c) l) in
            let loads = List.map (fun ((f, _), _) -> Z.to_int (z_of_kz f)) (K.gates kd) in
            if List.exists (fun c -> count c reqs > count c loads) reqs then fail "%s: the circuit has a load that the design has not" d.name;
            let text s kp =
              Backends.Rtl.main !outdir (m ^ s) (Cuttlebone.Graphs.graph_of_verilog_package kp verilog_package);
              let t = read s in Sys.remove (file s); t in
            let kp, kw = wrapper d ~reread:!reread ~single:(K.single_ok kd && not !poll) (m ^ "_ctl") reqs in
            let ctl = text "_ctl" kp in
            if !designs_too then begin
              let write s k codes = Out_channel.with_open_text (Filename.concat !outdir (m ^ s ^ ".design")) (fun oc -> output_string oc (design_text k codes)) in
              let kb = K.bus_design kd in
              (* the rule that the unit's netlist is made of (KoikaUnit.krule, KIRopt.orule_kcycle) *)
              write "_core" { kb with K.kd_rule = K.orule (K.kreg_width kb) kb.K.kd_rule } reqs; write "_ctl" kw [];
              if !poll then write "_poll" K.poller_design []
            end;
            let poll = if !poll then Some (text "_poll" (poller (m ^ "_poll"))) else None in
            (* a unit that makes one load at a time has nothing to ask ahead *)
            let ask =
              if !ahead && List.length reqs > 1 && not (K.single_ok kd) then begin
                let kp, ka = asker d (m ^ "_ask") reqs in
                if !designs_too then Out_channel.with_open_text (Filename.concat !outdir (m ^ "_ask.design")) (fun oc -> output_string oc (design_text ka []));
                Some (text "_ask" kp)
              end else None in
            Board.top ~poll ~ask ~name:m ~pcw:d.pcw ~srcs ~reqs ~core ~ctl
          end in
        Out_channel.with_open_text (file "_top") (fun oc -> output_string oc text)
      end)
    designs;
  let verilated =
    match Sys.getenv_opt "URSA_VERILATOR" with
    | Some fpu when !verilog ->   (* the path of a floating-point unit for simulation *)
        List.iter (fun d ->
            let m = modname d in
            let q = Filename.quote in
            let cmd = Printf.sprintf
                "verilator --cc --preproc-token-limit 10000000 -Wno-fatal -Wno-lint -Wno-style --prefix V%s --top-module %s_top --Mdir %s %s %s >%s 2>&1"
                m m (q (Filename.concat !outdir ("V" ^ m))) (q (Filename.concat !outdir (m ^ "_top.v"))) (q fpu)
                (q (Filename.concat !outdir (m ^ ".verilator.log"))) in
            if d.memport <> [] then fail "URSA_VERILATOR: %s has the old memory ports" d.name;
            if Sys.command cmd <> 0 then fail "verilator failed: %s.verilator.log" m) designs;
        Some !outdir
    | Some f when f <> "" -> fail "URSA_VERILATOR asks for a simulation of the Verilog, and -fno-hardware-verilog for none"
    | _ -> None in
  let buf = Buffer.create 4096 in
  bus ?verilated buf designs;
  Out_channel.with_open_text (Filename.concat !outdir "ursa_sim.cpp")
    (fun oc -> Buffer.output_buffer oc buf)
