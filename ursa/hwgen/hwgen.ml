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
(*  The KIR -> Koika step is a constructor-for-constructor mapping     *)
(*  onto Koika's untyped syntax; everything after it (type checking,   *)
(*  compilation to circuits) is Koika's own.                           *)
(*                                                                     *)
(* *********************************************************************)

open Common
module E = Cuttlebone.Extr
module P = E.PrimUntyped
module S = Sexplib0.Sexp

let fail fmt = Printf.ksprintf (fun s -> prerr_endline ("ursa-hwgen: " ^ s); exit 2) fmt

(* ---------- KIR designs as read from the .kir file ---------- *)

type design = {
  name: string;
  unit_id: int;
  pcw: int;
  entry: int;
  regs: int list;
  upcalls: int list;
  descs: (int * string) list;
  rule: S.t;
  params: int list;
  nodes: (int * int list * int list * int list) list;   (* node, uses, defs, succs *)
  mutable slot: (int, int) Hashtbl.t;   (* pseudo-register -> physical register *)
}

let atom = function S.Atom a -> a | s -> fail "expected atom, got %s" (S.to_string s)
let int_of s = int_of_string (atom s)

let parse_design (s: S.t) : design =
  match s with
  | S.List (S.Atom "design" :: fields) ->
      let d = ref { name = ""; unit_id = 0; pcw = 1; entry = 1; regs = []; upcalls = [];
                    descs = []; rule = S.List []; params = []; nodes = [];
                    slot = Hashtbl.create 1 } in
      List.iter (function
          | S.List [S.Atom "name"; n] -> d := { !d with name = atom n }
          | S.List [S.Atom "unit"; n] -> d := { !d with unit_id = int_of n }
          | S.List [S.Atom "pcwidth"; n] -> d := { !d with pcw = int_of n }
          | S.List [S.Atom "entry"; n] -> d := { !d with entry = int_of n }
          | S.List (S.Atom "regs" :: rs) -> d := { !d with regs = List.map int_of rs }
          | S.List (S.Atom "upcalls" :: rs) -> d := { !d with upcalls = List.map int_of rs }
          | S.List [S.Atom "upcall-desc"; n; txt] ->
              d := { !d with descs = (int_of n, atom txt) :: !d.descs }
          | S.List [S.Atom "rule"; r] -> d := { !d with rule = r }
          | S.List (S.Atom "params" :: rs) -> d := { !d with params = List.map int_of rs }
          | S.List [S.Atom "node"; n; S.List (S.Atom "uses" :: u); S.List (S.Atom "defs" :: df);
                    S.List (S.Atom "succs" :: sc)] ->
              d := { !d with nodes = (int_of n, List.map int_of u, List.map int_of df,
                                      List.map int_of sc) :: !d.nodes }
          | s -> fail "unexpected design field %s" (S.to_string s))
        fields;
      !d
  | s -> fail "expected (design ...), got %s" (S.to_string s)

(* ---------- Hardware register allocation ----------

   CompCert's RTL has one pseudo-register per temporary: an unrolled
   SHA-256 round function has >1000.  Pseudo-registers that are never
   live at the same time share a physical register (graph coloring on
   *strict* liveness: an instruction reads its arguments even when its
   result is dead, because the hardware executes it).  The MMIO register
   indices stay those of the pseudo-registers -- the bus maps them to
   physical registers -- so the stubs are unchanged.  Interference:
   - a definition interferes with every register live after it (also
     when the definition itself is dead: the hardware still writes it);
   - parameters (all written by the CPU before START) interfere with each
     other and with everything live at the entry.
   Unverified optimization (correctness.md section 6); disable with
   -no-regalloc. *)

module IS = Set.Make (Int)

let allocate d =
  let tbl = Hashtbl.create 97 in
  if d.nodes = [] then List.iter (fun r -> Hashtbl.replace tbl r r) d.regs
  else begin
    let info = Hashtbl.create 97 in
    List.iter (fun (n, u, df, sc) -> Hashtbl.replace info n (IS.of_list u, IS.of_list df, sc)) d.nodes;
    let live_in = Hashtbl.create 97 and live_out = Hashtbl.create 97 in
    let get h n = Option.value (Hashtbl.find_opt h n) ~default:IS.empty in
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter (fun (n, _, _, _) ->
          let (u, df, sc) = Hashtbl.find info n in
          let out = List.fold_left (fun acc s -> IS.union acc (get live_in s)) IS.empty sc in
          let inn = IS.union u (IS.diff out df) in
          if not (IS.equal inn (get live_in n)) || not (IS.equal out (get live_out n)) then begin
            Hashtbl.replace live_in n inn; Hashtbl.replace live_out n out; changed := true
          end) d.nodes
    done;
    let adj = Hashtbl.create 97 in
    let neighbours r = Option.value (Hashtbl.find_opt adj r) ~default:IS.empty in
    let edge a b = if a <> b then begin
        Hashtbl.replace adj a (IS.add b (neighbours a));
        Hashtbl.replace adj b (IS.add a (neighbours b)) end in
    List.iter (fun (n, _, _, _) ->
        let (_, df, _) = Hashtbl.find info n in
        IS.iter (fun x -> IS.iter (fun y -> edge x y) (get live_out n)) df) d.nodes;
    let ps = IS.union (IS.of_list d.params) (get live_in d.entry) in
    IS.iter (fun x -> IS.iter (fun y -> edge x y) ps) ps;
    (* greedy coloring, most constrained registers first *)
    let order = List.sort (fun a b -> compare (IS.cardinal (neighbours b)) (IS.cardinal (neighbours a)))
        (List.sort_uniq compare d.regs) in
    List.iter (fun r ->
        let used = IS.fold (fun x acc -> match Hashtbl.find_opt tbl x with
            | Some c -> IS.add c acc | None -> acc) (neighbours r) IS.empty in
        let rec pick c = if IS.mem c used then pick (c + 1) else c in
        Hashtbl.replace tbl r (pick 0)) order
  end;
  d.slot <- tbl

let slot d r = match Hashtbl.find_opt d.slot r with Some s -> s | None -> r
let slot_name d r = Printf.sprintf "x%d" (slot d r)

(* ---------- KIR -> Koika untyped syntax ---------- *)

let bits_of_z w (v: Z.t) = Array.init w (fun i -> Z.testbit v i)

let mkreg name w = { reg_name = name; reg_init = Bits (Array.make w false) }

type unit_regs = {
  r_cmd: reg_signature; r_status: reg_signature; r_pc: reg_signature;
  r_ret: reg_signature; r_pseudo: (int, reg_signature) Hashtbl.t;
}

let make_regs d =
  let tbl = Hashtbl.create 17 and phys = Hashtbl.create 17 in
  List.iter (fun r ->
      let n = slot_name d r in
      let sg = match Hashtbl.find_opt phys n with
        | Some sg -> sg | None -> let sg = mkreg n 64 in Hashtbl.replace phys n sg; sg in
      Hashtbl.replace tbl r sg) d.regs;
  (* reset values: IDLE, no command, pc = 1 (the value-level units of the
     proof start there, UrsaCircuit.kinit) *)
  { r_cmd = mkreg "cmd" 2; r_status = mkreg "status" 2;
    r_pc = { reg_name = "pc"; reg_init = Bits (bits_of_z d.pcw Z.one) };
    r_ret = mkreg "ret" 64; r_pseudo = tbl }

let all_regs ur =
  [ur.r_cmd; ur.r_status; ur.r_pc; ur.r_ret]
  @ (Hashtbl.fold (fun _ v acc -> v :: acc) ur.r_pseudo []
     |> List.sort_uniq (fun a b -> compare a.reg_name b.reg_name))

let reg ur = function
  | S.Atom "cmd" -> ur.r_cmd
  | S.Atom "status" -> ur.r_status
  | S.Atom "pc" -> ur.r_pc
  | S.Atom "ret" -> ur.r_ret
  | S.List [S.Atom "r"; n] ->
      (match Hashtbl.find_opt ur.r_pseudo (int_of n) with
       | Some r -> r
       | None -> fail "unknown pseudo-register %s" (atom n))
  | s -> fail "bad register %s" (S.to_string s)

let const w v =
  let tau, x = Cuttlebone.Util.extr_value_of_value (Bits (bits_of_z w v)) in
  E.UConst (tau, x)

let binop = function
  | "and" -> P.UBits2 P.UAnd | "or" -> P.UBits2 P.UOr | "xor" -> P.UBits2 P.UXor
  | "lsl" -> P.UBits2 P.ULsl | "lsr" -> P.UBits2 P.ULsr | "asr" -> P.UBits2 P.UAsr
  | "plus" -> P.UBits2 P.UPlus | "minus" -> P.UBits2 P.UMinus | "mulfull" -> P.UBits2 P.UMul
  | "concat" -> P.UBits2 P.UConcat
  | "eq" -> P.UEq false | "ne" -> P.UEq true
  | "lts" -> P.UBits2 (P.UCompare (true, E.CLt)) | "ltu" -> P.UBits2 (P.UCompare (false, E.CLt))
  | "les" -> P.UBits2 (P.UCompare (true, E.CLe)) | "leu" -> P.UBits2 (P.UCompare (false, E.CLe))
  | "gts" -> P.UBits2 (P.UCompare (true, E.CGt)) | "gtu" -> P.UBits2 (P.UCompare (false, E.CGt))
  | "ges" -> P.UBits2 (P.UCompare (true, E.CGe)) | "geu" -> P.UBits2 (P.UCompare (false, E.CGe))
  | op -> fail "unknown binop %s" op

(* Width of a KIR expression (KIR is explicitly sized). *)
let rec width ur (s: S.t) : int =
  match s with
  | S.List [S.Atom "const"; w; _] -> int_of w
  | S.List [S.Atom "read"; r] ->
      (match typ_of_value (reg ur r).reg_init with Bits_t n -> n | _ -> fail "non-bits register")
  | S.List [S.Atom "not"; e] -> width ur e
  | S.List [S.Atom ("sext" | "zext"); w; e] -> max (int_of w) (width ur e)
  | S.List [S.Atom "slice"; _; w; _] -> int_of w
  | S.List [S.Atom "mux"; _; a; _] -> width ur a
  | S.List [S.Atom ("eq" | "ne" | "lts" | "ltu" | "les" | "leu" | "gts" | "gtu" | "ges" | "geu"); _; _] -> 1
  | S.List [S.Atom "concat"; a; b] -> width ur a + width ur b
  | S.List [S.Atom "mulfull"; a; b] -> width ur a + width ur b
  | S.List [S.Atom _; a; _] -> width ur a
  | s -> fail "bad expression %s" (S.to_string s)

let rec expr ur (s: S.t) = E.UAPos (Pos.StrPos (S.to_string s), expr' ur s)
and expr' ur (s: S.t) =
  match s with
  | S.List [S.Atom "const"; w; v] -> const (int_of w) (Z.of_string (atom v))
  | S.List [S.Atom "read"; r] -> E.URead (E.P0, reg ur r)
  | S.List [S.Atom "not"; e] -> E.UUnop (P.UBits1 P.UNot, expr ur e)
  | S.List [S.Atom "sext"; w; e] -> E.UUnop (P.UBits1 (P.USExt (int_of w)), expr ur e)
  | S.List [S.Atom "zext"; w; e] -> E.UUnop (P.UBits1 (P.UZExtL (int_of w)), expr ur e)
  | S.List [S.Atom "slice"; o; w; e] ->
      E.UUnop (P.UBits1 (P.USlice (int_of o, int_of w)), expr ur e)
  | S.List [S.Atom "mux"; c; a; b] -> E.UIf (expr ur c, expr ur a, expr ur b)
  | S.List [S.Atom "mul"; a; b] when width ur a = 64 ->
      (* 64-bit modular product from three 32x32->64 multipliers:
         a*b mod 2^64 = lo(a)lo(b) + ((lo(a)hi(b) + hi(a)lo(b)) mod 2^32) << 32 *)
      let sl o w e = E.UUnop (P.UBits1 (P.USlice (o, w)), e) in
      let mul x y = E.UBinop (P.UBits2 P.UMul, x, y) in
      let add x y = E.UBinop (P.UBits2 P.UPlus, x, y) in
      let ea = expr ur a and eb = expr ur b in
      let la = sl 0 32 ea and ha = sl 32 32 ea and lb = sl 0 32 eb and hb = sl 32 32 eb in
      let cross = add (sl 0 32 (mul la hb)) (sl 0 32 (mul ha lb)) in
      add (mul la lb) (E.UBinop (P.UBits2 P.UConcat, cross, const 32 Z.zero))
  | S.List [S.Atom "mul"; a; b] ->
      (* KIR's modular product = low half of Koika's full product *)
      E.UUnop (P.UBits1 (P.USlice (0, width ur a)),
               E.UBinop (P.UBits2 P.UMul, expr ur a, expr ur b))
  | S.List [S.Atom op; a; b] -> E.UBinop (binop op, expr ur a, expr ur b)
  | s -> fail "bad expression %s" (S.to_string s)

let rec action ur (s: S.t) =
  let short = let t = S.to_string s in if String.length t > 300 then String.sub t 0 300 ^ "..." else t in
  E.UAPos (Pos.StrPos short, action' ur s)
and action' ur (s: S.t) =
  match s with
  | S.List [S.Atom "skip"] -> E.USugar E.USkip
  | S.List [S.Atom "write"; r; e] -> E.UWrite (E.P0, reg ur r, expr ur e)
  | S.List [S.Atom "seq"; a; b] -> E.USeq (action ur a, action ur b)
  | S.List [S.Atom "if"; c; a; b] -> E.UIf (expr ur c, action ur a, action ur b)
  | s -> fail "bad action %s" (S.to_string s)

(* Unique per unit, so that the C++ models of same-named (static)
   functions of different files do not clash at link time. *)
(* C++ reserves identifiers containing "__" and Koika renames them, so
   runs of underscores are collapsed (the unit id keeps names unique). *)
let modname d =
  let parts = List.filter (( <> ) "") (String.split_on_char '_' d.name) in
  Printf.sprintf "ursa_%s_%x" (String.concat "_" parts) d.unit_id

let compile_unit d : Pos.t Cuttlebone.Compilation.compile_unit =
  let ur = make_regs d in
  let ast = action ur d.rule in
  let typed =
    match Cuttlebone.Compilation.typecheck_rule Pos.Unknown ast with
    | Ok a -> a
    | Error (pos, err) ->
        let what = match err with
          | Cuttlebone.Util.UnboundVariable _ -> "unbound variable"
          | Cuttlebone.Util.TypeMismatch { expected; actual } ->
              Printf.sprintf "type mismatch: expected %s, got %s"
                (typ_to_string expected) (typ_to_string actual)
          | _ -> "ill-typed rule" in
        let where = match pos with Pos.StrPos s -> s | _ -> "?" in
        fail "Koika rejected the rule of %s: %s\n  in: %s" d.name what where in
  { c_modname = modname d;
    c_registers = all_regs ur;
    c_rules = [("step", (`InternalRule, typed))];
    c_scheduler = E.Cons ("step", E.Done);
    c_cpp_preamble = None;
    c_pos_of_pos = (fun p -> p) }

(* ---------- MMIO bus (simulation) ---------- *)

(* Register indices, as in KIR.kreg_index *)
let idx_cmd = 0 and idx_status = 1 and idx_pc = 2 and idx_ret = 3
let idx_pseudo r = 16 + r

(* The bus.  Every C file with hardware functions gets its own
   ursa_sim.cpp; the units of all of them register, at start-up, in one
   registry (an [inline] function: a single instance in the program), and
   the __ursa_mmio_* entry points are weak, identical definitions. *)

let bus_unit buf d =
  let p fmt = Printf.bprintf buf fmt in
  let m = modname d in
  p "\n// ---------------- unit %d: %s (Koika module %s) ----------------\n" d.unit_id d.name m;
  p "namespace %s_ns {\nstruct extfuns {};\n" m;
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
  p "  void step() { this->cycle(); cycles++; }\n";
  p "};\n}\n";
  p "static const char* %s_desc(std::uint64_t pc) {\n  switch (pc) {\n" m;
  List.iter (fun (n, txt) -> p "  case %d: return %S;\n" n txt) d.descs;
  p "  default: return \"?\";\n  }\n}\n";
  p "static %s_ns::unit_t* %s_inst = nullptr;\n" m m;
  p "static unsigned %s_base = 0;  // MMIO window on a real SoC (informative)\n" m;
  p "static %s_ns::unit_t& %s_get() { if (!%s_inst) %s_inst = new %s_ns::unit_t(); return *%s_inst; }\n" m m m m m m;
  (* read *)
  p "static std::uint64_t %s_read(int idx) {\n  char nb[16];\n  auto& u = %s_get();\n" m m;
  p "  if (idx == %d) {\n" idx_status;
  p "    std::uint64_t c0 = u.cycles;\n";
  p "    // The CPU would spin here; the simulator just advances the clock.\n";
  p "    while ((u.get(%d) == 1 || u.get(%d) != 0) && u.cycles - c0 < URSA_MAX_CYCLES) u.step();\n" idx_status idx_cmd;
  p "    std::uint64_t st = u.get(%d);\n" idx_status;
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
  p "  if (ursa_trace()) {\n";
  p "    if (idx == %d) std::fprintf(stderr, \"[ursa] cpu -> MMIO[0x%%08x] %s.cmd = %%s\\n\", %s_base, v == 1 ? \"START\" : v == 2 ? \"RESUME\" : \"NONE\");\n" idx_cmd d.name m;
  p "    else std::fprintf(stderr, \"[ursa]   cpu -> MMIO[0x%%08x] %s.%%s = 0x%%llx\\n\", %s_base + idx * 8, ursa_reg_name(idx, nb), (unsigned long long)v);\n" d.name m;
  p "  }\n  %s_get().set(idx, v);\n}\n" m;
  p "static const int %s_registered = (%s_base = ursa_register(%d, \"%s\", %s_read, %s_write), 1);\n"
    m m d.unit_id d.name m m

let bus buf (ds: design list) =
  let p fmt = Printf.bprintf buf fmt in
  p "// Generated by ursa-hwgen. Do not edit.\n";
  p "// MMIO bus connecting CompCert-compiled software to Cuttlesim models\n";
  p "// of the hardware units. Set URSA_TRACE=1 to see the protocol.\n";
  p "#include <cstdint>\n#include <cstdio>\n#include <cstdlib>\n#include <cstring>\n#include <map>\n";
  List.iter (fun d -> p "#include \"%s.hpp\"\n" (modname d)) ds;
  Buffer.add_string buf {|
// ---- shared by all the hardware units of the program ----
struct ursa_unit_entry {
  const char* name;
  std::uint64_t (*read)(int);
  void (*write)(int, std::uint64_t);
};
inline std::map<int, ursa_unit_entry>& ursa_units() {
  static std::map<int, ursa_unit_entry> m;
  return m;
}
inline unsigned ursa_register(int id, const char* name,
                              std::uint64_t (*rd)(int), void (*wr)(int, std::uint64_t)) {
  auto& m = ursa_units();
  auto it = m.find(id);
  if (it != m.end()) {
    std::fprintf(stderr, "[ursa] hardware unit number %d is used by both %s and %s\n", id, it->second.name, name);
    std::abort();
  }
  unsigned slot = (unsigned) m.size();
  m[id] = ursa_unit_entry{name, rd, wr};
  return 0x40000000u + slot * 0x10000u;
}
inline ursa_unit_entry& ursa_lookup(int id) {
  auto& m = ursa_units();
  auto it = m.find(id);
  if (it == m.end()) { std::fprintf(stderr, "[ursa] unknown hardware unit %d\n", id); std::abort(); }
  return it->second;
}
extern "C" {
__attribute__((weak)) int __ursa_mmio_read_i32(int unit, int idx) { return (int)(std::uint32_t) ursa_lookup(unit).read(idx); }
__attribute__((weak)) long long __ursa_mmio_read_i64(int unit, int idx) { return (long long) ursa_lookup(unit).read(idx); }
__attribute__((weak)) float __ursa_mmio_read_f32(int unit, int idx) { std::uint32_t b = (std::uint32_t) ursa_lookup(unit).read(idx); float f; std::memcpy(&f, &b, 4); return f; }
__attribute__((weak)) double __ursa_mmio_read_f64(int unit, int idx) { std::uint64_t b = ursa_lookup(unit).read(idx); double f; std::memcpy(&f, &b, 8); return f; }
__attribute__((weak)) void __ursa_mmio_write_i32(int unit, int idx, int v) { ursa_lookup(unit).write(idx, (std::uint64_t)(std::uint32_t) v); }
__attribute__((weak)) void __ursa_mmio_write_i64(int unit, int idx, long long v) { ursa_lookup(unit).write(idx, (std::uint64_t) v); }
__attribute__((weak)) void __ursa_mmio_write_f32(int unit, int idx, float v) { std::uint32_t b; std::memcpy(&b, &v, 4); ursa_lookup(unit).write(idx, b); }
__attribute__((weak)) void __ursa_mmio_write_f64(int unit, int idx, double v) { std::uint64_t b; std::memcpy(&b, &v, 8); ursa_lookup(unit).write(idx, b); }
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
static const char* ursa_reg_name(int idx, char* buf) {
  switch (idx) { case 0: return "cmd"; case 1: return "status"; case 2: return "pc"; case 3: return "ret"; }
  std::snprintf(buf, 16, "x%d", idx - 16); return buf;
}
static const char* ursa_status_name(std::uint64_t s) {
  switch (s) { case 0: return "IDLE"; case 1: return "BUSY"; case 2: return "UPCALL"; default: return "DONE"; }
}
|};
  List.iter (fun d -> bus_unit buf d) ds

(* ---------- main ---------- *)

let () =
  let input = ref "" and outdir = ref "" and verilog = ref true and regalloc = ref false in
  Arg.parse
    [ "-o", Arg.Set_string outdir, "DIR output directory";
      "-no-verilog", Arg.Clear verilog, " do not generate Verilog";
      "-regalloc", Arg.Set regalloc, " unverified: share physical registers again (ccomp already coalesces, Rename.v)" ]
    (fun s -> input := s) "ursa-hwgen prog.kir -o DIR";
  if !input = "" || !outdir = "" then fail "usage: ursa-hwgen prog.kir -o DIR";
  let text = In_channel.with_open_text !input In_channel.input_all in
  let sexps = match Parsexp.Many.parse_string text with
    | Ok l -> l | Error e -> fail "parse error: %s" (Parsexp.Parse_error.message e) in
  let designs = List.map parse_design sexps in
  List.iter (fun d -> if !regalloc then allocate d
              else List.iter (fun r -> Hashtbl.replace d.slot r r) d.regs) designs;
  if Sys.getenv_opt "URSA_HWGEN_STATS" <> None then
    List.iter (fun d ->
        let phys = List.sort_uniq compare (List.map (slot d) d.regs) in
        Printf.eprintf "ursa-hwgen: %s: %d pseudo-registers -> %d physical, %d nodes\n"
          d.name (List.length d.regs) (List.length phys) (List.length d.nodes)) designs;
  (try Sys.mkdir !outdir 0o755 with Sys_error _ -> ());
  List.iter (fun d ->
      let cu = compile_unit d in
      Backends.Cpp.main !outdir `Hpp (Backends.Cpp.input_of_compile_unit cu);
      if !verilog then
        Backends.Rtl.main !outdir cu.c_modname (Cuttlebone.Graphs.graph_of_compile_unit cu))
    designs;
  let buf = Buffer.create 4096 in
  bus buf designs;
  Out_channel.with_open_text (Filename.concat !outdir "ursa_sim.cpp")
    (fun oc -> Buffer.output_buffer oc buf)
