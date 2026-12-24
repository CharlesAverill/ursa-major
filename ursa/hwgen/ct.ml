(* Constant time: the certificate for UrsaCT.ct_check, and its verdict.

   The check is extracted from the proofs; the theorem about it is
   UrsaCTNet.ct_sound.  The certificate (which registers are public in
   which state) is computed here, and needs no trust: a wrong one is
   refused.  The messages for a rejection are a guess at its reason. *)

module K = Ursa_koika

exception Bad of string
let fail s = raise (Bad s)

type spec = {
  fn: string;
  public: string list;   (* the public parameters: names, or positions from 1 *)
  result: string list;   (* upcalls whose results are public *)
  release: string list;  (* upcalls whose operands are public, by declaration *)
  mem: (string * int * int) list;  (* what is loaded from parameter + i, for i in this range, is public, by declaration *)
  keep: bool;            (* a call may keep secrets on the CPU's stack *)
  calls: bool            (* a unit that can stop for the CPU is allowed *)
}

(* X, X+K or X+K..L, where X is a parameter, or &G for a global *)
let parse_mem s =
  let num x = match int_of_string_opt x with Some n when n >= 0 -> n | _ -> fail (Printf.sprintf "-constant-time: bad offset in mem=%s" s) in
  match String.index_opt s '+' with
  | None -> (s, 0, 0)
  | Some i ->
      let o = String.sub s (i + 1) (String.length s - i - 1) in
      (String.sub s 0 i,
       match Str.split_delim (Str.regexp_string "..") o with
       | [a] -> num a, num a
       | [a; b] -> num a, num b
       | _ -> fail (Printf.sprintf "-constant-time: bad offset in mem=%s" s))
      |> fun (x, (a, b)) -> (x, a, b)

(* FUNC[:public=x,y][:mem=x+k,...][:result=g,...][:release=g,...][:keep][:with-calls].
   An upcall is given by the function that is called, by its kind (load,
   call, builtin), or by its state. *)
let parse_spec s =
  match String.split_on_char ':' s with
  | fn :: opts when fn <> "" ->
      List.fold_left (fun sp o ->
          let items l = List.filter ((<>) "") (String.split_on_char ',' l) in
          match String.split_on_char '=' o with
          | ["public"; l] -> { sp with public = sp.public @ items l }
          | ["mem"; l] -> { sp with mem = sp.mem @ List.map parse_mem (items l) }
          | ["result"; l] -> { sp with result = sp.result @ items l }
          | ["release"; l] -> { sp with release = sp.release @ items l }
          | ["keep"] -> { sp with keep = true }
          | ["with-calls"] -> { sp with calls = true }
          | _ -> fail (Printf.sprintf "-constant-time: bad option %s" o))
        { fn; public = []; mem = []; result = []; release = []; keep = false; calls = false } opts
  | _ -> fail "-constant-time FUNC[:public=x,y,...][:mem=x+k,...][:result=g,...][:release=g,...][:keep][:with-calls]"

let rec zpos : K.positive -> Z.t = function
  | K.XH -> Z.one | K.XO p -> Z.shift_left (zpos p) 1 | K.XI p -> Z.succ (Z.shift_left (zpos p) 1)
let zz : K.z -> Z.t = function K.Z0 -> Z.zero | K.Zpos p -> zpos p | K.Zneg p -> Z.neg (zpos p)

let ptree regs = List.fold_left (fun t p -> K.PTree.set p () t) K.PTree.empty regs

(* ---------- loads of public data ----------

   The user declares that what the unit loads from a parameter plus a
   constant is public ([mem]).  The theorem speaks of requests in the design
   (UrsaCT.y_loads): these are found here, by following "parameter + constant"
   through the registers.  This is not proved; the theorem is about the
   requests that are listed. *)

type place = int * Z.t          (* parameter, offset *)

let nothing : place -> bool = fun _ -> false
let is_const w a said e = match K.aeval w a said e with K.AK (_, v) -> Some (zz v) | _ -> None

(* the place that an address is, if it is one *)
let rec place w a said (env: K.positive -> place option) (e: K.kexpr) : place option =
  let go = place w a said env in
  match e with
  | K.KEread (K.KRpseudo x) -> env x
  | K.KEunop ((K.KZExt 64 | K.KSExt 64 | K.KSlice (0, 64)), e1) -> go e1
  | K.KEbinop (K.KPlus, e1, e2) ->
      (match go e1, is_const w a said e2, go e2, is_const w a said e1 with
       | Some (x, o), Some k, _, _ | _, _, Some (x, o), Some k -> Some (x, Z.signed_extract (Z.add o k) 0 64)
       | _ -> None)
  | K.KEbinop (K.KMinus, e1, e2) ->
      (match go e1, is_const w a said e2 with Some (x, o), Some k -> Some (x, Z.signed_extract (Z.sub o k) 0 64) | _ -> None)
  | K.KEmux (c, e1, e2) ->
      (match is_const w a said c with
       | Some v -> go (if Z.equal v Z.zero then e2 else e1)
       | None -> (match go e1, go e2 with Some p, Some q when p = q -> Some p | _ -> None))
  | _ -> None

let outcomes (d: K.kdesign) said (p: K.point) =
  let a = K.at_point p in
  match K.aexec (K.kreg_width d) a said [] (K.cinit a) [] d.K.kd_rule with K.Stuck _ -> [] | K.Outs l -> l

(* The greatest certificate: start from the outcomes of START, and remove
   registers from a state's public ones until nothing changes.  With it, the
   requests that load declared data ([declared]: is this place?). *)
let certificate (d: K.kdesign) (y: K.policy) (pub: K.positive list) (params: K.positive list) (declared: place -> bool)
  : K.point list * (K.z * K.kexpr) list =
  let w = K.kreg_width d in
  let tbl : (K.z * K.z * K.z, K.point) Hashtbl.t = Hashtbl.create 97 in
  let places : (K.z, (K.positive * place) list) Hashtbl.t = Hashtbl.create 97 in   (* by pc *)
  let loads : (K.z, K.kexpr list) Hashtbl.t = Hashtbl.create 97 in
  let order = ref [] and todo = Queue.create () in
  let follow = declared != nothing in
  let reach key ret (is_pub: K.positive -> bool) (at: K.positive -> place option) =
    let (k, s, n) = key in
    if follow then begin
      let l = match Hashtbl.find_opt places n with
        | None -> List.filter_map (fun x -> Option.map (fun p -> (x, p)) (at x)) d.K.kd_regs
        | Some old -> List.filter (fun (x, p) -> at x = Some p) old in
      match Hashtbl.find_opt places n with
      | Some old when List.compare_lengths old l = 0 -> ()
      | _ ->
          Hashtbl.replace places n l;
          Hashtbl.iter (fun ((_, _, m) as key) _ -> if m = n then Queue.add key todo) tbl
    end;
    let put ret regs =
      Hashtbl.replace tbl key { K.p_cmd = k; p_status = s; p_pc = Some n; p_ret = ret; p_regs = ptree regs };
      Queue.add key todo in
    match Hashtbl.find_opt tbl key with
    | None -> order := key :: !order; put ret (List.filter is_pub d.K.kd_regs)
    | Some q ->
        let old = List.map fst (K.PTree.elements q.K.p_regs) in
        let regs = List.filter is_pub old in
        if List.length regs <> List.length old || (q.K.p_ret && not ret) then put (q.K.p_ret && ret) regs in
  let from (p: K.point) =
    let a = K.at_point p in
    let env = match p.K.p_pc with
      | None -> fun x -> List.find_map (fun (q, k) -> if q = x then Some (k, Z.zero) else None) (List.mapi (fun k q -> (q, k)) params)
      | Some n -> let l = Option.value ~default:[] (Hashtbl.find_opt places n) in fun x -> List.assoc_opt x l in
    let found = ref [] in
    let rec said e =
      match e, p.K.p_pc with
      | K.KEext (f, e1, _), Some _ when follow && Z.geq (zz f) (Z.of_int 256) ->
          (match place w a said env e1 with
           | Some q when declared q -> if not (List.mem e !found) then found := e :: !found; true
           | _ -> false)
      | _ -> false in
    List.iter (fun o ->
        let c = o.K.o_c in
        let pub r = c r <> K.CS in
        let at x = match c (K.KRpseudo x) with
          | K.CE e -> place w a said env e
          | K.CP when not (List.mem (K.KRpseudo x) o.K.o_w) -> env x
          | _ -> None in
        match c K.KRcmd, c K.KRstatus, c K.KRpc with
        | K.CK k, K.CK s, K.CK n -> reach (k, s, n) (pub K.KRret) (fun x -> pub (K.KRpseudo x)) at
        | _ -> ()) (outcomes d said p);
    match p.K.p_pc with
    | Some n ->
        Hashtbl.replace loads n (!found @ List.filter (fun e -> not (List.mem e !found)) (Option.value ~default:[] (Hashtbl.find_opt loads n)));
        (match K.posted d p.K.p_cmd p.K.p_status n with
         | Some (_, nx) ->
             reach (K.cmd_resume, K.st_idle, K.mask d.K.kd_pc_width (K.Zpos nx)) p.K.p_ret
               (fun x -> K.PTree.get x p.K.p_regs <> None) env
         | None -> ());
        (match K.called y p.K.p_cmd p.K.p_status n with
         | Some u ->
             List.iter (fun m -> List.iter (fun s ->
                 reach (K.cmd_resume, s, K.mask d.K.kd_pc_width (K.Zpos m)) false (fun x -> K.public_after p u (K.KRpseudo x))
                   (fun x -> if K.preserved u x then env x else None))
                 (K.statuses u)) u.K.u_succs
         | None -> ())
    | None -> () in
  List.iter from (K.start_points pub);
  while not (Queue.is_empty todo) do from (Hashtbl.find tbl (Queue.pop todo)) done;
  (* only the requests that are still at a declared place *)
  Hashtbl.reset loads;
  let c = List.rev_map (Hashtbl.find tbl) !order in
  if follow then List.iter from c;
  (c, Hashtbl.fold (fun n l acc -> List.map (fun e -> (n, e)) l @ acc) loads [])

(* ---------- messages ---------- *)

let state (p: K.point) =
  match p.K.p_pc with
  | None -> "at START"
  | Some n ->
      Printf.sprintf "state %s%s" (Z.to_string (zz n))
        (match Z.to_int (zz p.K.p_status) with 1 -> "" | 0 -> " (store)" | 2 -> " (stopped for the CPU)" | _ -> " (stopped)")

let describe params r =
  match r with
  | K.KRcmd -> "cmd" | K.KRstatus -> "status" | K.KRpc -> "pc" | K.KRret -> "ret"
  | K.KRext _ -> "the answer to a request"
  | K.KRpseudo x ->
      let n = Z.to_int (zpos x) in
      let rec pos k = function [] -> "" | q :: l -> if q = n then Printf.sprintf " (parameter %d's register)" k else pos (k + 1) l in
      Printf.sprintf "register x%d%s" n (pos 1 params)

(* A secret that makes the value of [e] secret. *)
let rec blame w a said (e: K.kexpr) : K.kreg option =
  let secret e = K.aeval w a said e = K.AS in
  let first l = List.find_map (fun e -> if secret e then blame w a said e else None) l in
  match e with
  | K.KEconst _ -> None
  | K.KEread r -> if a r = K.RS then Some r else None
  | K.KEunop (_, e1) -> blame w a said e1
  | K.KEbinop (_, e1, e2) -> first [e1; e2]
  | K.KEmux (c, e1, e2) -> if secret c then blame w a said c else first [e1; e2]
  | K.KEext (f, _, _) -> Some (K.KRext (f, K.Z0, K.Z0))

(* A secret condition that is evaluated at the point. *)
let rec secret_if w a said (act: K.kaction) : K.kreg option =
  match act with
  | K.KAskip -> None
  | K.KAwrite (K.KRpc, e) -> if List.exists (fun (_, x) -> x = K.AS) (K.alts w a said e) then blame w a said e else None
  | K.KAwrite _ -> None
  | K.KAseq (a1, a2) -> (match secret_if w a said a1 with None -> secret_if w a said a2 | r -> r)
  | K.KAif (c, a1, a2) ->
      (match K.aeval w a said c with
       | K.AK (_, v) -> secret_if w a said (if v = K.Z0 then a2 else a1)
       | K.AS -> blame w a said c
       | K.AP -> (match secret_if w a said a1 with None -> secret_if w a said a2 | r -> r))

let message params upcall_name (y: K.policy) (d: K.kdesign) (e: K.why) =
  let w = K.kreg_width d in
  let on p e = match blame w (K.at_point p) (K.said y p) e with Some r -> ": " ^ describe params r | None -> "" in
  match e with
  | K.Wsized -> "the design is not well-sized"
  | K.Wtwice (p, r) -> Printf.sprintf "%s: %s can be written twice in a cycle" (state p) (describe params r)
  | K.Wrequest (p, f, e) ->
      let f = Z.to_int (zz f) in
      if f >= 256 then Printf.sprintf "%s: the address of a load (%d bytes) depends on a secret%s" (state p) (f - 256) (on p e)
      else Printf.sprintf "%s: an operand of a floating-point operation depends on a secret%s" (state p) (on p e)
  | K.Wcontrol (p, r) ->
      Printf.sprintf "%s: the next %s depends on a secret%s" (state p)
        (match r with K.KRpc -> "state" | r -> describe params r)
        (match secret_if w (K.at_point p) (K.said y p) d.K.kd_rule with Some r -> ": " ^ describe params r | None -> "")
  | K.Wpoint (p, _, _, n) -> Printf.sprintf "%s: the next state, %s, is not in the certificate" (state p) (Z.to_string (zz n))
  | K.Wreg (p, n, r) -> Printf.sprintf "%s: %s is secret, but public in state %s" (state p) (describe params r) (Z.to_string (zz n))
  | K.Wservice p -> Printf.sprintf "%s: an upcall that the .kir does not describe" (state p)
  | K.Wgives (p, r) ->
      let (name, keeps) = upcall_name p r in
      if keeps then Printf.sprintf "%s: %s keeps a secret on the CPU's stack: %s (the option keep allows this)" (state p) name (describe params (K.KRpseudo r))
      else Printf.sprintf "%s: %s gets a secret: %s" (state p) name (describe params (K.KRpseudo r))
  | K.Wstore p -> Printf.sprintf "%s: the address of a store is secret" (state p)

(* The position of a parameter, from 0: given by its name, or from 1. *)
let position ~names ~arity fn x =
  let rec index k = function [] -> None | y :: l -> if x = y then Some k else index (k + 1) l in
  match index 0 names, int_of_string_opt x with
  | Some k, _ -> k
  | None, Some k when k >= 1 && k <= arity -> k - 1
  | _ -> fail (Printf.sprintf "%s: constant time: there is no parameter %s" fn x)

(* What the specification says, for the user to read: the parameters by
   position, with their declarations in C. *)
let describe_public ~names ~decls ~arity (sp: spec) =
  let pub = List.map (position ~names ~arity sp.fn) sp.public in
  let of_ b = match List.filter (fun k -> List.mem k pub = b) (List.init arity Fun.id) with
    | [] -> "none"
    | l -> String.concat ", " (List.map (fun k ->
        match List.nth_opt decls k with Some d -> Printf.sprintf "%d (%s)" (k + 1) d | None -> string_of_int (k + 1)) l) in
  [Printf.sprintf "%s: public parameters: %s; secret: %s" sp.fn (of_ true) (of_ false)]

(* [params], [names]: the registers and the names of the parameters;
   [bases]: the registers that the CPU sets to addresses of the stack frame
   and of globals before START; [globals]: of these, those of globals, with
   the name and the offset; [services]: the upcalls (PrintKIR.service). *)
let check (d: K.kdesign) ~(pos: int -> K.positive) ~params ~names ~bases ~globals ~services (sp: spec) =
  if not (K.no_fpu d) then fail (Printf.sprintf "%s: constant time: the unit has floating-point operations" sp.fn);
  if not (K.bus_ok d && K.reqs_ok d) then fail (Printf.sprintf "%s: constant time: the design cannot have a bus port" sp.fn);
  let rec index k x = function [] -> None | y :: l -> if x = y then Some k else index (k + 1) x l in
  let position = position ~names ~arity:(List.length params) sp.fn in
  let names_it x (n, kind, _, g) = x = g && g <> "" || x = kind || x = string_of_int n in
  List.iter (fun x -> if not (List.exists (names_it x) services) then
      fail (Printf.sprintf "%s: constant time: there is no upcall %s" sp.fn x)) (sp.result @ sp.release);
  let service ((n, kind, l, _) as s) =
    match List.map (List.map pos) l with
    | [ops; data; saves; defs; succs] ->
        (pos n, { K.u_kind = (match kind with
            | "op" -> K.Uop | "load" -> K.Uload | "store" -> K.Ustore | "cond" -> K.Ucond | "builtin" -> K.Ubuiltin | "call" -> K.Ucall
            | _ -> fail ("bad kind of upcall " ^ kind));
          u_ops = ops; u_data = data; u_saves = saves; u_defs = defs; u_succs = succs;
          u_result = List.exists (fun x -> names_it x s) sp.result; u_release = List.exists (fun x -> names_it x s) sp.release })
    | _ -> fail (Printf.sprintf "%s: constant time: bad service in the .kir" sp.fn) in
  let y0 = { K.y_svcs = List.map service services; y_keep = sp.keep; y_loads = [] } in
  (* UrsaPublic: the registers of these parameters (UrsaStubArgs.public_same) *)
  let pub = match K.public_regs (List.map pos params) (List.map position sp.public) (List.map pos bases) with
    | Some l -> l | None -> fail (Printf.sprintf "%s: constant time: bad parameter" sp.fn) in
  let places = params @ List.map (fun (_, r, _) -> r) globals in
  let mem = List.concat_map (fun (x, a, b) ->
      if x <> "" && x.[0] = '&' then
        match List.filter (fun (g, _, _) -> "&" ^ g = x) globals with
        | [] -> fail (Printf.sprintf "%s: constant time: the unit gets no address %s" sp.fn x)
        | l -> List.map (fun (_, r, o) -> (Option.get (index 0 r places), a - o, b - o)) l
      else [(position x, a, b)]) sp.mem in
  let declared = if mem = [] then nothing else
    fun (x, o) -> List.exists (fun (q, a, b) -> q = x && Z.leq (Z.of_int a) o && Z.leq o (Z.of_int b)) mem in
  let (c, loads) = certificate d y0 pub (List.map pos places) declared in
  let y = { y0 with K.y_loads = loads } in
  if mem <> [] && loads = [] then fail (Printf.sprintf "%s: constant time: no load is of the declared memory" sp.fn);
  let assuming = if loads = [] then "" else
    Printf.sprintf ", assuming that %d load%s public data (%s), in state%s %s" (List.length loads) (if List.length loads = 1 then " gets" else "s get")
      (String.concat ", " (List.map (fun (x, a, b) -> x ^ (if b > a then Printf.sprintf "+%d..%d" a b else if a > 0 then Printf.sprintf "+%d" a else "")) sp.mem))
      (if List.length loads = 1 then "" else "s")
      (String.concat ", " (List.map string_of_int (List.sort_uniq compare (List.map (fun (n, _) -> Z.to_int (zz n)) loads)))) in
  let service_at (p: K.point) = match p.K.p_pc with Some n -> K.called y p.K.p_cmd p.K.p_status n | None -> None in
  let upcall_name (p: K.point) =
    let n = match p.K.p_pc with Some n -> Z.to_int (zz n) | None -> 0 in
    match List.find_opt (fun (m, _, _, _) -> m = n) services with
    | Some (_, "call", _, g) when g <> "" -> "the call of " ^ g
    | Some (_, k, _, _) -> "the CPU's " ^ k
    | None -> "the CPU" in
  match K.ct_errors d y c pub with
  | e :: _ -> let name p r = (upcall_name p, match service_at p with Some u -> not (List.mem r u.K.u_ops) | None -> false) in
      Error (message params name y d e)
  | [] when not (K.ct_check d y c pub) -> Error "not accepted"
  (* UrsaCTStart: what earlier calls have left in status and pc has no effect *)
  | [] when not (K.start_ok d) -> Error "the first clock cycle after START depends on what was before"
  | [] ->
      let kept = List.filter_map (fun p ->
          match service_at p with
          | Some u ->
              (match List.filter (fun r -> not (K.public_stop p u r)) u.K.u_saves with
               | [] -> None
               | l -> Some (Printf.sprintf "%s keeps %s" (upcall_name p)
                              (String.concat ", " (List.map (fun r -> "x" ^ Z.to_string (zpos r)) (List.sort_uniq compare l)))))
          | None -> None) c in
      (* Only a unit that never stops for the CPU is constant time from START
         to DONE.  With stops, the theorem is about the unit's own cycles and
         what it hands over; the time that the software takes is not ours. *)
      if K.no_cpu c then
        (* UrsaBoardErase.nothing_left *)
        let left = if K.erase_ok d then "; it clears its registers at the end" else "; its registers keep what a call leaves in them" in
        Ok (if loads = [] then Printf.sprintf "constant time: accepted (%d states)%s" (List.length c) left
            (* UrsaCTPort.ct_wrapper, and not UrsaBoardCT.ursa_board_ct, whose [accepted] has no declared loads *)
            else Printf.sprintf "constant time: accepted under an assumption (%d states)%s%s" (List.length c) assuming left)
      else
        let ups = String.concat ", " (List.sort_uniq compare
          (List.filter_map (fun p -> if service_at p <> None then Some (upcall_name p) else None) c)) in
        if not sp.calls then
          Error (Printf.sprintf "the unit stops for the CPU (%s), whose time is not checked; with-calls checks the unit's side only" ups)
        else
          Ok (Printf.sprintf "no leak through the unit (%d states)%s, but constant time only if the software is, which is not checked: %s%s"
                (List.length c) assuming ups
                (if kept = [] then "" else "; secrets on the CPU's stack: " ^ String.concat "; " (List.sort_uniq compare kept)))
