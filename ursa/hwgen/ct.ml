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
  public: int list;      (* positions of the public parameters, from 1 *)
  upto_cpu: bool         (* the unit may stop for the CPU: accepted up to the first stop *)
}

(* FUNC[:public=1,3][:upto-cpu] *)
let parse_spec s =
  match String.split_on_char ':' s with
  | fn :: opts when fn <> "" ->
      List.fold_left (fun sp o ->
          match String.split_on_char '=' o with
          | ["public"; l] ->
              let pos x = match int_of_string_opt x with
                | Some n when n > 0 -> n
                | _ -> fail (Printf.sprintf "-constant-time %s: a parameter is given by its position, from 1" s) in
              { sp with public = sp.public @ List.map pos (List.filter ((<>) "") (String.split_on_char ',' l)) }
          | ["upto-cpu"] -> { sp with upto_cpu = true }
          | _ -> fail (Printf.sprintf "-constant-time: bad option %s" o))
        { fn; public = []; upto_cpu = false } opts
  | _ -> fail "-constant-time FUNC[:public=1,2,...][:upto-cpu]"

let rec zpos : K.positive -> Z.t = function
  | K.XH -> Z.one | K.XO p -> Z.shift_left (zpos p) 1 | K.XI p -> Z.succ (Z.shift_left (zpos p) 1)
let zz : K.z -> Z.t = function K.Z0 -> Z.zero | K.Zpos p -> zpos p | K.Zneg p -> Z.neg (zpos p)

let ptree regs = List.fold_left (fun t p -> K.PTree.set p () t) K.PTree.empty regs

let states_of (d: K.kdesign) (p: K.point) =
  let a = K.at_point p in
  match K.aexec (K.kreg_width d) a [] (K.cinit a) [] d.K.kd_rule with K.Stuck _ -> [] | K.Outs l -> List.map (fun o -> o.K.o_c) l

(* The greatest certificate: start from the outcomes of START, and remove
   registers from a state's public ones until nothing changes. *)
let certificate (d: K.kdesign) (pub: K.positive list) : K.point list =
  let tbl : (K.z * K.z * K.z, K.point) Hashtbl.t = Hashtbl.create 97 in
  let order = ref [] and todo = Queue.create () in
  let reach key ret (is_pub: K.positive -> bool) =
    let (k, s, n) = key in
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
    List.iter (fun c ->
        let pub r = c r <> K.CS in
        match c K.KRcmd, c K.KRstatus, c K.KRpc with
        | K.CK k, K.CK s, K.CK n -> reach (k, s, n) (pub K.KRret) (fun x -> pub (K.KRpseudo x))
        | _ -> ()) (states_of d p);
    match p.K.p_pc with
    | Some n ->
        (match K.posted d p.K.p_cmd p.K.p_status n with
         | Some (_, nx) ->
             reach (K.cmd_resume, K.st_idle, K.mask d.K.kd_pc_width (K.Zpos nx)) p.K.p_ret
               (fun x -> K.PTree.get x p.K.p_regs <> None)
         | None -> ())
    | None -> () in
  List.iter from (K.start_points pub);
  while not (Queue.is_empty todo) do from (Hashtbl.find tbl (Queue.pop todo)) done;
  List.rev_map (Hashtbl.find tbl) !order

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
let rec blame w a (e: K.kexpr) : K.kreg option =
  let secret e = K.aeval w a e = K.AS in
  let first l = List.find_map (fun e -> if secret e then blame w a e else None) l in
  match e with
  | K.KEconst _ -> None
  | K.KEread r -> if a r = K.RS then Some r else None
  | K.KEunop (_, e1) -> blame w a e1
  | K.KEbinop (_, e1, e2) -> first [e1; e2]
  | K.KEmux (c, e1, e2) -> if secret c then blame w a c else first [e1; e2]
  | K.KEext (f, _, _) -> Some (K.KRext (f, K.Z0, K.Z0))

(* A secret condition that is evaluated at the point. *)
let rec secret_if w a (act: K.kaction) : K.kreg option =
  match act with
  | K.KAskip -> None
  | K.KAwrite (K.KRpc, e) -> if List.exists (fun (_, x) -> x = K.AS) (K.alts w a e) then blame w a e else None
  | K.KAwrite _ -> None
  | K.KAseq (a1, a2) -> (match secret_if w a a1 with None -> secret_if w a a2 | r -> r)
  | K.KAif (c, a1, a2) ->
      (match K.aeval w a c with
       | K.AK (_, v) -> secret_if w a (if v = K.Z0 then a2 else a1)
       | K.AS -> blame w a c
       | K.AP -> (match secret_if w a a1 with None -> secret_if w a a2 | r -> r))

let message params (d: K.kdesign) (e: K.why) =
  let w = K.kreg_width d in
  let on p e = match blame w (K.at_point p) e with Some r -> ": " ^ describe params r | None -> "" in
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
        (match secret_if w (K.at_point p) d.K.kd_rule with Some r -> ": " ^ describe params r | None -> "")
  | K.Wpoint (p, _, _, n) -> Printf.sprintf "%s: the next state, %s, is not in the certificate" (state p) (Z.to_string (zz n))
  | K.Wreg (p, n, r) -> Printf.sprintf "%s: %s is secret, but public in state %s" (state p) (describe params r) (Z.to_string (zz n))
  | K.Wstore p -> Printf.sprintf "%s: the address of a store is secret" (state p)

(* [params]: the registers of the parameters; [bases]: those that the CPU
   sets to addresses of the stack frame and of globals before START. *)
let check (d: K.kdesign) ~(pos: int -> K.positive) ~params ~bases (sp: spec) =
  let reg k = match List.nth_opt params (k - 1) with
    | Some r -> r | None -> fail (Printf.sprintf "%s: constant time: there is no parameter %d" sp.fn k) in
  let pub = List.map pos (List.map reg sp.public @ bases) in
  let c = certificate d pub in
  let stops = List.filter (fun p -> p.K.p_status = K.st_upcall) c in
  match K.ct_errors d c pub with
  | e :: _ -> Error (message params d e)
  | [] when not (K.ct_check d c pub) -> Error "not accepted"
  | [] ->
      if K.no_cpu c then Ok (Printf.sprintf "accepted (%d states)" (List.length c))
      else if sp.upto_cpu then Ok (Printf.sprintf "accepted up to the first stop for the CPU, in %s"
                                     (String.concat ", " (List.map state stops)))
      else Error (Printf.sprintf "%s: nothing is known of what follows (upto-cpu accepts this)" (state (List.hd stops)))
