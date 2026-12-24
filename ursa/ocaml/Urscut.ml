(* Ursa Major: where a cycle of a fast unit must end (HWFast.cut), whatever
   is left of its budget.  An oracle: any answer is correct (HWFastproof).

   -fhw-cut-loops: before the header of a loop.  HWFast goes on through
   merge points while the budget lasts, so the last cycle of an iteration
   would contain a part of the next one, and the code before the loop a part
   of the first: copies of the same logic, each with its own multiplexers,
   and an iteration that starts at another place than the loop does. *)

open Maps
open RTL

let loops = ref false   (* -fhw-cut-loops *)
let which = Option.value (Sys.getenv_opt "URSA_CUT") ~default:"all"

(* The targets of the back edges of a depth-first search, and, if one is a
   no-op, what follows it (no-ops cost nothing, HWFast asks elsewhere).  The
   entry has the highest number, or is close to it: search from there. *)
let headers (code: code) =
  let state = Hashtbl.create 997 and heads = Hashtbl.create 17 in
  let backs = Hashtbl.create 17 and drop = Hashtbl.create 17 in
  let succs n = match PTree.get n code with Some i -> successors_instr i | None -> [] in
  let rec go = function
    | [] -> ()
    | (n, []) :: l -> Hashtbl.replace state n `Done; go l
    | (n, s :: ss) :: l ->
        let l = (n, ss) :: l in
        match Hashtbl.find_opt state s with
        | Some `Active ->
            Hashtbl.replace heads s ();
            Hashtbl.replace backs s (n :: Option.value (Hashtbl.find_opt backs s) ~default:[]); go l
        | Some `Done -> go l
        | None -> Hashtbl.replace state s `Active; go ((s, succs s) :: l) in
  let nodes = PTree.fold (fun l n _ -> n :: l) code [] in
  List.iter (fun n ->
      if not (Hashtbl.mem state n) then begin
        Hashtbl.replace state n `Active; go [(n, succs n)]
      end)
    (List.sort (fun a b -> compare (Camlcoq.P.to_int b) (Camlcoq.P.to_int a)) nodes);
  (* natural loops: which headers lie in another one's body *)
  let preds = Hashtbl.create 997 in
  List.iter (fun n -> List.iter (fun s -> Hashtbl.add preds s n) (succs n)) nodes;
  let body h =
    let b = Hashtbl.create 97 in Hashtbl.replace b h ();
    let rec up = function
      | [] -> ()
      | n :: l when Hashtbl.mem b n -> up l
      | n :: l -> Hashtbl.replace b n (); up (List.rev_append (Hashtbl.find_all preds n) l) in
    up (Option.value (Hashtbl.find_opt backs h) ~default:[]); b in
  let hs = Hashtbl.fold (fun h () l -> h :: l) heads [] in
  let inner h = let b = body h in not (List.exists (fun g -> g <> h && Hashtbl.mem b g) hs) in
  if which <> "all" then List.iter (fun h -> if inner h <> (which = "inner") then Hashtbl.replace drop h ()) hs;
  Hashtbl.iter (fun h () -> Hashtbl.remove heads h) drop;
  let rec after n =
    match PTree.get n code with
    | Some (Inop s) when not (Hashtbl.mem heads s) -> Hashtbl.replace heads s (); after s
    | _ -> () in
  List.iter after (Hashtbl.fold (fun n () l -> n :: l) heads []);
  heads

let last = ref None

let cut (code: code) (n: node) : bool =
  !loops &&
  (let heads =
     match !last with
     | Some (c, h) when c == code -> h
     | _ -> let h = headers code in last := Some (code, h); h in
   Hashtbl.mem heads n)
