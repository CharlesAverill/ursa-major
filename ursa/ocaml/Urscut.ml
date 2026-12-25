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

(* The targets of the back edges of a depth-first search, and, if one is a
   no-op, what follows it (no-ops cost nothing, HWFast asks elsewhere).  The
   entry has the highest number, or is close to it: search from there. *)
let headers (code: code) =
  let state = Hashtbl.create 997 and heads = Hashtbl.create 17 in
  let succs n = match PTree.get n code with Some i -> successors_instr i | None -> [] in
  let rec go = function
    | [] -> ()
    | (n, []) :: l -> Hashtbl.replace state n `Done; go l
    | (n, s :: ss) :: l ->
        let l = (n, ss) :: l in
        match Hashtbl.find_opt state s with
        | Some `Active -> Hashtbl.replace heads s (); go l
        | Some `Done -> go l
        | None -> Hashtbl.replace state s `Active; go ((s, succs s) :: l) in
  let nodes = PTree.fold (fun l n _ -> n :: l) code [] in
  List.iter (fun n ->
      if not (Hashtbl.mem state n) then begin
        Hashtbl.replace state n `Active; go [(n, succs n)]
      end)
    (List.sort (fun a b -> compare (Camlcoq.P.to_int b) (Camlcoq.P.to_int a)) nodes);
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
