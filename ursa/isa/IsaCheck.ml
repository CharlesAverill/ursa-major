(* CompCert's assembly semantics next to a RISC-V instruction-set simulator.

   compile:  ISA_LABELS=1 ISA_SAVE=prog.bin ccomp -S prog.c     a label before each Asm instruction (Asmexpand.ml), and the program
   check:    ISA_RUN=prog.bin ISA_SYMS=nm.txt ISA_IMAGE=image.bin ccomp < trace

   After each step of Asm.exec_instr: the pc, each register that has a value, and each word of memory that was written are, in
   the machine, the words that stand for the values (points 1 and 2 of [implements], ursa/theories-oc/UrsaProcessor.v); at the end, all of memory. *)
open Camlcoq
open Values
open Asm

let label_base = 100_000_000
let save (p: Asm.program) file =
  let oc = open_out_bin file in
  let names = List.map (fun (id, _) -> (id, extern_atom id)) p.AST.prog_defs in
  Marshal.to_channel oc (p, names) [Marshal.Closures]; close_out oc

let erase (p: Asm.program) = { AST.prog_public = p.AST.prog_public; prog_main = p.AST.prog_main;
  prog_defs = List.map (fun (i, d) -> (i, match d with AST.Gfun _ -> AST.Gfun () | AST.Gvar v -> AST.Gvar v)) p.AST.prog_defs }

exception Bad of string
let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

(* ---- the machine: the simulator's log ---- *)
let regs = Array.make 32 0L and pc = ref 0L
let base = 0x80000000L
let mem = Bytes.make 0x200000 '\000'
let writes : (int64 * int * int64) list ref = ref []       (* address, bytes, word *)
let pending : string option ref = ref None and instrs = ref 0 and over = ref false
let next_line () = match !pending with Some l -> pending := None; l | None -> input_line stdin
let hex s = Int64.of_string s
let apply l =
  if String.length l > 1 && l.[0] = 'x' then
    Scanf.sscanf l "x%d <- %s" (fun r v -> if r > 0 then regs.(r) <- hex v)
  else if String.length l > 5 && String.sub l 0 5 = "mem[W" then
    Scanf.sscanf l "mem[W,%[^]]] <- %s" (fun a v ->
      let n = (String.length v - 2) / 2 and a = hex a and w = hex v in
      writes := (a, n, w) :: !writes;
      let o = Int64.to_int (Int64.sub a base) in
      if o >= 0 && o + n <= Bytes.length mem then
        for k = 0 to n - 1 do Bytes.set mem (o + k) (Char.chr (Int64.to_int (Int64.logand (Int64.shift_right_logical w (8 * k)) 255L))) done)
(* to the next instruction; its address is then [pc] *)
let advance () =
  let rec go () =
    match next_line () with
    | exception End_of_file -> over := true
    | l when l <> "" && l.[0] = '[' ->
        incr instrs; (match String.index_opt l 'x' with Some i -> pc := hex (String.sub l (i - 1) 18) | None -> ())
    | l -> apply l; go () in
  go ()

(* ---- values and words ---- *)
let beta : (Block.block, int64) Hashtbl.t = Hashtbl.create 97
let live : (Block.block * int64 * int64) list ref = ref []     (* block, address, size *)
let skipped = ref 0 and compared = ref 0 and words = ref 0
let l64 z = Z.to_int64 z
(* the functions: their code, and the address of each instruction.  CompCert's offsets into code count instructions *)
let code : (Block.block, Asm.coq_function * Asm.instruction array * int64 array) Hashtbl.t = Hashtbl.create 97
let codeptrs = ref 0 and in_memory = ref false and codeptrs_mem = ref 0
let stands v w =
  match v with
  | Vundef -> true
  | Vint n -> incr compared; w = l64 (Integers.Int.signed n)      (* with its sign, in all 64 bits *)
  | Vlong n -> incr compared; w = l64 (Integers.Int64.signed n)
  | Vptr (b, o) when Hashtbl.mem code b && l64 (Integers.Ptrofs.unsigned o) <> 0L ->
      incr compared; incr (if !in_memory then codeptrs_mem else codeptrs);
      let (_, _, a) = Hashtbl.find code b in w = a.(Z.to_int (Integers.Ptrofs.unsigned o))
  | Vptr (b, o) -> incr compared;
      (match Hashtbl.find_opt beta b with Some a -> w = Int64.add a (l64 (Integers.Ptrofs.signed o)) | None -> false)
  | Vfloat _ | Vsingle _ -> incr skipped; true
(* a byte in memory, by the definition of [image] (UrsaFlat.v): a fragment of a value is a byte of its bits, and a number of 32 bits has 32 zeros above.
   On the machine a register that is saved as a whole has the sign there: counted *)
let signs = ref 0 and noval = ref 0 and frags = ref 0
let nat n = let rec go k = function Datatypes.O -> k | Datatypes.S n -> go (k + 1) n in go 0 n
let byte_ok mv c =
  match mv with
  | Memdata.Undef -> incr noval; true
  | Memdata.Byte b -> c = Z.to_int (Integers.Byte.unsigned b)
  | Memdata.Fragment (v, q, n) ->
      let k = 8 * ((match q with Memdata.Q32 -> 4 | Memdata.Q64 -> 8) - 1 - nat n) in      (* the first fragment is the lowest byte's: n counts down *)
      let at w = Int64.to_int (Int64.logand (Int64.shift_right_logical w k) 0xFFL) in incr frags;
      (match v with
       | Vundef -> incr noval; true
       | Vint n when k >= 32 -> if c = 0 then true else (incr signs; c = at (l64 (Integers.Int.signed n)))
       | Vint n -> c = at (l64 (Integers.Int.signed n))
       | Vlong n -> c = at (l64 (Integers.Int64.signed n))
       | Vptr (b, o) when Hashtbl.mem code b && l64 (Integers.Ptrofs.unsigned o) <> 0L ->
           if k = 0 then incr codeptrs_mem; let (_, _, a) = Hashtbl.find code b in c = at a.(Z.to_int (Integers.Ptrofs.unsigned o))
       | Vptr (b, o) -> (match Hashtbl.find_opt beta b with Some a -> c = at (Int64.add a (l64 (Integers.Ptrofs.signed o))) | None -> false)
       | Vfloat _ | Vsingle _ -> incr skipped; true)

let show v = match v with
  | Vundef -> "undef" | Vint n -> Printf.sprintf "Vint %Ld" (l64 (Integers.Int.signed n)) | Vlong n -> Printf.sprintf "Vlong 0x%Lx" (l64 (Integers.Int64.signed n))
  | Vptr (b, o) -> Printf.sprintf "Vptr (0x%Lx) %Ld" (Option.value (Hashtbl.find_opt beta b) ~default:(-1L)) (l64 (Integers.Ptrofs.signed o)) | _ -> "float"

let ir = [| X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15; X16; X17; X18; X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30; X31 |]
(* the registers as a table, so that they do not grow with each step *)
let index = let h = Hashtbl.create 64 in Array.iteri (fun i r -> Hashtbl.replace h r i) ir; fun r -> Hashtbl.find h r
let fr = [| F0; F1; F2; F3; F4; F5; F6; F7; F8; F9; F10; F11; F12; F13; F14; F15; F16; F17; F18; F19; F20; F21; F22; F23; F24; F25; F26; F27; F28; F29; F30; F31 |]
let findex = let h = Hashtbl.create 64 in Array.iteri (fun i r -> Hashtbl.replace h r i) fr; fun r -> Hashtbl.find h r
let table (rs: regset) : regset =
  let a = Array.map (fun r -> rs (IR r)) ir and b = Array.map (fun r -> rs (FR r)) fr and p = rs PC in
  fun r -> match r with PC -> p | IR r -> a.(index r) | FR r -> b.(findex r)

(* built-in functions that the check knows: volatile accesses, copies, annotations.  The result of a volatile load is the machine's *)
let mreg_x = [ (Machregs.R5, X5); (Machregs.R6, X6); (Machregs.R7, X7); (Machregs.R8, X8); (Machregs.R9, X9); (Machregs.R10, X10); (Machregs.R11, X11); (Machregs.R12, X12); (Machregs.R13, X13); (Machregs.R14, X14);
  (Machregs.R15, X15); (Machregs.R16, X16); (Machregs.R17, X17); (Machregs.R18, X18); (Machregs.R19, X19); (Machregs.R20, X20); (Machregs.R21, X21); (Machregs.R22, X22); (Machregs.R23, X23); (Machregs.R24, X24);
  (Machregs.R25, X25); (Machregs.R26, X26); (Machregs.R27, X27); (Machregs.R28, X28); (Machregs.R29, X29); (Machregs.R30, X30) ]
let volatile = ref 0
let vblocks : (Block.block, unit) Hashtbl.t = Hashtbl.create 97
let vol b = Hashtbl.mem vblocks b
(* the result of a load of a volatile variable: the machine's word, as a value of this kind *)
let given : (Asm.preg * AST.memory_chunk) option ref = ref None
let rec arg se (rs: regset) m a =
  let open AST in
  match a with
  | BA r -> rs r | BA_int n -> Vint n | BA_long n -> Vlong n
  | BA_addrstack o -> Val.offset_ptr (rs (IR X2)) o
  | BA_addrglobal (id, o) -> Globalenvs.Genv.symbol_address se id o
  | BA_loadstack (ch, o) -> (match Memory.Mem.loadv ch m (Val.offset_ptr (rs (IR X2)) o) with Some v -> v | None -> bad "a built-in's argument can't be loaded")
  | BA_loadglobal (ch, id, o) -> (match Memory.Mem.loadv ch m (Globalenvs.Genv.symbol_address se id o) with Some v -> v | None -> bad "a built-in's argument can't be loaded")
  | BA_addptr (a, b) -> Val.addl (arg se rs m a) (arg se rs m b)
  | _ -> bad "an argument of a built-in that the check does not know"

let run file =
  let ic = open_in_bin (Sys.getenv file) in
  let (p, names : Asm.program * (AST.ident * string) list) = Marshal.from_channel ic in close_in ic;
  (let ic = open_in_bin (Sys.getenv "ISA_IMAGE") in let n = in_channel_length ic in really_input ic mem 0 n; close_in ic);
  let syms = Hashtbl.create 9973 in
  (let ic = open_in (Sys.getenv "ISA_SYMS") in
   try while true do Scanf.sscanf (input_line ic) "%s %s %s" (fun a _ s -> Hashtbl.replace syms s (hex ("0x" ^ a))) done with End_of_file -> close_in ic);
  let name id = List.assoc id names in
  let se = Globalenvs.Genv.symboltbl (erase p) in
  let ge = Globalenvs.Genv.globalenv se p in
  let m0 = match Globalenvs.Genv.init_mem (erase p) with Some m -> m | None -> bad "no initial memory" in
  let k = ref 0 in
  List.iter (fun (id, d) ->
      let b = match Globalenvs.Genv.find_symbol se id with Some b -> b | None -> bad "no block" in
      (match Hashtbl.find_opt syms (name id) with Some a -> Hashtbl.replace beta b a | None -> (match d with AST.Gfun (AST.External _) -> () | _ -> Printf.printf "no address: %s\n" (name id)));
      match d with
      | AST.Gvar v -> if v.AST.gvar_volatile then Hashtbl.replace vblocks b ();
          (match Hashtbl.find_opt beta b with Some a -> live := (b, a, l64 (AST.init_data_list_size v.AST.gvar_init)) :: !live | None -> ())
      | AST.Gfun (AST.Internal f) ->
          let c = Array.of_list f.fn_code in
          let a = Array.init (Array.length c + 1) (fun i -> let s = Printf.sprintf "isa_%d" (label_base + !k + i) in
                                                     match Hashtbl.find_opt syms s with Some a -> a | None -> bad "no label %s" s) in
          k := !k + Array.length c + 1; Hashtbl.replace code b (f, c, a)
      | _ -> ()) p.AST.prog_defs;
  let main = match Globalenvs.Genv.find_symbol se p.AST.prog_main with Some b -> b | None -> bad "no main" in
  (* the caller's frame, of no size: the stack pointer at the start *)
  let m0, caller = Memory.Mem.alloc m0 Z.zero Z.zero in
  let sup = Memory.Mem.support m0 in
  let at b o = match Hashtbl.find_opt code b with Some (_, _, a) -> a.(Z.to_int (Integers.Ptrofs.unsigned o)) | None -> bad "a call of an external function" in
  let start = at main Integers.Ptrofs.zero in
  while !pc <> start && not !over do advance () done;
  if !over then bad "main is not reached";
  Hashtbl.replace beta caller regs.(2);
  let vlong w = Vlong (Integers.Int64.repr (Z.of_sint64 w)) in
  let rs = ref (table (fun r -> match r with PC -> Vptr (main, Integers.Ptrofs.zero) | IR X2 -> Vptr (caller, Integers.Ptrofs.zero) | IR r -> (let rec f i = if ir.(i) = r then i else f (i + 1) in vlong regs.(1 + f 0)) | FR _ -> Vundef)) in
  let m = ref m0 and steps = ref 0 and forms = Hashtbl.create 97 and stop = ref false and half = Array.make 32 false in
  let limit = try int_of_string (Sys.getenv "ISA_STEPS") with Not_found -> max_int in
  let where = ref "" in
  (try
    (try while not !stop && !steps < limit do
      let b, o = match !rs PC with Vptr (b, o) -> b, o | _ -> bad "the pc is no address" in
      let f, c, a = Hashtbl.find code b in
      let i = Z.to_int (Integers.Ptrofs.unsigned o) in
      let ins = c.(i) in
      let form = (let r = Obj.repr ins in if Obj.is_int r then - Obj.magic r - 1 else Obj.tag r) in
      where := Printf.sprintf "instruction %d of the function at 0x%Lx (form %d), pc 0x%Lx" i a.(0) form !pc;
      if a.(i) <> !pc then bad "the machine is not there";
      Hashtbl.replace forms form (1 + Option.value (Hashtbl.find_opt forms form) ~default:0);
      let special = match ins with Ploadsymbol_high _ -> true | _ -> false in
      let rs', m', alive = match ins with
        | Pbuiltin (ef, args, res) ->
            let vs = List.map (arg se !rs !m) args in
            let gone = List.map (fun r -> List.assoc_opt r mreg_x) (Machregs.destroyed_by_builtin ef) in
            let after v m = (table (fun r -> match r with
                | PC -> (match !rs PC with Vptr (b, o) -> Vptr (b, Integers.Ptrofs.add o Integers.Ptrofs.one) | v -> v)
                | _ when (match res with AST.BR x -> x = r | _ -> false) -> v
                | IR (X1 | X31) -> Vundef
                | IR x when List.mem (Some x) gone -> Vundef
                | FR x when List.exists (fun r -> preg_of r = FR x) (Machregs.destroyed_by_builtin ef) -> Vundef
                | _ -> !rs r)), m, true in
            (match ef, vs with
             | AST.EF_vload ch, [Vptr (b, o)] ->
                 incr volatile;
                 if vol b then begin (match res with AST.BR x -> given := Some (x, ch) | _ -> ()); after Vundef !m end      (* an event: any value *)
                 else (match Memory.Mem.load ch !m b (Integers.Ptrofs.unsigned o) with Some v -> after v !m | None -> bad "CompCert's semantics is stuck at a volatile load")
             | AST.EF_vstore ch, [Vptr (b, o); v] ->
                 incr volatile;
                 if vol b then after Vundef !m
                 else (match Memory.Mem.store ch !m b (Integers.Ptrofs.unsigned o) v with Some m -> after Vundef m | None -> bad "CompCert's semantics is stuck at a volatile store")
             | AST.EF_memcpy (sz, _), [Vptr (d, od); Vptr (s, os)] ->
                 (match Memory.Mem.loadbytes !m s (Integers.Ptrofs.unsigned os) sz with
                  | Some l -> (match Memory.Mem.storebytes !m d (Integers.Ptrofs.unsigned od) l with Some m -> after Vundef m | None -> bad "CompCert's semantics is stuck at a copy")
                  | None -> bad "CompCert's semantics is stuck at a copy")
             | (AST.EF_annot _ | AST.EF_debug _), _ -> after Vundef !m
             | _ -> bad "a built-in that the check does not know")
        | _ -> (match exec_instr sup se f ins !rs !m with Next' (r, m, l) -> table r, m, l
                | Stuck -> bad "CompCert's semantics is stuck (%s)" (String.concat ", " (List.map (fun r -> show (!rs (IR r))) [X10; X11; X12; X13; X14; X15; X31]))) in
      writes := [];
      (match ins with Pallocframe _ -> (match rs' (IR X2) with Vptr (b, _) -> Hashtbl.remove beta b | _ -> ()) | _ -> ());
      if a.(i + 1) <> a.(i) then begin
        let goal = match rs' PC with Vptr (b, o) -> at b o | Vlong n -> l64 (Integers.Int64.signed n) | _ -> bad "no next pc" in
        let n = ref 0 in
        advance (); incr n;
        while !pc <> goal && not !over && !n < 200 do advance (); incr n done;
        if !pc <> goal && !over then raise Exit;      (* the end of the log *)
        if !pc <> goal then bad "the machine does not get to 0x%Lx" goal
      end;
      let rs' = match !given with
        | None -> rs'
        | Some (x, ch) -> given := None;
            let w = match x with IR i -> regs.(1 + index i) | _ -> bad "a volatile load of a float" in
            let i32 z = Vint (Integers.Int.repr (Z.of_sint64 z)) in
            let v = match ch with AST.Mint64 -> vlong w | AST.Mint32 | AST.Mint8signed | AST.Mint8unsigned | AST.Mint16signed | AST.Mint16unsigned | AST.Mbool -> i32 w | _ -> bad "a volatile load of a float" in
            table (fun r -> if r = x then v else rs' r) in
      (match ins with
       | Pallocframe (sz, _) -> (match rs' (IR X2) with
           | Vptr (b, _) -> Hashtbl.replace beta b regs.(2); live := (b, regs.(2), l64 sz) :: !live | _ -> bad "no frame")
       | Pfreeframe _ -> (match !rs (IR X2) with Vptr (b, _) -> live := List.filter (fun (b', _, _) -> b' <> b) !live | _ -> ())
       | Ploadsymbol_high (r, _, _) -> Array.iteri (fun k r' -> if r = r' then half.(k + 1) <- true) ir
       | _ -> ());
      ignore special;
      for r = 1 to 31 do
        let v = rs' (IR ir.(r - 1)) in
        if half.(r) && v == !rs (IR ir.(r - 1)) then incr skipped
        else begin
          if not (match ins with Ploadsymbol_high (x, _, _) -> x = ir.(r - 1) | _ -> false) then half.(r) <- false;
          if half.(r) then incr skipped
          else if not (stands v regs.(r)) then bad "x%d is 0x%Lx, and CompCert has %s" r regs.(r) (show v)
        end
      done;
      in_memory := true;
      List.iter (fun (ad, n, w) ->
          match List.find_opt (fun (_, s, z) -> ad >= s && Int64.add ad (Int64.of_int n) <= Int64.add s z) !live with
          | None -> bad "the machine writes at 0x%Lx, which is in no block" ad
          | Some (b, _, _) when vol b -> ()
          | Some (b, s, _) ->
              incr words;
              (match Memory.Mem.loadbytes m' b (Z.of_sint64 (Int64.sub ad s)) (Z.of_sint n) with
               | None -> bad "0x%Lx can't be read in CompCert's memory" ad
               | Some l -> List.iteri (fun k mv -> if not (byte_ok mv (Int64.to_int (Int64.logand (Int64.shift_right_logical w (8 * k)) 0xFFL))) then bad "byte %d at 0x%Lx, where the machine writes 0x%Lx, is another one in CompCert's memory" k ad w) l)) !writes;
      in_memory := false;
      rs := rs'; m := m'; incr steps;
      if not alive || (match rs' PC with Vptr _ -> false | _ -> true) then stop := true
    done with Exit -> ());
    (* all of memory that is in use *)
    let total = ref 0 and undefined = ref 0 in
    List.iter (fun (b, s, z) ->
        if not (vol b) then for k = 0 to Int64.to_int z - 1 do
          match Memory.Mem.loadbytes !m b (Z.of_sint k) (Z.of_sint 1) with
          | Some [mv] -> let u = !noval in
              if not (byte_ok mv (Char.code (Bytes.get mem (Int64.to_int (Int64.sub s base) + k)))) then bad "at the end, byte 0x%Lx differs" (Int64.add s (Int64.of_int k));
              if !noval > u then incr undefined else incr total
          | _ -> incr undefined
        done) !live;
    Printf.printf "%s: %d steps of CompCert's semantics, %d instructions of the machine\nregisters compared %d times, left out %d; %d writes compared; %d bytes of memory at the end, %d without a number\nreturn addresses: %d times in a register, %d writes to memory; %d volatile accesses\nbytes above a saved number of 32 bits that are not zero, but its sign: %d\n%d forms of instructions; the result (x10): %Ld\n"
      (if !stop then "SAME, to the return of main" else "SAME, so far") !steps !instrs !compared !skipped !words !total !undefined !codeptrs !codeptrs_mem !volatile !signs (Hashtbl.length forms) regs.(10)
  with Bad s -> Printf.printf "DIFFERENT after %d steps, %s\n  %s\n" !steps !where s; exit 1)

let () = if Sys.getenv_opt "ISA_RUN" <> None then begin run "ISA_RUN"; exit 0 end
