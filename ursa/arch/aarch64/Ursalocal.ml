(* Ursa Major: small data inside the unit (HWLocal).  A prototype for x86
   (ursa/arch/x86/Ursalocal.ml); nothing on this CPU. *)
let frame_words = ref 0
let table_bytes = ref 0
let frame (_: RTL.program) (_: BinNums.positive) (_: ValueDomain.romem) (f: RTL.coq_function) = f
let tables (_: RTL.program) (_: BinNums.positive) (_: ValueDomain.romem) (f: RTL.coq_function) = f
let table_read (_: Op.operation) (_: Registers.reg list) : (BinNums.positive * KIR.kexpr) option = None
let table_bytes_of (_: BinNums.positive) : string option = None
let size_limit () = Camlcoq.Nat.of_int 400
