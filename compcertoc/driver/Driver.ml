(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

open Printf
open Commandline
open Clflags
open CommonOptions
open Timing
open Driveraux
open Frontend
open Assembler
open Linker
open Diagnostics

(* Name used for version string etc. *)
let tool_name = "C verified compiler"

(* Optional sdump suffix *)
let sdump_suffix = ref ".json"

let nolink () =
  !option_c || !option_S || !option_E || !option_interp

let object_filename sourcename =
  if nolink () then
    output_filename ~final: !option_c sourcename ~suffix:".o"
  else
    tmp_file ".o"

(* Ursa Major: hardware generation and simulation linking *)

let ursa_pending_bus : string option ref = ref None

let ursa_hwgen () =
  match Sys.getenv_opt "URSA_HWGEN" with
  | Some p -> p
  | None ->
      let here = Filename.concat (Filename.dirname Sys.executable_name) "ursa-hwgen" in
      if Sys.file_exists here then here else "ursa-hwgen"

(* The C++ compiler and the linker for the simulation model: those of the
   target, found next to the linker driver.  [/opt/x/aarch64-linux-gnu-gcc-12]
   gives [/opt/x/aarch64-linux-gnu-g++-12] and [/opt/x/aarch64-linux-gnu-ld]. *)
let re_cross_gcc = Str.regexp "^\\(.*-\\)gcc\\(-[0-9.]+\\)?$"

let ursa_tool name =
  match Configuration.linker with
  | path :: _ when Str.string_match re_cross_gcc (Filename.basename path) 0 ->
      let base = Filename.basename path in
      let prefix = Str.matched_group 1 base in
      let version = try Str.matched_group 2 base with Not_found -> "" in
      let tool = prefix ^ name ^ (if name = "g++" then version else "") in
      if Filename.is_implicit path then tool
      else Filename.concat (Filename.dirname path) tool
  | _ -> name

let ursa_process_designs sourcename designs =
  let kirfile = output_filename sourcename ~suffix:".kir" in
  let hwdir = output_filename sourcename ~suffix:".ursa" in
  PrintKIR.print_designs kirfile designs;
  if !option_v then
    eprintf "Ursa Major: %d hardware function(s) -> %s\n"
      (List.length designs) hwdir;
  let rc = command ([ursa_hwgen (); kirfile; "-o"; hwdir]
                    @ (if !Ursaaux.option_no_verilog then ["-no-verilog"] else [])
                    @ List.concat_map (fun x -> ["-constant-time"; x]) (List.rev !Ursaaux.option_hw_constant_time)) in
  if rc <> 0 then command_error "ursa-hwgen" rc;
  if not !option_S then begin
    let obj = tmp_file ".o" in
    let rc = command ([ursa_tool "g++"; "-std=c++17"; "-O1"; "-w"; "-DNEEDS_BOOST_MULTIPRECISION"; "-I"; hwdir; "-c";
                      Filename.concat hwdir "ursa_sim.cpp"; "-o"; obj]
                     @ List.filter ((<>) "") (String.split_on_char ' ' (try Sys.getenv "URSA_CXXFLAGS" with Not_found -> ""))) in
    if rc <> 0 then command_error "g++ (hardware simulator)" rc;
    ursa_pending_bus := Some obj
  end

(* The simulation model of the hardware units of a C file is merged into
   the file's object (ld -r), so that separately compiled objects link. *)
let ursa_merge_bus objname =
  match !ursa_pending_bus with
  | None -> ()
  | Some bus ->
      ursa_pending_bus := None;
      let tmp = tmp_file ".o" in
      let rc = command [ursa_tool "ld"; "-r"; "-o"; tmp; objname; bus] in
      if rc <> 0 then command_error "ld -r (hardware simulator)" rc;
      let rc = command ["cp"; tmp; objname] in
      if rc <> 0 then command_error "cp" rc

(* The models are C++: link libstdc++ when (and only when) needed. *)
let ursa_link_args = ["-Wl,--push-state,--as-needed"; "-lstdc++"; "-lm"; "-Wl,--pop-state"]

(* From CompCert C AST to asm *)

let compile_c_files files ofile =
  let sourcename = fst (List.hd files) in
  Ursaaux.current_source := sourcename;
  (* Prepare to dump Clight, RTL, etc, if requested *)
  let set_dest dst opt ext =
    dst := if !opt then Some (output_filename sourcename ~suffix:ext)
      else None in
  set_dest Cprint.destination option_dparse ".parsed.c";
  set_dest PrintCsyntax.destination option_dcmedium ".compcert.c";
  set_dest PrintClight.destination option_dclight ".light.c";
  set_dest PrintCminor.destination option_dcminor ".cm";
  set_dest PrintRTL.destination option_drtl ".rtl";
  set_dest Regalloc.destination_alloctrace option_dalloctrace ".alloctrace";
  set_dest PrintLTL.destination option_dltl ".ltl";
  set_dest PrintMach.destination option_dmach ".mach";
  set_dest AsmToJSON.destination option_sdump !sdump_suffix;
  (* Parse the ast *)
  let csyntax = parse_c_files files in
  (* Convert to Asm *)
  let opts =
    { HWFast.o_depth = Camlcoq.Nat.of_int !Ursaaux.option_hw_depth;
      HWFast.o_branches = Camlcoq.Nat.of_int !Ursaaux.option_hw_branches;
      HWFast.o_memport = !Ursaaux.option_hw_memport;
      HWFast.o_lports = Camlcoq.Nat.of_int !Ursaaux.option_hw_lports;
      HWFast.o_fports = Camlcoq.Nat.of_int (if !Ursaaux.option_hw_memport then !Ursaaux.option_hw_fports else 0);
      HWFast.o_narrow = !Ursaaux.option_hw_narrow;
      HWFast.o_sports = Camlcoq.Nat.of_int !Ursaaux.option_hw_sports;
      HWFast.o_partition = Camlcoq.Nat.of_int !Ursaaux.option_hw_partition;
      HWFast.o_hwinline = !Ursaaux.option_hw_inline;
      HWFast.o_ext = !Ursaaux.option_hw_ext && not !Ursaaux.option_hw_memport;
      HWFast.o_erase = Ursaaux.hw_erase ();
      HWFast.o_simp = !Ursaaux.option_hw_simp } in
  Ursacoalesce.fast_options := if !Ursaaux.option_hw_fast then Some opts else None;
  let asm, designs =
    match (if !Ursalocal.frame_words > 0 || !Ursalocal.table_bytes > 0 then begin
             (* a prototype, not proved (HWLocal.v) *)
             if !Ursaaux.option_hw_memport then fatal_error no_loc "-fhw-frame-regs and -fhw-tables: not with -fhw-memport";
             Ursacoalesce.fast_options := None;
             HWLocal.transf_c_program_hw_local opts csyntax
           end else if !Ursaaux.option_hw_fast then
             UrsaCompiler.transf_c_program_hw_fast
               opts csyntax
           else UrsaCompiler.transf_c_program_hw csyntax) with
    | Errors.OK (asm, designs) ->
        begin match Asmexpand.expand_program asm with
        | Errors.OK asm -> (asm, designs)
        | Errors.Error msg -> fatal_error (file_loc sourcename) "%a" print_error msg
        end
    | Errors.Error msg ->
      let loc = file_loc sourcename in
        fatal_error loc "%a"  print_error msg in
  if designs <> [] then begin PrintKIR.set_program asm; PrintKIR.set_params csyntax; ursa_process_designs sourcename designs end
  (* a check that has nothing to check has not passed *)
  else if !Ursaaux.option_hw_constant_time <> [] then
    fatal_error no_loc "-fhw-constant-time: %s has no hardware function" sourcename;
  (* Dump Asm in binary and JSON format *)
  AsmToJSON.print_if asm sourcename;
  (* Print Asm in text form *)
  let oc = open_out ofile in
  PrintAsm.print_program oc asm;
  close_out oc

let compile_c_file sourcename ifile ofile = compile_c_files [(sourcename, ifile)] ofile

(* -fwhole-program: the C files of the command line are one program.  They
   are kept here, and compiled together at the end. *)
let option_whole_program = ref false
let whole_files = ref []

(* From C source to asm *)

let compile_i_file sourcename preproname =
  if !option_whole_program then begin
    whole_files := (sourcename, preproname) :: !whole_files;
    ""
  end else
  if !option_interp then begin
    Machine.config := Machine.compcert_interpreter !Machine.config;
    (* let csyntax = parse_c_file sourcename preproname in
     Interp.execute csyntax; *)
        ""
  end else if !option_S then begin
    compile_c_file sourcename preproname
      (output_filename ~final:true sourcename ~suffix:".s");
    ""
  end else begin
    let asmname =
      if !option_dasm
      then output_filename sourcename ~suffix:".s"
      else tmp_file ".s" in
    compile_c_file sourcename preproname asmname;
    let objname = object_filename sourcename  in
    assemble asmname objname;
    ursa_merge_bus objname;
    objname
  end

(* Processing of a .c file *)

let process_c_file sourcename =
  ensure_inputfile_exists sourcename;
  if !option_E then begin
    preprocess sourcename (output_filename_default "-");
    ""
  end else begin
    let preproname = if !option_dprepro then
      output_filename sourcename ~suffix:".i"
    else
      tmp_file ".i" in
    preprocess sourcename preproname;
    compile_i_file sourcename preproname
  end

(* The files of -fwhole-program, to one object *)

let compile_whole_program () =
  match List.rev !whole_files with
  | [] -> []
  | (first, _) :: _ as files ->
      if !option_interp then fatal_error no_loc "-fwhole-program: not with -interp";
      if !option_S then begin
        compile_c_files files (output_filename ~final:true first ~suffix:".s"); []
      end else begin
        let asmname =
          if !option_dasm then output_filename first ~suffix:".s" else tmp_file ".s" in
        compile_c_files files asmname;
        let objname = object_filename first in
        assemble asmname objname;
        ursa_merge_bus objname;
        [objname]
      end

(* Processing of a .i / .p file (preprocessed C) *)

let process_i_file sourcename =
  ensure_inputfile_exists sourcename;
  compile_i_file sourcename sourcename

(* Processing of .S and .s files *)

let process_s_file sourcename =
  ensure_inputfile_exists sourcename;
  let objname = object_filename sourcename in
  assemble sourcename objname;
  objname

let process_S_file sourcename =
  ensure_inputfile_exists sourcename;
  if !option_E then begin
    preprocess sourcename (output_filename_default "-");
    ""
  end else begin
    let preproname = tmp_file ".s" in
    preprocess sourcename preproname;
    let objname = object_filename sourcename in
    assemble preproname objname;
    objname
  end

(* Processing of .h files *)

let process_h_file sourcename =
  if !option_E then begin
    ensure_inputfile_exists sourcename;
    preprocess sourcename (output_filename_default "-");
    ""
  end else
    fatal_error no_loc "input file %s ignored (not in -E mode)\n" sourcename

let target_help =
  if Configuration.arch = "arm" && Configuration.model <> "armv6" then
{|Target processor options:
  -mthumb        Use Thumb2 instruction encoding
  -marm          Use classic ARM instruction encoding
|} ^
(if Configuration.model <> "armv6t2" then
{|  -midiv         Enable integer division extension
|} else "")
else
  ""

let toolchain_help =
  if not Configuration.gnu_toolchain then begin
{|Toolchain options:
  -t tof:env     Select target processor for the diab toolchain
|} end else
    ""

let usage_string =
  version_string tool_name ^
  {|Usage: ccomp [options] <source files>
Recognized source files:
  .c             C source file
  .i or .p       C source file that should not be preprocessed
  .s             Assembly file
  .S or .sx      Assembly file that must be preprocessed
  .o             Object file
  .a             Library file
Processing options:
  -c             Compile to object file only (no linking), result in <file>.o
  -E             Preprocess only, send result to standard output
  -S             Compile to assembler only, save result in <file>.s
  -o <file>      Generate output in <file>
|} ^
  prepro_help ^
  language_support_help ^
 DebugInit.debugging_help ^
{|Optimization options: (use -fno-<opt> to turn off -f<opt>)
  -O             Optimize the compiled code [on by default]
  -O0            Do not optimize the compiled code
  -O1 -O2 -O3    Synonymous for -O
  -Os            Optimize for code size in preference to code speed
  -Obranchless   Optimize to generate fewer conditional branches; try to produce
                 branch-free instruction sequences as much as possible
  -ftailcalls    Optimize function calls in tail position [on]
  -fconst-prop   Perform global constant propagation  [on]
  -ffloat-const-prop <n>  Control constant propagation of floats
                   (<n>=0: none, <n>=1: limited, <n>=2: full; default is full)
  -fcse          Perform common subexpression elimination [on]
  -fredundancy   Perform redundancy elimination [on]
  -finline       Perform inlining of functions [on]
  -finline-functions-called-once Integrate functions only required by their
                 single caller [on]
  -fif-conversion Perform if-conversion (generation of conditional moves) [on]
Code generation options: (use -fno-<opt> to turn off -f<opt>)
  -fpic / -fPIC  Generate position-independent code [off]
  -fpie / -fPIE  Generate position-independent executables [on if supported]
  -ffpu          Use FP registers for some integer operations [on]
  -fsmall-data <n>  Set maximal size <n> for allocation in small data area
  -fsmall-const <n>  Set maximal size <n> for allocation in small constant area
  -falign-functions <n>  Set alignment (in bytes) of function entry points
  -falign-branch-targets <n>  Set alignment (in bytes) of branch targets
  -falign-cond-branches <n>  Set alignment (in bytes) of conditional branches
  -fcommon       Put uninitialized globals in the common section [off].
Ursa Major (heterogeneous compilation) options:
  -fhardware     Compile functions marked __attribute((hardware)) to hardware [on]
  -fno-hardware  Ignore the hardware attribute (all-software reference build)
  -fwhole-program  Compile the C files of the command line as one program: the
                 theorems about whole programs then cover all of them [off]
  -fhardware-functions=<f>,<g>,...  Also compile these functions to hardware
                 ("*" = every function except main and variadic functions)
  -fno-hardware-verilog  Generate only the simulation model, not Verilog
  -fhw-inline    Inline the functions called by hardware functions into them
                 (except recursive and large ones, those with loops, and
                 those with instructions the unit cannot execute) [off]
  -fhw-inline-loops  Also inline callees with loops [off]
  -fhw-fast      Fast hardware units: operations chained into one cycle, loads,
                 stores and floating point in the unit (verified:
                 ursa/theories-oc/UrsaFastEnd.v) [off]
  -fhw-constant-time=<f>[:public=x,y,...][:mem=x+k,...]  Check that the cycles and the
                 addresses of unit f, and what it gives to the CPU, depend
                 on these parameters only (docs/constant-time.md)
  -fhw-chain=<n>  Like -fhw-fast, with combinational depth <n> per cycle [8]
                 (0: one instruction per cycle)
  -fhw-branches=<n>  Like -fhw-fast; a cycle goes through up to <n> nested
                 branches (both sides computed, if-conversion) [2]
  -fhw-erase     Like -fhw-fast; a unit writes 0 to its registers when a call ends
                 (with -fhw-constant-time this is on; -fno-hw-erase turns it off)
  -fno-hw-ext    Like -fhw-fast; loads, stores and floating-point operations stay on
                 the CPU
  -fhw-memport   Like -fhw-fast; the unit has memory ports, for loads and
                 stores (NOT VERIFIED; the options about store ports, local
                 memories, partitioning and -fhw-fpu imply it) [off]
  -fhw-load-ports=<n>  Like -fhw-fast; up to <n> loads in flight at once,
                 the block going on while they are [2]
  -fhw-inline-size=<n>  With -fhw-inline, inline callees of up to <n>
                 RTL instructions, and of up to 4*<n> with their own
                 callees inlined [400]
  -fhw-fpu[=<n>]  Like -fhw-fast; floating-point operations go to <n>
                 ports of a floating-point unit instead of the CPU [0; 2]
  -fhw-narrow    Like -fhw-fast; registers of 32-bit values (int, float)
                 are written masked to 32 bits, halving them in synthesis [off]
  -fhw-store-ports=<n>  Like -fhw-fast; up to <n> stores per cycle [1]
  -fhw-partition=<n>  Like -fhw-fast; a frame of up to <n> equal slots (<n>/4
                 if indexed by variables), whose address stays in the unit,
                 becomes registers [0: off]
  -fhw-simp      Like -fhw-fast; simplify the expressions of a cycle (constants,
                 products by constants, rotations), and measure their depth
                 without the wires [off]
  -fhw-cut-loops  Like -fhw-fast; a cycle ends before the header of a loop
                 instead of running into the next iteration: fewer states and
                 copies, sometimes more cycles [off]
  -fhw-bind      Like -fhw-fast; a value that lives within a cycle never shares
                 a register with one that lives longer, and copies share
                 one when they can: smaller multiplexers [off]
  -fhw-sched     Like -fhw-fast; reorder straight-line code so that loads
                 issue early (list scheduling) [off]
  -fhw-sched-window=<n>  An instruction moves up by at most <n> positions,
                 which bounds the registers live at once [48]
  -fhw-unroll[=<n>]  Like -fhw-fast; fully unroll the loops with a constant
                 trip count whose unrolled code is at most <n> RTL
                 instructions [0: off; 1000]
  -fhw-local-mem  Like -fhw-fast; the frame (if its address stays in the
                 unit) and read-only tables in on-chip memories [off]
  -fhw-local-globals  Like -fhw-local-mem; also the writable globals of units
                 without upcalls (copied in at the start, written back) [off]
  Environment: URSA_HWGEN (path of ursa-hwgen), URSA_TRACE=1 (trace the
                 CPU <-> hardware MMIO protocol when the program runs)
|} ^
 target_help ^
 toolchain_help ^
 assembler_help ^
 linker_help ^
{|Tracing options:
  -dprepro       Save C file after preprocessing in <file>.i
  -dparse        Save C file after parsing and elaboration in <file>.parsed.c
  -dc            Save generated Compcert C in <file>.compcert.c
  -dclight       Save generated Clight in <file>.light.c
  -dcminor       Save generated Cminor in <file>.cm
  -drtl          Save RTL at various optimization points in <file>.rtl.<n>
  -dltl          Save LTL after register allocation in <file>.ltl
  -dmach         Save generated Mach code in <file>.mach
  -dasm          Save generated assembly in <file>.s
  -dall          Save all generated intermediate files in <file>.<ext>
  -sdump         Save info for post-linking validation in <file>.json
|} ^
  general_help ^
  warning_help ^
  {|Interpreter mode:
  -interp        Execute given .c files using the reference interpreter
  -quiet         Suppress diagnostic messages for the interpreter
  -trace         Have the interpreter produce a detailed trace of reductions
  -random        Randomize execution order
  -all           Simulate all possible execution orders
  -main <name>   Start executing at function <name> instead of main()
|}

let print_usage_and_exit () =
  printf "%s" usage_string; exit 0

let dump_mnemonics destfile =
  let oc = open_out_bin destfile in
  let pp = Format.formatter_of_out_channel oc in
  AsmToJSON.pp_mnemonics pp;
  Format.pp_print_flush pp ();
  close_out oc;
  exit 0

let optimization_options = [
  option_ftailcalls; option_fifconversion; option_fconstprop; option_fcse;
  option_fredundancy; option_finline; option_finline_functions_called_once;
]

let set_all opts () = List.iter (fun r -> r := true) opts
let unset_all opts () = List.iter (fun r -> r := false) opts

let num_source_files = ref 0

let num_input_files = ref 0

let cmdline_actions =
  let f_opt name ref =
    [Exact("-f" ^ name), Set ref; Exact("-fno-" ^ name), Unset ref] in
  let check_align n =
    if n <= 0 || ((n land (n - 1)) <> 0) then
      error no_loc "requested alignment %d is not a power of 2" n
    in
  let set_pic_mode () =
    if Configuration.pic_supported
    then option_fpic := true
    else warning no_loc Unnamed
         "option -fpic not supported on this platform, ignored" in
  let set_pie_mode () =
    if Configuration.pic_supported
    then option_fpie := true
    else warning no_loc Unnamed
         "option -fpie not supported on this platform, ignored" in
  [
(* Getting help *)
  Exact "-help", Unit print_usage_and_exit;
  Exact "--help", Unit print_usage_and_exit;]
(* Getting version info *)
  @ version_options tool_name @
(* Enforcing CompCert build numbers for QSKs and mnemonics dump *)
  (if Version.buildnr <> "" then
     [Exact "-dump-mnemonics", String  dump_mnemonics;]
   else []) @
(* Processing options *)
 [ Exact "-c", Set option_c;
  Exact "-E", Set option_E;
  Exact "-S", Set option_S;
  Exact "-o", String(fun s -> option_o := Some s);
  Prefix "-o", Self (fun s -> let s = String.sub s 2 ((String.length s) - 2) in
                              option_o := Some s);]
  (* Preprocessing options *)
    @ prepro_actions @
  (* Language support options *)
    language_support_options
  (* Debugging options *)
    @ DebugInit.debugging_actions @
(* Code generation options -- more below *)
 [
  Exact "-O0", Unit (unset_all optimization_options);
  Exact "-O", Unit (set_all optimization_options);
  _Regexp "-O[123]$", Unit (set_all optimization_options);
  Exact "-Os", Set option_Osize;
  Exact "-Obranchless", Set option_Obranchless;
  Exact "-fsmall-data", Integer(fun n -> option_small_data := n);
  Exact "-fsmall-const", Integer(fun n -> option_small_const := n);
  Exact "-ffloat-const-prop", Integer(fun n -> option_ffloatconstprop := n); 
  Exact "-falign-functions", Integer(fun n -> check_align n; option_falignfunctions := Some n);
  Exact "-falign-branch-targets", Integer(fun n -> check_align n; option_falignbranchtargets := n);
  Exact "-falign-cond-branches", Integer(fun n -> check_align n; option_faligncondbranchs := n);
  Exact "-fpic", Unit set_pic_mode;
  Exact "-fPIC", Unit set_pic_mode;
  Exact "-fno-pic", Unset option_fpic;
  Exact "-fno-PIC", Unset option_fpic;
  Exact "-fpie", Unit set_pie_mode;
  Exact "-fPIE", Unit set_pie_mode;
  Exact "-fno-pie", Unset option_fpie;
  Exact "-fno-PIE", Unset option_fpie ] @
      f_opt "common" option_fcommon @
(* Target processor options *)
  (if Configuration.arch = "arm" then
    if Configuration.model = "armv6" then
      [ Exact "-marm", Ignore ] (* Thumb needs ARMv6T2 or ARMv7 *)
    else
      [ Exact "-mthumb", Set option_mthumb;
        Exact "-marm", Unit (fun () ->
            if Configuration.model = "armv7m" then
              fatal_error no_loc "architecture 'armv7m' does not support 'ARM' execution mode";
            option_mthumb := false);] @
      (if Configuration.model <> "armv6t2" then
        [Exact "-midiv", Set option_midiv;]
       else [])
   else []) @
(* Toolchain options *)
    (if not Configuration.gnu_toolchain then
       [Exact "-t", String (fun arg -> push_linker_arg "-t"; push_linker_arg arg;
                             prepro_options := arg :: "-t" :: !prepro_options;
                             assembler_options := arg :: "-t" :: !assembler_options;)]
     else
       []) @
(* Assembling options *)
  assembler_actions @
(* Linking options *)
  linker_actions @
(* Tracing options *)
 [ Exact "-dprepro", Set option_dprepro;
  Exact "-dparse", Set option_dparse;
  Exact "-dc", Set option_dcmedium;
  Exact "-dclight", Set option_dclight;
  Exact "-dcminor", Set option_dcminor;
  Exact "-drtl", Set option_drtl;
  Exact "-dltl", Set option_dltl;
  Exact "-dalloctrace", Set option_dalloctrace;
  Exact "-dmach", Set option_dmach;
  Exact "-dasm", Set option_dasm;
  Exact "-dall", Self (fun _ ->
    option_dprepro := true;
    option_dparse := true;
    option_dcmedium := true;
    option_dclight := true;
    option_dcminor := true;
    option_drtl := true;
    option_dltl := true;
    option_dalloctrace := true;
    option_dmach := true;
    option_dasm := true);
  Exact "-sdump", Set option_sdump;
  Exact "-sdump-suffix", String (fun s -> option_sdump := true; sdump_suffix:= s);
  Exact "-sdump-folder", String (fun s -> AsmToJSON.sdump_folder := s);] @
(* General options *)
   general_options @
(* Diagnostic options *)
  warning_options @
(* Interpreter mode *)
 [ Exact "-interp", Set option_interp;
 (* Exact "-quiet", Unit (fun () -> Interp.trace := 0);
  Exact "-trace", Unit (fun () -> Interp.trace := 2);
  Exact "-random", Unit (fun () -> Interp.mode := Interp.Random);
  Exact "-all", Unit (fun () -> Interp.mode := Interp.All); *)
  Exact "-main", String (fun s -> main_function_name := s)
 ]
(* Optimization options *)
(* -f options: come in -f and -fno- variants *)
  @ f_opt "tailcalls" option_ftailcalls
  @ f_opt "if-conversion" option_fifconversion
  @ f_opt "const-prop" option_fconstprop
  @ f_opt "cse" option_fcse
  @ f_opt "redundancy" option_fredundancy
  @ f_opt "inline" option_finline
  @ f_opt "inline-functions-called-once" option_finline_functions_called_once
(* Code generation options *)
  @ [ Exact "-fhardware", Unset Ursaaux.option_hardware_off;
      Exact "-fno-hardware", Set Ursaaux.option_hardware_off;
      Exact "-fno-hardware-verilog", Set Ursaaux.option_no_verilog;
      Exact "-fhardware-verilog", Unset Ursaaux.option_no_verilog;
      Exact "-fhw-inline", Set Ursaaux.option_hw_inline;
      Exact "-fno-hw-inline", Unset Ursaaux.option_hw_inline;
      Exact "-fhw-inline-loops", Set Ursaaux.option_hw_inline_loops;
      Exact "-fno-hw-inline-loops", Unset Ursaaux.option_hw_inline_loops;
      Exact "-fhw-fast", Set Ursaaux.option_hw_fast;
      Exact "-fno-hw-fast", Unset Ursaaux.option_hw_fast;
      Prefix "-fhw-constant-time=", Self (fun s ->
        let n = String.length "-fhw-constant-time=" in
        Ursaaux.option_hw_constant_time := String.sub s n (String.length s - n) :: !Ursaaux.option_hw_constant_time);
      Prefix "-fhw-chain=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursaaux.option_hw_depth := int_of_string (String.sub s 11 (String.length s - 11)));
      Prefix "-fhw-branches=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursaaux.option_hw_branches := int_of_string (String.sub s 14 (String.length s - 14)));
      Exact "-fhw-memport", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true);
      Prefix "-fhw-load-ports=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursaaux.option_hw_lports := max 1 (int_of_string (String.sub s 16 (String.length s - 16))));
      Exact "-fhw-local-mem", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true; Ursaaux.option_hw_localmem := true);
      Exact "-fno-hw-local-mem", Self (fun _ -> Ursaaux.option_hw_localmem := false);
      Exact "-fhw-local-globals", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true; Ursaaux.option_hw_localmem := true; Ursaaux.option_hw_localglobals := true);
      Prefix "-fhw-inline-size=", Self (fun s ->
        Ursaaux.option_hw_inline_size := int_of_string (String.sub s 17 (String.length s - 17)));
      Exact "-fhw-fpu", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true; Ursaaux.option_hw_fports := 2);
      Prefix "-fhw-fpu=", Self (fun s ->
        Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true;
        Ursaaux.option_hw_fports := max 0 (int_of_string (String.sub s 9 (String.length s - 9))));
      Exact "-fhw-narrow", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_narrow := true);
      Prefix "-fhw-store-ports=", Self (fun s ->
        Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true;
        Ursaaux.option_hw_sports := max 1 (int_of_string (String.sub s 17 (String.length s - 17))));
      Prefix "-fhw-partition=", Self (fun s ->
        Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := true;
        Ursaaux.option_hw_partition := max 0 (int_of_string (String.sub s 15 (String.length s - 15))));
      Exact "-fhw-unroll", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursunroll.budget := 1000);
      Prefix "-fhw-unroll=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursunroll.budget := max 0 (int_of_string (String.sub s 12 (String.length s - 12))));
      Prefix "-fhw-frame-regs=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursalocal.frame_words := max 0 (int_of_string (String.sub s 16 (String.length s - 16))));
      Prefix "-fhw-tables=", Self (fun s ->
        Ursaaux.option_hw_fast := true;
        Ursalocal.table_bytes := max 0 (int_of_string (String.sub s 12 (String.length s - 12))));
      Exact "-fhw-simp", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_simp := true);
      Exact "-fno-hw-simp", Self (fun _ -> Ursaaux.option_hw_simp := false);
      Exact "-fhw-cut-loops", Self (fun _ -> Ursaaux.option_hw_fast := true; Urscut.loops := true);
      Exact "-fno-hw-cut-loops", Self (fun _ -> Urscut.loops := false);
      Exact "-fhw-bind", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursacoalesce.bind := true);
      Exact "-fno-hw-bind", Self (fun _ -> Ursacoalesce.bind := false);
      Exact "-fhw-sched", Self (fun _ -> Ursaaux.option_hw_fast := true; Urssched.enabled := true);
      Prefix "-fhw-sched-window=", Self (fun s ->
        Urssched.window := max 1 (int_of_string (String.sub s 18 (String.length s - 18))));
      Exact "-fno-hw-sched", Self (fun _ -> Urssched.enabled := false);
      Exact "-fhw-erase", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_erase := Some true);
      Exact "-fno-hw-erase", Self (fun _ -> Ursaaux.option_hw_erase := Some false);
      Exact "-fno-hw-ext", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_ext := false);
      Exact "-fno-hw-memport", Self (fun _ -> Ursaaux.option_hw_fast := true; Ursaaux.option_hw_memport := false);
      Exact "-fwhole-program", Set option_whole_program;
      Prefix "-fhardware-functions=", Self (fun s ->
        Ursaaux.add_hw_names (String.sub s 21 (String.length s - 21))) ]
  @ f_opt "fpu" option_ffpu
  @ f_opt "sse" option_ffpu (* backward compatibility *)
  @ [
(* Catch options that are not handled *)
  Prefix "-", Self (fun s ->
      fatal_error no_loc "Unknown option `%s'" s);
(* File arguments *)
  Suffix ".c", Self (fun s ->
      push_action process_c_file s; incr num_source_files; incr num_input_files);
  Suffix ".i", Self (fun s ->
      push_action process_i_file s; incr num_source_files; incr num_input_files);
  Suffix ".p", Self (fun s ->
      push_action process_i_file s; incr num_source_files; incr num_input_files);
  Suffix ".s", Self (fun s ->
      push_action process_s_file s; incr num_source_files; incr num_input_files);
  Suffix ".S", Self (fun s ->
      push_action process_S_file s; incr num_source_files; incr num_input_files);
  Suffix ".sx", Self (fun s ->
      push_action process_S_file s; incr num_source_files; incr num_input_files);
  Suffix ".o", Self (fun s -> push_linker_arg s; incr num_input_files);
  Suffix ".a", Self (fun s -> push_linker_arg s; incr num_input_files);
  (* GCC compatibility: .o.ext files and .so files are also object files *)
  _Regexp ".*\\.o\\.", Self (fun s -> push_linker_arg s; incr num_input_files);
  Suffix ".so", Self (fun s -> push_linker_arg s; incr num_input_files);
  (* GCC compatibility: .h files can be preprocessed with -E *)
  Suffix ".h", Self (fun s ->
      push_action process_h_file s; incr num_source_files; incr num_input_files);
  ]

let _ =
  try
    Gc.set { (Gc.get()) with
                Gc.minor_heap_size = 524288; (* 512k *)
                Gc.major_heap_increment = 4194304 (* 4M *)
           };
    Printexc.record_backtrace true;
    Frontend.init ();
    parse_cmdline cmdline_actions;
    Diagnostics.raise_on_errors (); (* Any error for command line arguments? *)
    DebugInit.init (); (* Initialize the debug functions *)
    if nolink () && !option_o <> None && !num_source_files >= 2 && not (!option_whole_program && not !option_E) then
      fatal_error no_loc "ambiguous '-o' option (multiple source files)";
    if !num_input_files = 0 then
      fatal_error no_loc "no input file";
    if not !option_interp && !main_function_name <> "main" then
      fatal_error no_loc "option '-main' requires option '-interp'";
    let linker_args = time "Total compilation time" perform_actions () in
    let linker_args = List.filter (fun a -> a <> "") linker_args in
    let linker_args = compile_whole_program () @ linker_args in
    if not (nolink ()) && linker_args <> [] then begin
      linker (output_filename_default "a.out") (linker_args @ ursa_link_args)
    end;
    check_errors ()
  with
  | Sys_error msg
  | CmdError msg -> error no_loc "%s" msg; exit 2
  | Abort -> error_summary (); exit 2
  | e -> crash e
