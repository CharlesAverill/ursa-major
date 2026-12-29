(* Extraction of the Kôika package builder for ursa-hwgen, with the
   settings of Kôika's own extraction (koika/coq/ExtractionSetup.v), so
   that the extracted values have the representation Kôika's backends
   expect -- except that Z, N and positive keep their Rocq definitions
   (KIR's 64-bit constants do not fit OCaml's int). *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlString ExtrOcamlNatInt.
From compcert.ursa Require KIRwf KoikaPackage UrsaBusPort UrsaBusNet UrsaReqs UrsaCT UrsaCTNet UrsaCTStart UrsaErase UrsaOneReq UrsaPublic UrsaWrapper UrsaWrapperCircuit UrsaPoller UrsaAhead.
From Koika Require Vect.

Extract Constant Vect.index => int.
Extract Inductive Vect.index' => int [ "0" "Stdlib.succ" ]
  "(fun fthisone fanotherone n -> if n = 0 then fthisone () else fanotherone (n - 1))".
Extract Constant Vect.index_of_nat => "fun sz x -> if x < sz then Some x else None".
Extract Constant Vect.index_to_nat => "fun _ x -> x".
Extract Constant Vect.largest_index => "fun x -> x".
Global Set Extraction KeepSingleton.

Extraction "ursa_koika.ml" KoikaPackage.kpackage KoikaPackage.ksim KoikaPackage.kverilog KIRwf.kd_wf
  UrsaBusPort.bus_design UrsaBusPort.rdreg UrsaBusNet.bus_ok
  UrsaWrapperCircuit.wrapper_package UrsaWrapper.wrap_ok UrsaPoller.poller_package UrsaAhead.ahead_package UrsaAhead.ahead_ok UrsaAhead.ahead_design
  UrsaReqs.gates UrsaReqs.reqs_ok UrsaReqs.port_ok UrsaOneReq.single_ok UrsaPublic.public_regs
  UrsaCT.ct_errors UrsaCT.ct_check UrsaCT.start_points UrsaCT.aeval UrsaCT.aexec UrsaCT.called UrsaCT.statuses UrsaCT.public_after UrsaCT.public_stop UrsaCT.said UrsaCT.preserved
  UrsaCTNet.no_cpu UrsaCTStart.start_ok UrsaErase.erase_ok UrsaReqs.no_fpu.
