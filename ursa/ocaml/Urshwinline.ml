(* Ursa Major: the function environment of the hardware inlining pass
   (HWInline.v, -fhw-fast): Inlining.funenv_program with
   Inliningaux.should_inline answering for the hardware inlining set. *)

let hw_funenv p =
  Inliningaux.hw_phase := true;
  Fun.protect ~finally:(fun () -> Inliningaux.hw_phase := false)
    (fun () -> Inlining.funenv_program p)
