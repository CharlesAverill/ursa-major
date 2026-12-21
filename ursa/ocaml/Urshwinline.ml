(* Ursa Major: the oracle of the hardware inlining pass (HWInline.v,
   -fhw-inline): the functions to inline into hardware functions, as
   chosen by Inliningaux.hw_inline_analysis.  HWInline builds the function
   environment from these answers; any answer is sound. *)

let hw_inline_set p =
  Inliningaux.hw_inline_analysis p;
  fun id -> not (Ursaaux.is_hardware_function id) && Hashtbl.mem Inliningaux.hw_inline_set id
