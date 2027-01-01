(* ======================================================== *)
(*  RuntimeProof: ported from HOL4's
    basis/RuntimeProofScript.sml
    A proof theory, with 1 definition and 4 theorems.  Needed by
    basisProg.ml and basis_ffi.ml.  *)
(* ======================================================== *)

(*
  Proof about the exit function in the Runtime module.
*)

needs "basis/RuntimeProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/runtimeFFI.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cfMain.ml";;
needs "lib/integer_word.ml";;
needs "lib/set_sep.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "RuntimeProof"
  ["RuntimeProg"; "cf"; "cfLetAuto"; "cfMain"; "ml_prog"; "ml_translator";
   "mlstring"; "runtimeFFI"];;

let _ = do_list hide_constant ["abort"];;

(* heap predicate for the (trivial) runtime state *)

let RUNTIME_def = new_definition
  `RUNTIME =
     IOx runtime_ffi_part one`;;

let RUNTIME_FFI_part_hprop = prove
 (`FFI_part_hprop RUNTIME`,
  CHEAT_TAC);;

(* HOL4 RuntimeProofScript.sml:30: ML code, not ported *)

(* Runtime_exit_spec *)
let runtime_exit_spec = prove
 (`INT i iv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     Runtime_exit_v [iv]
     (RUNTIME)
     (POSTf (\n. \c b. RUNTIME * cond (n = (implode "exit") /\ c = [] /\ b
       = [i2w i])))`,
  CHEAT_TAC);;

cake_declare "Runtime_abort_v" `:semanticPrimitives_v`;;

(* Runtime_abort_spec *)
let runtime_abort_spec = prove
 (`UNIT_TYPE u uv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     (Runtime_abort_v) [uv]
     (RUNTIME)
     (POSTf (\n. \c b. RUNTIME * cond (n = (implode "exit") /\ c = [] /\ b
       = [(n2w 1)])))`,
  CHEAT_TAC);;

(* [hprop_inj] *)
let RUNTIME_HPROP_INJ = prove
 (`!cl1 cl2. HPROP_INJ (RUNTIME) (RUNTIME) (T)`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["abort"];;

(* and the interface *)
let _ = unhide_overloads ();;
