(* ======================================================== *)
(*  basisProg: ported from HOL4's
    basis/basisProgScript.sml
    A definition theory, with 1 definition and 5 theorems.  Needed
    by candle_prover_semantics.ml, compiler.ml and
    ml_hol_kernel_funsProg.ml.  *)
(* ======================================================== *)

(*
  Contains the code for the entire CakeML basis library in basis_def.
*)

needs "basis/CommandLineProof.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/RuntimeProof.ml";;
needs "basis/SexpProg.ml";;
needs "basis/TextIOProof.ml";;
needs "basis/pure/mlprettyprinter.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "lib/set_sep.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "basisProg"
  ["CommandLineProof"; "PrettyPrinterProg"; "RuntimeProof"; "SexpProg";
   "TextIOProof"; "cf"; "ml_prog"; "ml_translator"; "std_prelude"];;

(* HOL4 basisProgScript.sml:11: ML code, not ported *)

(* HOL4 basisProgScript.sml:13-25: the ML values that the definitions below
   antiquote *)

(* HOL4 basisProgScript.sml:27: ML code, not ported *)

(* HOL4 basisProgScript.sml:29-35: ML code, not ported *)

(* HOL4 basisProgScript.sml:37-43: ML code, not ported *)

(* HOL4 basisProgScript.sml:45: ML code, not ported *)

(* HOL4 basisProgScript.sml:47-49: ML code, not ported *)

(* HOL4 basisProgScript.sml:51: ML code, not ported *)

(* [local] *)
let print_app_list_aux_spec = prove
 (`!ls lv out. APP_LIST_TYPE STRING_TYPE ls lv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     print_app_list_aux_v [lv]
     (STDIO fs) (POSTv (\v. cond (UNIT_TYPE one v) * STDIO ((add_stdo 1
       "stdout") fs (mlstring_concat (append ls)))))`,
  CHEAT_TAC);;

let print_app_list_spec = prove
 (`!ls lv out. APP_LIST_TYPE STRING_TYPE ls lv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     print_app_list_v [lv]
     (STDIO fs) (POSTv (\v. cond (UNIT_TYPE one v) * STDIO ((add_stdo 1
       "stdout") fs (mlstring_concat (append ls)))))`,
  CHEAT_TAC);;

(* HOL4 basisProgScript.sml:96-98: ML code, not ported *)

cake_declare "print_int_v" `:semanticPrimitives_v`;;

let print_int_spec = prove
 (`INT i iv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     (print_int_v) [iv]
     (STDIO fs) (POSTv (\v. cond (UNIT_TYPE one v) * STDIO ((add_stdo 1
       "stdout") fs (mlint_toString i))))`,
  CHEAT_TAC);;

(* HOL4 basisProgScript.sml:111-113: ML code, not ported *)

cake_declare "print_pp_v" `:semanticPrimitives_v`;;

let print_pp_spec = prove
 (`!pp lv out. PP_DATA_TYPE pp lv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     (print_pp_v) [lv]
     (STDIO fs) (POSTv (\v. cond (UNIT_TYPE one v) * STDIO ((add_stdo 1
       "stdout") fs (mlstring_concat (append (pp_contents pp))))))`,
  CHEAT_TAC);;

(* HOL4 basisProgScript.sml:127: ML code, not ported *)

(* HOL4 basisProgScript.sml:129: ML code, not ported *)

let basis_def = assume_definition
  "declared (no value)"
  `basis = (basis_prog:dec list)`;;

(* HOL4 basisProgScript.sml:135-137: a theorem that HOL4 states as the value
   of an ML expression: basis_Decls_thm *)

(* and the interface *)
let _ = unhide_overloads ();;
