(* ======================================================== *)
(*  CommandLineProof: ported from HOL4's
    basis/CommandLineProofScript.sml
    A proof theory, with 4 definitions and 16 theorems.  Needed by
    ag32BootstrapProof.ml, ag32_basis_ffiProof.ml, basisProg.ml,
    basis_ffi.ml, replProof.ml and x64BootstrapProof.ml.  *)
(* ======================================================== *)

(*
  Proof about the command-line module of the CakeML standard basis library.
*)

needs "basis/CommandLineProg.ml";;
needs "basis/Word8ArrayProof.ml";;
needs "basis/clFFI.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/runtimeFFI.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfLetAuto.ml";;
needs "characteristic/cfMain.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/namespace.ml";;
needs "translator/ml_translator.ml";;
needs "translator/monadic/cfMonad.ml";;
needs "translator/monadic/ml_monad_translator.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "CommandLineProof"
  ["CommandLineProg"; "Word8ArrayProof"; "cf"; "cfLetAuto"; "cfMain";
   "cfMonad"; "clFFI"; "ml_prog"; "ml_translator"];;

(* HOL4 CommandLineProofScript.sml:10: ML code, not ported *)

let wfcl_def = new_definition
  `wfcl cl <=> ALL validArg cl /\ LENGTH cl < 256 * 256 /\ ~(cl = [])`;;

let COMMANDLINE_def = new_definition
  `COMMANDLINE cl =
     IOx cl_ffi_part cl * cond (wfcl cl)`;;

(* HOL4 CommandLineProofScript.sml:21-29: ML code, not ported *)

(* HOL4 CommandLineProofScript.sml:31-33: HOL4 computes this statement *)
let COMMANDLINE_precond = prove
 (`wfcl (cl:mlstring list) ==> COMMANDLINE cl (INSERT (cfHeapsBase_FFI_part
  (clFFI_encode cl) (mk_ffi_next (clFFI_encode,decode,[(implode
  "get_arg_count",ffi_get_arg_count); (implode
  "get_arg_length",ffi_get_arg_length); (implode "get_arg",ffi_get_arg)]))
  [implode "get_arg_count"; implode "get_arg_length"; implode "get_arg"]
  (events:io_event list)) EMPTY)`,
  CHEAT_TAC);;

let COMMANDLINE_FFI_part_hprop = prove
 (`FFI_part_hprop (COMMANDLINE x)`,
  CHEAT_TAC);;

(* HOL4 CommandLineProofScript.sml:45-46: ML code, not ported *)

let CommandLine_read16bit = prove
 (`2 <= LENGTH a ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     CommandLine_read16bit_v [av]
     (W8ARRAY av a)
     (POSTv (\v. W8ARRAY av a * cond (NUM (w2n (EL 0 a) + 256 * w2n (EL 1
       a)) v)))`,
  CHEAT_TAC);;

let CommandLine_write16bit = prove
 (`NUM n nv /\ 2 <= LENGTH a ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     CommandLine_write16bit_v [av; nv]
     (W8ARRAY av a)
     (POSTv (\v. W8ARRAY av (CONS (n2w n) (CONS (n2w (n DIV 256)) (TL (TL
       a))))))`,
  CHEAT_TAC);;

(* [local] *)
let SUC_SUC_MAX2 = prove
 (`SUC (SUC (MAX 2 n - 2)) = (MAX 2 n)`,
  CHEAT_TAC);;

(* [local] *)
let two_byte_sum = prove
 (`k < 65536 ==> k MOD 256 + 256 * ((k DIV 256) MOD 256) = k`,
  CHEAT_TAC);;

(* [local] *)
let LESS_LENGTH_EXISTS = prove
 (`!xs n. n < LENGTH xs ==> (?ys y ts. xs = APPEND ys (CONS y ts) /\ LENGTH
  ys = n)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_SUC_LENGTH_MAP = prove
 (`(DROP (SUC (LENGTH ys)) (APPEND (MAP f ys) (CONS y ts))) = ts`,
  CHEAT_TAC);;

let CommandLine_cloop_spec = prove
 (`!n nv av cv a.
     LIST_TYPE STRING_TYPE (DROP n cl) cv /\
     NUM n nv /\ n <= LENGTH cl /\ LENGTH a = 2 ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       CommandLine_cloop_v [av; nv; cv]
      (COMMANDLINE cl * W8ARRAY av a)
      (POSTv (\v. cond (LIST_TYPE STRING_TYPE cl v) * COMMANDLINE cl))`,
  CHEAT_TAC);;

let CommandLine_cline_spec = prove
 (`UNIT_TYPE u uv ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     CommandLine_cline_v [uv]
    (COMMANDLINE cl)
    (POSTv (\v. cond (LIST_TYPE STRING_TYPE cl v) * COMMANDLINE cl))`,
  CHEAT_TAC);;

(* HOL4 CommandLineProofScript.sml:265-266: ML code, not ported *)

let CommandLine_name_spec = prove
 (`UNIT_TYPE u uv ==>
    app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
      list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
      CommandLine_name_v [uv]
    (COMMANDLINE cl)
    (POSTv (\namev. cond (STRING_TYPE (HD cl) namev) * COMMANDLINE cl))`,
  CHEAT_TAC);;

(* HOL4 CommandLineProofScript.sml:283-284: ML code, not ported *)

let name_def = new_definition
  `CommandLineProof_name one = (\cl. (M_success (HD cl),cl))`;;

let EvalM_name = prove
 (`ml_translator_Eval env exp (UNIT_TYPE u) /\
    (nsLookup (sem_env_v env) (Long (implode "CommandLine") (Short (implode
      "name"))) =
      SOME CommandLine_name_v) ==>
    EvalM F env st (ast_App ast_Opapp [ast_Var (Long (implode "CommandLine")
      (Short (implode "name"))); exp])
      (MONAD STRING_TYPE exc_ty (CommandLineProof_name u))
      (COMMANDLINE,(p:('ffi->(mlstring,ffi)fmap)#(mlstring
        list#(mlstring->word8 list->word8 list->ffi->(ffi
        cfHeapsBase_ffi_result) option)) list))`,
  CHEAT_TAC);;

let CommandLine_arguments_spec = prove
 (`UNIT_TYPE u uv ==>
    app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
      list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
      CommandLine_arguments_v [uv]
    (COMMANDLINE cl)
    (POSTv (\argv. cond (LIST_TYPE STRING_TYPE
       (TL cl) argv) * COMMANDLINE cl))`,
  CHEAT_TAC);;

let arguments_def = new_definition
  `arguments one = (\cl. (M_success (TL cl),cl))`;;

let EvalM_arguments = prove
 (`ml_translator_Eval env exp (UNIT_TYPE u) /\
    (nsLookup (sem_env_v env) (Long (implode "CommandLine") (Short (implode
      "arguments"))) =
       SOME CommandLine_arguments_v) ==>
    EvalM F env st (ast_App ast_Opapp [ast_Var (Long (implode "CommandLine")
      (Short (implode "arguments"))); exp])
      (MONAD (LIST_TYPE STRING_TYPE) exc_ty (arguments u))
      (COMMANDLINE,(p:('ffi->(mlstring,ffi)fmap)#(mlstring
        list#(mlstring->word8 list->word8 list->ffi->(ffi
        cfHeapsBase_ffi_result) option)) list))`,
  CHEAT_TAC);;

(* HOL4 CommandLineProofScript.sml:334-336: a proof *)

let UNIQUE_COMMANDLINE = prove
 (`!s cl1 cl2 H1 H2. VALID_HEAP s ==>
     (COMMANDLINE cl1 * H1) s /\ (COMMANDLINE cl2 * H2) s ==> cl2 = cl1`,
  CHEAT_TAC);;

(* [hprop_inj] *)
let COMMANDLINE_HPROP_INJ = prove
 (`!cl1 cl2. HPROP_INJ (COMMANDLINE cl1) (COMMANDLINE cl2) (cl2 = cl1)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
