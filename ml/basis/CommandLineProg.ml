(* ======================================================== *)
(*  CommandLineProg: ported from HOL4's
    basis/CommandLineProgScript.sml
    A definition theory, with no definitions and no theorems.
    Needed by CommandLineProof.ml, DoubleProg.ml, TextIOProg.ml and
    repl_init.ml.  *)
(* ======================================================== *)

(*
  A module about command-line arguments for the CakeML standard basis
  library.
*)

needs "basis/HashtableProg.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "CommandLineProg"
  ["HashtableProg"; "ml_prog"; "ml_translator"];;

(* HOL4 CommandLineProgScript.sml:11: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:15: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:17: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:19-25: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:27-31: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:33-46: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:48: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:50-58: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:60-62: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:64-66: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:68: ML code, not ported *)

(* HOL4 CommandLineProgScript.sml:70: ML code, not ported *)

(* CommandLine_read16bit_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let CommandLine_read16bit_v_def = new_specification
  ["CommandLine_read16bit_v"] (prove
 (`?(CommandLine_read16bit_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* CommandLine_write16bit_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let CommandLine_write16bit_v_def = new_specification
  ["CommandLine_write16bit_v"] (prove
 (`?(CommandLine_write16bit_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* CommandLine_cloop_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let CommandLine_cloop_v_def = new_specification ["CommandLine_cloop_v"] (prove
 (`?(CommandLine_cloop_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* CommandLine_cline_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let CommandLine_cline_v_def = new_specification ["CommandLine_cline_v"] (prove
 (`?(CommandLine_cline_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* CommandLine_name_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let CommandLine_name_v_def = new_specification ["CommandLine_name_v"] (prove
 (`?(CommandLine_name_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* CommandLine_arguments_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let CommandLine_arguments_v_def = new_specification
  ["CommandLine_arguments_v"] (prove
 (`?(CommandLine_arguments_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
