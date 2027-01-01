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
cake_declare "CommandLine_read16bit_v" `:semanticPrimitives_v`;;

(* CommandLine_write16bit_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "CommandLine_write16bit_v" `:semanticPrimitives_v`;;

(* CommandLine_cloop_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "CommandLine_cloop_v" `:semanticPrimitives_v`;;

(* CommandLine_cline_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "CommandLine_cline_v" `:semanticPrimitives_v`;;

(* CommandLine_name_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "CommandLine_name_v" `:semanticPrimitives_v`;;

(* CommandLine_arguments_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "CommandLine_arguments_v" `:semanticPrimitives_v`;;

(* and the interface *)
let _ = unhide_overloads ();;
