(* ======================================================== *)
(*  x64_32Bootstrap: ported from HOL4's
    compiler/bootstrap/compilation/x64/32/x64_32BootstrapScript.sml
    A definition theory, with no definitions and 1 theorem.  Needed
    by x64_32BootstrapProof.ml.  *)
(* ======================================================== *)

(*
  Evaluation of the 32-bit version of the compiler into x64 machine code.
*)

needs "candle/standard/monadic/holKernel.ml";;
needs "compiler/backend/backend.ml";;
needs "compiler/backend/serialiser/backend_enc_dec.ml";;
needs "compiler/backend/x64/x64_config.ml";;
needs "compiler/bootstrap/translation/compiler32Prog.ml";;
needs "compiler/encoders/x64/x64_target.ml";;
needs "translator/ml_prog.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "x64_32Bootstrap"
  ["compiler32Prog"];;

(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "x64_32Bootstrap_code" `:word8 list`;;
cake_declare "x64_32Bootstrap_data" `:((64)word)list`;;
cake_declare "x64_32Bootstrap_conf" `:char list`;;

let compiler32_compiled = new_specification
  ["x64_32Bootstrap_oracle"; "x64_32Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile x64_config (set_oracle x64_backend_config oracle)
       compiler32_prog = SOME
         (x64_32Bootstrap_code,x64_32Bootstrap_data,info) /\
     prog_syntax_ok compiler32_prog /\
     x64_32Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;


(* and the interface *)
let _ = unhide_overloads ();;
