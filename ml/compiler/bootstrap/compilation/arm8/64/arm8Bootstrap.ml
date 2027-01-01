(* ======================================================== *)
(*  arm8Bootstrap: ported from HOL4's
    compiler/bootstrap/compilation/arm8/64/arm8BootstrapScript.sml
    A definition theory, with no definitions and 1 theorem.  Needed
    by arm8BootstrapProof.ml.  *)
(* ======================================================== *)

(*
  Evaluation of the 64-bit version of the compiler into arm8 machine code.
*)

needs "candle/standard/monadic/holKernel.ml";;
needs "compiler/backend/arm8/arm8_config.ml";;
needs "compiler/backend/backend.ml";;
needs "compiler/backend/serialiser/backend_enc_dec.ml";;
needs "compiler/bootstrap/translation/compiler64Prog.ml";;
needs "compiler/encoders/arm8/arm8_target.ml";;
needs "translator/ml_prog.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "arm8Bootstrap"
  ["compiler64Prog"];;

(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "arm8Bootstrap_code" `:word8 list`;;
cake_declare "arm8Bootstrap_data" `:((64)word)list`;;
cake_declare "arm8Bootstrap_conf" `:char list`;;

let compiler64_compiled = new_specification
  ["arm8Bootstrap_oracle"; "arm8Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile arm8_config (set_oracle arm8_backend_config oracle)
       compiler64_prog = SOME (arm8Bootstrap_code,arm8Bootstrap_data,info) /\
     prog_syntax_ok compiler64_prog /\
     arm8Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;


(* and the interface *)
let _ = unhide_overloads ();;
