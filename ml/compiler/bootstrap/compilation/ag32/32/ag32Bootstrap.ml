(* ======================================================== *)
(*  ag32Bootstrap: ported from HOL4's
    compiler/bootstrap/compilation/ag32/32/ag32BootstrapScript.sml
    A definition theory, with no definitions and 1 theorem.  Needed
    by ag32BootstrapProof.ml.  *)
(* ======================================================== *)

(*
  Evaluate the final part of the 32-bit version of the compiler
  into machine code for ag32, i.e. the Silver ISA.
*)

needs "candle/standard/monadic/holKernel.ml";;
needs "compiler/backend/ag32/ag32_config.ml";;
needs "compiler/backend/backend.ml";;
needs "compiler/backend/serialiser/backend_enc_dec.ml";;
needs "compiler/bootstrap/translation/compiler32Prog.ml";;
needs "compiler/encoders/ag32/ag32_target.ml";;
needs "translator/ml_prog.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "ag32Bootstrap"
  ["compiler32Prog"];;

(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "ag32Bootstrap_code" `:word8 list`;;
cake_declare "ag32Bootstrap_data" `:((32)word)list`;;
cake_declare "ag32Bootstrap_conf" `:char list`;;

let compiler32_compiled = new_specification
  ["ag32Bootstrap_oracle"; "ag32Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile ag32_config (set_oracle ag32_backend_config oracle)
       compiler32_prog = SOME (ag32Bootstrap_code,ag32Bootstrap_data,info) /\
     prog_syntax_ok compiler32_prog /\
     ag32Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;


(* and the interface *)
let _ = unhide_overloads ();;
