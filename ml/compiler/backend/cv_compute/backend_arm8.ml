(* ======================================================== *)
(*  backend_arm8: ported from HOL4's
    compiler/backend/cv_compute/backend_arm8Script.sml
    A definition theory, with no definitions and no theorems.
    Needed by backend_arm8_cv.ml.  *)
(* ======================================================== *)

(*
  Define arm8 specialised backend functions.
*)

(* this file needs nothing of the port *)

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "backend_arm8"
  ["asmProps"; "asmSem"; "backend_asm"];;
(* HOL4 ancestors outside the port: arm8_target *)


(* HOL4 backend_arm8Script.sml:11: ML code, not ported *)

(* fp_reg_ok_arm8, which another file uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fp_reg_ok_arm8_def = new_specification ["fp_reg_ok_arm8"] (prove
 (`?(fp_reg_ok_arm8':num->bool). !(d:num). ~(fp_reg_ok_arm8' d)`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
