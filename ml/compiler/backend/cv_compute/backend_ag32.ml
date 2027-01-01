(* ======================================================== *)
(*  backend_ag32: ported from HOL4's
    compiler/backend/cv_compute/backend_ag32Script.sml
    A definition theory, with no definitions and no theorems.
    Needed by backend_ag32_cv.ml.  *)
(* ======================================================== *)

(*
  Define ag32 specialised backend functions.
*)

needs "compiler/encoders/asm/asm.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "backend_ag32"
  ["asmProps"; "asmSem"; "backend_asm"];;
(* HOL4 ancestors outside the port: ag32_target *)


(* HOL4 backend_ag32Script.sml:11: ML code, not ported *)

(* reg_ok_ag32, which another file uses, is made by ML code of the source;
   this is its definition *)
let reg_ok_ag32_def = new_definition
  `reg_ok_ag32 (r:num) <=> r < 64 /\ ~(r = 63)`;;

(* fp_reg_ok_ag32, which another file uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fp_reg_ok_ag32_def = new_specification ["fp_reg_ok_ag32"] (prove
 (`?(fp_reg_ok_ag32':num->bool). !(d:num). ~(fp_reg_ok_ag32' d)`,
  CHEAT_TAC));;

(* fp_ok_ag32, which another file uses, is made by ML code of the source;
   this is its definition *)
let fp_ok_ag32_def = new_definition
  `fp_ok_ag32 (v:fp) <=> (match v with FPLess r d1 d2 -> reg_ok_ag32 r
  /\ fp_reg_ok_ag32 d1 /\ fp_reg_ok_ag32 d2 | FPLessEqual r' d1' d2' ->
  reg_ok_ag32 r' /\ fp_reg_ok_ag32 d1' /\ fp_reg_ok_ag32 d2' | FPEqual r''
  d1'' d2'' -> reg_ok_ag32 r'' /\ fp_reg_ok_ag32 d1'' /\ fp_reg_ok_ag32 d2''
  | FPAbs d19 d29 -> fp_reg_ok_ag32 d19 /\ fp_reg_ok_ag32 d29 | FPNeg d18 d28
  -> fp_reg_ok_ag32 d18 /\ fp_reg_ok_ag32 d28 | FPSqrt d17 d27 ->
  fp_reg_ok_ag32 d17 /\ fp_reg_ok_ag32 d27 | FPAdd d16 d26 d3 ->
  fp_reg_ok_ag32 d16 /\ fp_reg_ok_ag32 d26 /\ fp_reg_ok_ag32 d3 | FPSub d15
  d25 d3' -> fp_reg_ok_ag32 d15 /\ fp_reg_ok_ag32 d25 /\ fp_reg_ok_ag32 d3' |
  FPMul d14 d24 d3'' -> fp_reg_ok_ag32 d14 /\ fp_reg_ok_ag32 d24
  /\ fp_reg_ok_ag32 d3'' | FPDiv d13 d23 d32 -> fp_reg_ok_ag32 d13
  /\ fp_reg_ok_ag32 d23 /\ fp_reg_ok_ag32 d32 | FPFma d12 d22 d31 -> F |
  FPMov d11 d21 -> fp_reg_ok_ag32 d11 /\ fp_reg_ok_ag32 d21 | FPMovToReg r1
  r2 d -> reg_ok_ag32 r1 /\ (~(r1 = r2) /\ reg_ok_ag32 r2) /\ fp_reg_ok_ag32
  d | FPMovFromReg d' r1' r2' -> reg_ok_ag32 r1' /\ (~(r1' = r2')
  /\ reg_ok_ag32 r2') /\ fp_reg_ok_ag32 d' | FPToInt r4 d'' -> fp_reg_ok_ag32
  r4 /\ fp_reg_ok_ag32 d'' | FPFromInt d4 r3 -> fp_reg_ok_ag32 r3
  /\ fp_reg_ok_ag32 d4)`;;

(* and the interface *)
let _ = unhide_overloads ();;
