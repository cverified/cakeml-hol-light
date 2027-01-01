(* ======================================================== *)
(*  IntProg: ported from HOL4's
    basis/IntProgScript.sml
    A definition theory, with no definitions and 9 theorems.  Needed
    by 9 files of the port.  *)
(* ======================================================== *)

(*
  Module about the built-in integer type. Note that CakeML uses
  arbitrary precision integers (the mathematical integers).
*)

needs "basis/mlbasicsProg.ml";;
needs "basis/pure/mlint.ml";;
needs "basis/pure/mlstring.ml";;
needs "lib/ternaryComparisons.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "IntProg"
  ["ml_prog"; "ml_translator"; "mlbasicsProg"; "mlint"];;
(* HOL4 ancestors outside the port: gcd *)

(* HOL4 IntProgScript.sml:11: ML code, not ported *)

(* HOL4 IntProgScript.sml:13: ML code, not ported *)

(* HOL4 IntProgScript.sml:15-16: ML code, not ported *)

(* HOL4 IntProgScript.sml:18-27: the ML values that the definitions below
   antiquote *)

(* HOL4 IntProgScript.sml:29: ML code, not ported *)

(* HOL4 IntProgScript.sml:31-32: ML code, not ported *)

(* HOL4 IntProgScript.sml:34: ML code, not ported *)

(* tochar_side, which the next block uses, is made by ML code of the source;
   this is its definition *)
let tochar_side_def = new_definition
  `tochar_side (v1:num) <=> ~(v1 < 10) ==> v1 + 65 < 266`;;

(* [local] *)
let tochar_side_dec = prove
 (`i < 10 ==> tochar_side i`,
  CHEAT_TAC);;

(* num_to_chars_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let num_to_chars_side_def = new_specification ["num_to_chars_side"] (prove
 (`?(num_to_chars_side':num->num->num->char list->bool). !(a0:num) (a1:num)
  (a2:num) (a3:char list). num_to_chars_side' a0 a1 a2 a3 <=> (a1 = 0 ==> (T
  /\ num_to_chars_side' (a0 DIV 100000000) exp_for_dec_enc (a0 MOD 100000000
  + a2) a3) /\ T) /\ (!(x1_n_:num). a1 = SUC x1_n_ ==> (a2 < 10 /\ a0 = 0 ==>
  tochar_side a2) /\ (~(a2 < 10 /\ a0 = 0) ==> (((T /\ num_to_chars_side' a0
  (SUC x1_n_ - 1) (a2 DIV 10) (CONS (toChar (a2 MOD 10)) a3)) /\ 1 <= SUC
  x1_n_) /\ T) /\ tochar_side (a2 MOD 10)))`,
  CHEAT_TAC));;

(* [local] *)
let num_to_chars_side = prove
 (`!i j k acc. num_to_chars_side i j k acc`,
  CHEAT_TAC);;
(* HOL4 IntProgScript.sml:50: ML code, not ported *)

(* HOL4 IntProgScript.sml:52: ML code, not ported *)

(* HOL4 IntProgScript.sml:54: ML code, not ported *)

(* HOL4 IntProgScript.sml:56-57: ML code, not ported *)

(* HOL4 IntProgScript.sml:59-67: a theorem that HOL4 states as the value of
   an ML expression: Eval_NUM_toString *)

(* HOL4 IntProgScript.sml:69: ML code, not ported *)

(* HOL4 IntProgScript.sml:71: ML code, not ported *)

(* HOL4 IntProgScript.sml:73-75: the ML values that the definitions below
   antiquote *)

(* HOL4 IntProgScript.sml:77-78: ML code, not ported *)

(* HOL4 IntProgScript.sml:80: ML code, not ported *)
(* HOL4 IntProgScript.sml:81-84: HOL4 computes this statement *)
let fromChars_unsafe_ind = prove
 (`!(P:num->mlstring->bool). (!(str:mlstring). P 0 str) /\ (!(v2:num)
  (str:mlstring). (!(n':num). ~(SUC v2 <= 8) /\ n' = SUC v2 - 8 ==> P n' str)
  ==> P (SUC v2) str) ==> (!(v:num) (v1:mlstring). P v v1)`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:86: ML code, not ported *)

(* HOL4 IntProgScript.sml:88-90: ML code, not ported *)

(* fromchars_range_unsafe_side, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let fromchars_range_unsafe_side_def = new_specification
  ["fromchars_range_unsafe_side"] (prove
 (`?(fromchars_range_unsafe_side':num->num->mlstring->bool). !(a0:num)
  (a1:num) (a2:mlstring). fromchars_range_unsafe_side' a0 a1 a2 <=>
  (!(x1_n_:num). a1 = SUC x1_n_ ==> ((T /\ a0 + (SUC x1_n_ - 1) < strlen a2)
  /\ fromchars_range_unsafe_side' a0 (SUC x1_n_ - 1) a2) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* fromchars_unsafe_side, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let fromchars_unsafe_side_def = new_specification
  ["fromchars_unsafe_side"] (prove
 (`?(fromchars_unsafe_side':num->mlstring->bool). !(a0:num) (a1:mlstring).
  fromchars_unsafe_side' a0 a1 <=> (!(x1_n_:num). a0 = SUC x1_n_ ==> 1 <= SUC
  x1_n_ /\ (SUC x1_n_ - 1 + 1 <= 8 ==> fromchars_range_unsafe_side 0 (SUC
  x1_n_ - 1 + 1) a1 /\ 1 <= SUC x1_n_) /\ (~(SUC x1_n_ - 1 + 1 <= 8) ==> (((T
  /\ fromchars_range_unsafe_side ((SUC x1_n_ - 1 + 1) - 8) 8 a1)
  /\ fromchars_unsafe_side' ((SUC x1_n_ - 1 + 1) - 8) a1) /\ 8 <= SUC x1_n_ -
  1 + 1) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

let fromchars_unsafe_side_thm = prove
 (`!n s. n <= LENGTH s ==> fromchars_unsafe_side n (implode s)`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:99-106: a theorem that HOL4 states as the value of
   an ML expression: fromString_unsafe_side *)

let fromChar_thm = prove
 (`fromChar char =
     let vc = ORD char in
     if 48 <= vc /\ vc <= 57 then
       SOME (vc - 48) else NONE`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:117-118: ML code, not ported *)

(* HOL4 IntProgScript.sml:120-123: HOL4 computes this statement *)
let fromChars_ind = prove
 (`!(P:num->mlstring->bool). (!(str:mlstring). P 0 str) /\ (!(v2:num)
  (str:mlstring). (!(n':num). ~(SUC v2 <= 8) /\ n' = SUC v2 - 8 ==> P n' str)
  ==> P (SUC v2) str) ==> (!(v:num) (v1:mlstring). P v v1)`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:125: ML code, not ported *)

(* HOL4 IntProgScript.sml:127-131: ML code, not ported *)

(* fromchars_range_side, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let fromchars_range_side_def = new_specification
  ["fromchars_range_side"] (prove
 (`?(fromchars_range_side':num->num->mlstring->bool). !(a0:num) (a1:num)
  (a2:mlstring). fromchars_range_side' a0 a1 a2 <=> (!(x1_n_:num). a1 = SUC
  x1_n_ ==> ((T /\ a0 + (SUC x1_n_ - 1) < strlen a2 /\ 1 <= SUC x1_n_)
  /\ fromchars_range_side' a0 (SUC x1_n_ - 1) a2) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* fromchars_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fromchars_side_def = new_specification ["fromchars_side"] (prove
 (`?(fromchars_side':num->mlstring->bool). !(a0:num) (a1:mlstring).
  fromchars_side' a0 a1 <=> (!(x1_n_:num). a0 = SUC x1_n_ ==> 1 <= SUC x1_n_
  /\ (SUC x1_n_ - 1 + 1 <= 8 ==> fromchars_range_side 0 (SUC x1_n_ - 1 + 1)
  a1 /\ 1 <= SUC x1_n_) /\ (~(SUC x1_n_ - 1 + 1 <= 8) ==> (((T
  /\ fromchars_range_side ((SUC x1_n_ - 1 + 1) - 8) 8 a1) /\ fromchars_side'
  ((SUC x1_n_ - 1 + 1) - 8) a1) /\ 8 <= SUC x1_n_ - 1 + 1) /\ 1 <= SUC
  x1_n_))`,
  CHEAT_TAC));;

let fromchars_side_thm = prove
 (`!n s. n <= LENGTH s ==> fromchars_side n (implode s)`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:140-147: a theorem that HOL4 states as the value
   of an ML expression: fromString_side *)

(* HOL4 IntProgScript.sml:149-150: ML code, not ported *)

(* GCD *)

(* HOL4 IntProgScript.sml:154: ML code, not ported *)

(* HOL4 IntProgScript.sml:156: ML code, not ported *)

(* HOL4 IntProgScript.sml:158: ML code, not ported *)

(* HOL4 IntProgScript.sml:160-161: ML code, not ported *)

(* int_gcd_v, which the next block uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let int_gcd_v_def = new_specification ["int_gcd_v"] (prove
 (`?(int_gcd_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let gcd_v_thm = prove
 (`(Arrow NUM (Arrow NUM NUM)) (\x y. gcd(x,y)) int_gcd_v`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:178: ML code, not ported *)

(* compare *)

(* HOL4 IntProgScript.sml:182-183: ML code, not ported *)

(* int_cmp_v, which the next block uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let int_cmp_v_def = new_specification ["int_cmp_v"] (prove
 (`?(int_cmp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* HOL4 IntProgScript.sml:185-198: this statement as HOL4 prints it *)
let num_cmp_v_thm = prove
 (`Arrow NUM (Arrow NUM ORDERING_TYPE) num_compare int_cmp_v`,
  CHEAT_TAC);;

(* HOL4 IntProgScript.sml:200: ML code, not ported *)

(* HOL4 IntProgScript.sml:202: ML code, not ported *)

(* HOL4 IntProgScript.sml:204: ML code, not ported *)

(* exp_for_dec_enc_refs, which another file uses, is made by ML code of the
   source; this is its definition *)
let exp_for_dec_enc_refs_def = new_definition
  `exp_for_dec_enc_refs = []`;;

(* padlen_dec_refs, which another file uses, is made by ML code of the
   source; this is its definition *)
let padlen_dec_refs_def = new_definition
  `padlen_dec_refs = []`;;

(* maxsmall_dec_refs, which another file uses, is made by ML code of the
   source; this is its definition *)
let maxsmall_dec_refs_def = new_definition
  `maxsmall_dec_refs = []`;;

(* exp_for_dec_enc_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let exp_for_dec_enc_v_def = new_specification ["exp_for_dec_enc_v"] (prove
 (`?(exp_for_dec_enc_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* tochar_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let tochar_v_def = new_specification ["tochar_v"] (prove
 (`?(tochar_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* num_to_chars_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let num_to_chars_v_def = new_specification ["num_to_chars_v"] (prove
 (`?(num_to_chars_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* int_to_string_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let int_to_string_v_def = new_specification ["int_to_string_v"] (prove
 (`?(int_to_string_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* tostring_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let tostring_v_def = new_specification ["IntProg_tostring_v"] (prove
 (`?(tostring_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
