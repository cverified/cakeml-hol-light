(* ======================================================== *)
(*  StringProg: ported from HOL4's
    basis/StringProgScript.sml
    A definition theory, with no definitions and 6 theorems.  Needed
    by candle_kernel_perms.ml and mlbasicsProg.ml.  *)
(* ======================================================== *)

(*
  Module about the built-in string type.
*)

needs "basis/VectorProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "lib/ternaryComparisons.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "StringProg"
  ["VectorProg"; "ml_prog"; "ml_translator"; "mlstring"];;

(* HOL4 StringProgScript.sml:10-11: ML code, not ported *)

(* HOL4 StringProgScript.sml:13: ML code, not ported *)

(* HOL4 StringProgScript.sml:15: ML code, not ported *)

(* HOL4 StringProgScript.sml:17-18: ML code, not ported *)

(* HOL4 StringProgScript.sml:20-23: the ML values that the definitions below
   antiquote *)

(* HOL4 StringProgScript.sml:25-30: the ML values that the definitions below
   antiquote *)

(* HOL4 StringProgScript.sml:32-40: the ML values that the definitions below
   antiquote *)

(* HOL4 StringProgScript.sml:42: ML code, not ported *)

(* HOL4 StringProgScript.sml:44-47: a theorem that HOL4 states as the value
   of an ML expression: extract_side_thm *)

(* HOL4 StringProgScript.sml:49-50: ML code, not ported *)

(* HOL4 StringProgScript.sml:52-53: ML code, not ported *)

(* HOL4 StringProgScript.sml:55-58: ML code, not ported *)

(* HOL4 StringProgScript.sml:60-62: ML code, not ported *)

(* translate_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let translate_aux_side_def = new_specification ["translate_aux_side"] (prove
 (`?(translate_aux_side':(char->'a)->mlstring->num->num->bool).
  !(a0:char->'a) (a1:mlstring) (a2:num) (a3:num). translate_aux_side' a0 a1
  a2 a3 <=> (!(x1_n_:num). a3 = SUC x1_n_ ==> ((T /\ a2 < strlen a1)
  /\ translate_aux_side' a0 a1 (a2 + 1) (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let translate_aux_side_thm = prove
 (`!f s n len. n + len = strlen s ==> translate_aux_side f s n len`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:70-72: a theorem that HOL4 states as the value
   of an ML expression: translate_side_thm *)

(* HOL4 StringProgScript.sml:74-76: ML code, not ported *)

(* HOL4 StringProgScript.sml:78-79: ML code, not ported *)

(* HOL4 StringProgScript.sml:81: ML code, not ported *)

(* HOL4 StringProgScript.sml:83: ML code, not ported *)

(* HOL4 StringProgScript.sml:85: ML code, not ported *)

(* HOL4 StringProgScript.sml:87: ML code, not ported *)

(* HOL4 StringProgScript.sml:89-91: ML code, not ported *)

(* tokens_alt_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let tokens_alt_aux_side_def = new_specification ["tokens_alt_aux_side"] (prove
 (`?(tokens_alt_aux_side':(char->bool)->mlstring->num->num->num->bool).
  !(a0:char->bool) (a1:mlstring) (a2:num) (a3:num) (a4:num).
  tokens_alt_aux_side' a0 a1 a2 a3 a4 <=> (a3 < a4 ==> a3 < strlen a1 /\ (a0
  (strsub a1 a3) ==> (a2 = a3 ==> T /\ tokens_alt_aux_side' a0 a1 (a2 + 1)
  (a3 + 1) a4) /\ (~(a2 = a3) ==> ((T /\ a2 + (a3 - a2) <= strlen a1)
  /\ tokens_alt_aux_side' a0 a1 (a3 + 1) (a3 + 1) a4) /\ a2 <= a3)) /\ (~(a0
  (strsub a1 a3)) ==> T /\ tokens_alt_aux_side' a0 a1 a2 (a3 + 1) a4))
  /\ (~(a3 < a4) ==> ~(a2 = a3) ==> a2 + (a3 - a2) <= strlen a1 /\ a2 <= a3)`,
  CHEAT_TAC));;

(* [local] *)
let tokens_alt_aux_side_thm = prove
 (`!f s i j k. i <= j /\ j <= k /\ k <= strlen s ==> tokens_alt_aux_side f s
  i j k`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:101-103: a theorem that HOL4 states as the
   value of an ML expression: tokens_side_thm *)

(* HOL4 StringProgScript.sml:105: ML code, not ported *)

(* HOL4 StringProgScript.sml:107-108: ML code, not ported *)

(* HOL4 StringProgScript.sml:110: ML code, not ported *)

(* HOL4 StringProgScript.sml:112-114: ML code, not ported *)

(* fields_alt_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fields_alt_aux_side_def = new_specification ["fields_alt_aux_side"] (prove
 (`?(fields_alt_aux_side':(char->bool)->mlstring->num->num->num->bool).
  !(a0:char->bool) (a1:mlstring) (a2:num) (a3:num) (a4:num).
  fields_alt_aux_side' a0 a1 a2 a3 a4 <=> (a3 < a4 ==> a3 < strlen a1 /\ (a0
  (strsub a1 a3) ==> ((T /\ a2 + (a3 - a2) <= strlen a1)
  /\ fields_alt_aux_side' a0 a1 (a3 + 1) (a3 + 1) a4) /\ a2 <= a3) /\ (~(a0
  (strsub a1 a3)) ==> T /\ fields_alt_aux_side' a0 a1 a2 (a3 + 1) a4))
  /\ (~(a3 < a4) ==> a2 + (a3 - a2) <= strlen a1 /\ a2 <= a3)`,
  CHEAT_TAC));;

(* [local] *)
let fields_alt_aux_side_thm = prove
 (`!f s i j k. i <= j /\ j <= k /\ k <= strlen s ==> fields_alt_aux_side f s
  i j k`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:124-126: a theorem that HOL4 states as the
   value of an ML expression: fields_side_thm *)

(* HOL4 StringProgScript.sml:128-129: ML code, not ported *)

(* HOL4 StringProgScript.sml:131-134: ML code, not ported *)

(* isstringthere_aux_side, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let isstringthere_aux_side_def = new_specification
  ["isstringthere_aux_side"] (prove
 (`?(isstringthere_aux_side':mlstring->mlstring->num->num->num->bool).
  !(a0:mlstring) (a1:mlstring) (a2:num) (a3:num) (a4:num).
  isstringthere_aux_side' a0 a1 a2 a3 a4 <=> (!(x1_n_:num). a4 = SUC x1_n_
  ==> (a3 < strlen a1 /\ a2 < strlen a0) /\ (strsub a0 a2 = strsub a1 a3 ==>
  (T /\ isstringthere_aux_side' a0 a1 (a2 + 1) (a3 + 1) (SUC x1_n_ - 1)) /\ 1
  <= SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let isStringThere_aux_side_thm = prove
 (`!s1 s2 s1i s2i len.
      s1i + len <= strlen s1 /\ s2i + len <= strlen s2 ==>
      isstringthere_aux_side s1 s2 s1i s2i len`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:144-146: ML code, not ported *)
(* issubstring_aux_side, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let issubstring_aux_side_def = new_specification
  ["issubstring_aux_side"] (prove
 (`?(issubstring_aux_side':mlstring->mlstring->num->num->num->bool).
  !(a0:mlstring) (a1:mlstring) (a2:num) (a3:num) (a4:num).
  issubstring_aux_side' a0 a1 a2 a3 a4 <=> (!(x1_n_:num). a4 = SUC x1_n_ ==>
  isstringthere_aux_side a0 a1 0 a3 a2 /\ (~(isStringThere_aux a0 a1 0 a3 a2)
  ==> (T /\ issubstring_aux_side' a0 a1 a2 (a3 + 1) (SUC x1_n_ - 1)) /\ 1 <=
  SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let isSubstring_aux_side_thm = prove
 (`!s1 s2 lens1 n len.
     (lens1 = strlen s1) /\ n + len + lens1 <= strlen s2 + 1 ==>
     issubstring_aux_side s1 s2 lens1 n len`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:157-162: a theorem that HOL4 states as the
   value of an ML expression: isSubstring_side_thm *)

(* HOL4 StringProgScript.sml:164-169: a theorem that HOL4 states as the
   value of an ML expression: isSuffix_thm *)

(* HOL4 StringProgScript.sml:171-176: a theorem that HOL4 states as the
   value of an ML expression: isPrefix_thm *)

(* HOL4 StringProgScript.sml:178-179: ML code, not ported *)

(* HOL4 StringProgScript.sml:181-184: ML code, not ported *)

(* HOL4 StringProgScript.sml:186-188: ML code, not ported *)

(* collate_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let StringProg_collate_aux_side_def = new_specification
  ["StringProg_collate_aux_side"] (prove
 (`?(collate_aux_side':
  (char->char->ordering)->mlstring->mlstring->ordering->num->num->bool).
  !(a0:char->char->ordering) (a1:mlstring) (a2:mlstring) (a3:ordering)
  (a4:num) (a5:num). collate_aux_side' a0 a1 a2 a3 a4 a5 <=> (!(x1_n_:num).
  a5 = SUC x1_n_ ==> (a4 < strlen a2 /\ a4 < strlen a1) /\ (a0 (strsub a1 a4)
  (strsub a2 a4) = EQUAL ==> (T /\ collate_aux_side' a0 a1 a2 a3 (a4 + 1)
  (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_) /\ (~(a0 (strsub a1 a4) (strsub a2 a4)
  = EQUAL) ==> a4 < strlen a2 /\ a4 < strlen a1))`,
  CHEAT_TAC));;

(* collate_aux_side_thm[local] *)
let StringProg_collate_aux_side_thm = prove
 (`!f s1 s2 ord n len. (n + len =
     (if strlen s1 < strlen s2 then strlen s1
     else strlen s2)) ==> StringProg_collate_aux_side f s1 s2 ord n len`,
  CHEAT_TAC);;

(* HOL4 StringProgScript.sml:199-201: a theorem that HOL4 states as the
   value of an ML expression: collate_side_thm *)

(* HOL4 StringProgScript.sml:203-208: ML code, not ported *)

(* HOL4 StringProgScript.sml:210-211: ML code, not ported *)

(* strcat_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let strcat_v_def = new_specification ["strcat_v"] (prove
 (`?(strcat_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* compare_1_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let compare_1_v_def = new_specification ["compare_1_v"] (prove
 (`?(compare_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* char_escape_seq_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let char_escape_seq_v_def = new_specification ["char_escape_seq_v"] (prove
 (`?(char_escape_seq_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* char_escaped_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let char_escaped_v_def = new_specification ["char_escaped_v"] (prove
 (`?(char_escaped_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* escape_str_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let escape_str_v_def = new_specification ["escape_str_v"] (prove
 (`?(escape_str_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
