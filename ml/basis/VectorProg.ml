(* ======================================================== *)
(*  VectorProg: ported from HOL4's
    basis/VectorProgScript.sml
    A definition theory, with no definitions and 9 theorems.  Needed
    by StringProg.ml.  *)
(* ======================================================== *)

(*
  Module about the built-in 'a vector.
*)

needs "basis/ListProg.ml";;
needs "basis/pure/mlvector.ml";;
needs "lib/regexp_compiler.ml";;
needs "lib/ternaryComparisons.ml";;
needs "semantics/ast.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "VectorProg"
  ["ListProg"; "ast"; "ml_prog"; "ml_translator"; "mlvector"];;

(* HOL4 VectorProgScript.sml:11: ML code, not ported *)

(* HOL4 VectorProgScript.sml:13: ML code, not ported *)

(* HOL4 VectorProgScript.sml:15: ML code, not ported *)

(* HOL4 VectorProgScript.sml:17-18: ML code, not ported *)

(* HOL4 VectorProgScript.sml:20-22: the ML values that the definitions below
   antiquote *)

(* HOL4 VectorProgScript.sml:24-25: ML code, not ported *)

(* HOL4 VectorProgScript.sml:27-29: ML code, not ported *)

(* HOL4 VectorProgScript.sml:31-32: ML code, not ported *)

(* HOL4 VectorProgScript.sml:34-35: ML code, not ported *)

(* HOL4 VectorProgScript.sml:37-38: ML code, not ported *)

(* HOL4 VectorProgScript.sml:40-43: ML code, not ported *)

(* HOL4 VectorProgScript.sml:45-48: ML code, not ported *)

(* HOL4 VectorProgScript.sml:50-52: ML code, not ported *)

(* foldli_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let foldli_aux_side_def = new_specification ["foldli_aux_side"] (prove
 (`?(foldli_aux_side':(num->'b->'a->'a)->'a->'b
  regexp_compiler_vector->num->num->bool). !(a0:num->'b->'a->'a) (a1:'a)
  (a2:'b regexp_compiler_vector) (a3:num) (a4:num). foldli_aux_side' a0 a1 a2
  a3 a4 <=> (!(x1_n_:num). a4 = SUC x1_n_ ==> ((T /\ a3 < length a2)
  /\ foldli_aux_side' a0 (a0 a3 (regexp_compiler_sub a2 a3) a1) a2 (a3 + 1)
  (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let foldli_aux_side_thm = prove
 (`!f e vec n len. n + len = length vec ==> foldli_aux_side f e vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:60-62: a theorem that HOL4 states as the value
   of an ML expression: foldli_side_thm *)

(* HOL4 VectorProgScript.sml:64-67: ML code, not ported *)

(* HOL4 VectorProgScript.sml:69-71: ML code, not ported *)

(* foldl_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let foldl_aux_side_def = new_specification ["foldl_aux_side"] (prove
 (`?(foldl_aux_side':('a->'b->'a)->'a->'b
  regexp_compiler_vector->num->num->bool). !(a0:'a->'b->'a) (a1:'a) (a2:'b
  regexp_compiler_vector) (a3:num) (a4:num). foldl_aux_side' a0 a1 a2 a3 a4
  <=> (!(x1_n_:num). a4 = SUC x1_n_ ==> ((T /\ a3 < length a2)
  /\ foldl_aux_side' a0 (a0 a1 (regexp_compiler_sub a2 a3)) a2 (a3 + 1) (SUC
  x1_n_ - 1)) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let foldl_aux_side_thm = prove
 (`!f e vec n len. n + len = length vec ==> foldl_aux_side f e vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:79-81: a theorem that HOL4 states as the value
   of an ML expression: foldl_side_thm *)

(* HOL4 VectorProgScript.sml:83-86: ML code, not ported *)

(* HOL4 VectorProgScript.sml:88-90: ML code, not ported *)

(* foldri_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let foldri_aux_side_def = new_specification ["foldri_aux_side"] (prove
 (`?(foldri_aux_side':(num->'b->'a->'a)->'a->'b
  regexp_compiler_vector->num->bool). !(a0:num->'b->'a->'a) (a1:'a) (a2:'b
  regexp_compiler_vector) (a3:num). foldri_aux_side' a0 a1 a2 a3 <=>
  (!(x1_n_:num). a3 = SUC x1_n_ ==> ((T /\ SUC x1_n_ < 1 + length a2 /\ 0 <
  length a2) /\ foldri_aux_side' a0 (a0 (SUC x1_n_ - 1) (regexp_compiler_sub
  a2 (SUC x1_n_ - 1)) a1) a2 (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let foldri_aux_side_thm = prove
 (`!f e vec len. len <= length vec ==> foldri_aux_side f e vec len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:98-100: a theorem that HOL4 states as the value
   of an ML expression: foldri_side_thm *)

(* HOL4 VectorProgScript.sml:102-105: ML code, not ported *)

(* HOL4 VectorProgScript.sml:107-109: ML code, not ported *)

(* foldr_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let foldr_aux_side_def = new_specification ["foldr_aux_side"] (prove
 (`?(foldr_aux_side':('b->'a->'a)->'a->'b regexp_compiler_vector->num->bool).
  !(a0:'b->'a->'a) (a1:'a) (a2:'b regexp_compiler_vector) (a3:num).
  foldr_aux_side' a0 a1 a2 a3 <=> (!(x1_n_:num). a3 = SUC x1_n_ ==> ((T
  /\ SUC x1_n_ < 1 + length a2 /\ 0 < length a2) /\ foldr_aux_side' a0 (a0
  (regexp_compiler_sub a2 (SUC x1_n_ - 1)) a1) a2 (SUC x1_n_ - 1)) /\ 1 <=
  SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let foldr_aux_side_thm = prove
 (`!f e vec len. len <= length vec ==> foldr_aux_side f e vec len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:117-119: a theorem that HOL4 states as the
   value of an ML expression: foldr_side_thm *)

(* HOL4 VectorProgScript.sml:121-124: ML code, not ported *)

(* HOL4 VectorProgScript.sml:126-128: ML code, not ported *)

(* findi_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let findi_aux_side_def = new_specification ["findi_aux_side"] (prove
 (`?(findi_aux_side':(num->'a->bool)->'a
  regexp_compiler_vector->num->num->bool). !(a0:num->'a->bool) (a1:'a
  regexp_compiler_vector) (a2:num) (a3:num). findi_aux_side' a0 a1 a2 a3 <=>
  (!(x1_n_:num). a3 = SUC x1_n_ ==> a2 < length a1 /\ (a0 a2
  (regexp_compiler_sub a1 a2) ==> a2 < length a1) /\ (~(a0 a2
  (regexp_compiler_sub a1 a2)) ==> (T /\ findi_aux_side' a0 a1 (a2 + 1) (SUC
  x1_n_ - 1)) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let findi_aux_side_thm = prove
 (`!f vec n len. n + len = length vec ==> findi_aux_side f vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:136-138: a theorem that HOL4 states as the
   value of an ML expression: findi_side_thm *)

(* HOL4 VectorProgScript.sml:140-143: ML code, not ported *)

(* HOL4 VectorProgScript.sml:145-147: ML code, not ported *)

(* find_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let find_aux_side_def = new_specification ["find_aux_side"] (prove
 (`?(find_aux_side':('a->bool)->'a regexp_compiler_vector->num->num->bool).
  !(a0:'a->bool) (a1:'a regexp_compiler_vector) (a2:num) (a3:num).
  find_aux_side' a0 a1 a2 a3 <=> (!(x1_n_:num). a3 = SUC x1_n_ ==> a2 <
  length a1 /\ (a0 (regexp_compiler_sub a1 a2) ==> a2 < length a1) /\ (~(a0
  (regexp_compiler_sub a1 a2)) ==> (T /\ find_aux_side' a0 a1 (a2 + 1) (SUC
  x1_n_ - 1)) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let find_aux_side_thm = prove
 (`!f vec n len. n + len = length vec ==> find_aux_side f vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:155-157: a theorem that HOL4 states as the
   value of an ML expression: find_side_thm *)

(* HOL4 VectorProgScript.sml:159-162: ML code, not ported *)

(* HOL4 VectorProgScript.sml:164-166: ML code, not ported *)

(* exists_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let exists_aux_side_def = new_specification ["exists_aux_side"] (prove
 (`?(exists_aux_side':('a->bool)->'a regexp_compiler_vector->num->num->bool).
  !(a0:'a->bool) (a1:'a regexp_compiler_vector) (a2:num) (a3:num).
  exists_aux_side' a0 a1 a2 a3 <=> (!(x1_n_:num). a3 = SUC x1_n_ ==> a2 <
  length a1 /\ (~(a0 (regexp_compiler_sub a1 a2)) ==> (T /\ exists_aux_side'
  a0 a1 (a2 + 1) (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let exists_aux_side_thm = prove
 (`!f vec n len. n + len = length vec ==> exists_aux_side f vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:174-176: a theorem that HOL4 states as the
   value of an ML expression: exists_side_thm *)

(* HOL4 VectorProgScript.sml:178-181: ML code, not ported *)

(* HOL4 VectorProgScript.sml:183-185: ML code, not ported *)

(* all_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let all_aux_side_def = new_specification ["all_aux_side"] (prove
 (`?(all_aux_side':('a->bool)->'a regexp_compiler_vector->num->num->bool).
  !(a0:'a->bool) (a1:'a regexp_compiler_vector) (a2:num) (a3:num).
  all_aux_side' a0 a1 a2 a3 <=> (!(x1_n_:num). a3 = SUC x1_n_ ==> a2 < length
  a1 /\ (a0 (regexp_compiler_sub a1 a2) ==> (T /\ all_aux_side' a0 a1 (a2 +
  1) (SUC x1_n_ - 1)) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

(* [local] *)
let all_aux_side_thm = prove
 (`!f vec n len. n + len = length vec ==> all_aux_side f vec n len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:193-195: a theorem that HOL4 states as the
   value of an ML expression: all_side_thm *)

(* HOL4 VectorProgScript.sml:197-200: ML code, not ported *)

(* HOL4 VectorProgScript.sml:202-204: ML code, not ported *)

(* collate_aux_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let collate_aux_side_def = new_specification
  ["VectorProg_collate_aux_side"] (prove
 (`?(collate_aux_side':('a->'b->ordering)->'a regexp_compiler_vector->'b
  regexp_compiler_vector->num->ordering->num->bool). !(a0:'a->'b->ordering)
  (a1:'a regexp_compiler_vector) (a2:'b regexp_compiler_vector) (a3:num)
  (a4:ordering) (a5:num). collate_aux_side' a0 a1 a2 a3 a4 a5 <=>
  (!(x1_n_:num). a5 = SUC x1_n_ ==> (a3 < length a2 /\ a3 < length a1) /\ (a0
  (regexp_compiler_sub a1 a3) (regexp_compiler_sub a2 a3) = EQUAL ==> (T
  /\ collate_aux_side' a0 a1 a2 (a3 + 1) a4 (SUC x1_n_ - 1)) /\ 1 <= SUC
  x1_n_) /\ (~(a0 (regexp_compiler_sub a1 a3) (regexp_compiler_sub a2 a3) =
  EQUAL) ==> a3 < length a2 /\ a3 < length a1))`,
  CHEAT_TAC));;

(* [local] *)
let collate_aux_side_thm = prove
 (`!f vec1 vec2 n ord len. n + len =
     (if length vec1 < length vec2 then length vec1
     else length vec2) ==>
         VectorProg_collate_aux_side f vec1 vec2 n ord len`,
  CHEAT_TAC);;

(* HOL4 VectorProgScript.sml:216-218: a theorem that HOL4 states as the
   value of an ML expression: collate_side_thm *)

(* HOL4 VectorProgScript.sml:220-221: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
