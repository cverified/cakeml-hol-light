(* ======================================================== *)
(*  std_prelude: ported from HOL4's
    translator/std_preludeScript.sml
    A definition theory, with 1 definition and 6 theorems.  Needed
    by 18 files of the port.  *)
(* ======================================================== *)

(*
  Translations of various useful HOL functions and datatypes, to serve as a
  starting point for further translations.
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "lib/comparison.ml";;
needs "lib/ternaryComparisons.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "std_prelude"
  ["ast"; "evaluate"; "ml_prog"; "ml_translator"; "semanticPrimitives"];;
(* HOL4 ancestors outside the port: While *)


(* type registration *)

(* HOL4 std_preludeScript.sml:14: ML code, not ported *)

(* HOL4 std_preludeScript.sml:16-21: ML code, not ported *)

(* pair *)

(* HOL4 std_preludeScript.sml:25-28: ML code, not ported *)

(* combin *)

(* HOL4 std_preludeScript.sml:32-40: ML code, not ported *)

(* arithmetic *)

let EXP_AUX_def,EXP_AUX_ind = define_guess
  `EXP_AUX m n k = if n = 0 then k else EXP_AUX m (n - (1:num)) (m *
  (k:num))`;;

(* HOL4 std_preludeScript.sml:48-53: a theorem that HOL4 states as the value
   of an ML expression: EXP_AUX_THM *)

(* HOL4 std_preludeScript.sml:55-56: ML code, not ported *)

(* HOL4 std_preludeScript.sml:58-59: ML code, not ported *)

(* HOL4 std_preludeScript.sml:61-65: the ML values that the definitions
   below antiquote *)

(* HOL4 std_preludeScript.sml:67: ML code, not ported *)

(* HOL4 std_preludeScript.sml:69: the ML values that the definitions below
   antiquote *)

(* while, owhile and least *)

(* [local] *)
let IS_SOME_OWHILE_THM = prove
 (`!g f x. (IS_SOME (OWHILE g f x)) =
             (?n. ~(g (ITER n f x)) /\ (!m. m < n ==> g (ITER m f x)))`,
  CHEAT_TAC);;

let WHILE_ind = prove
 (`!P. (!p g x. (p x ==> P p g (g x)) ==> P p g x) ==>
        (!p g x. IS_SOME (OWHILE p g x) ==> P p g x)`,
  CHEAT_TAC);;

let OWHILE_ind = WHILE_ind;;

(* HOL4 std_preludeScript.sml:104: ML code, not ported *)

(* HOL4 std_preludeScript.sml:106-108: ML code, not ported *)

let SUC_LEMMA = prove
 (`SUC = (\x. x + 1)`,
  CHEAT_TAC);;

(* [local] *)
let LEAST_LEMMA = prove
 (`(minimal) P = WHILE (\x. ~(P x)) (\x. x + 1) 0`,
  CHEAT_TAC);;

(* HOL4 std_preludeScript.sml:122: ML code, not ported *)

(* [local] *)
let FUNPOW_LEMMA = prove
 (`!n m. ITER n (\x. x + 1) m = n + m`,
  CHEAT_TAC);;

(* HOL4 std_preludeScript.sml:130-135: a theorem that HOL4 states as the
   value of an ML expression: least_side_thm *)

(* app_list *)

(* HOL4 std_preludeScript.sml:139-141: ML code, not ported *)

(* HOL4 std_preludeScript.sml:143: ML code, not ported *)

(* HOL4 std_preludeScript.sml:145: ML code, not ported *)

(* HOL4 std_preludeScript.sml:147: ML code, not ported *)

(* ORDERING_TYPE, which another file uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let ORDERING_TYPE_def = new_specification ["ORDERING_TYPE"] (prove
 (`?(ORDERING_TYPE':ordering->semanticPrimitives_v->bool).
  (!(v:semanticPrimitives_v). ORDERING_TYPE' GREATER v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Greater") 3)) [])
  /\ (!(v:semanticPrimitives_v). ORDERING_TYPE' EQUAL v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Equal") 3)) [])
  /\ (!(v:semanticPrimitives_v). ORDERING_TYPE' LESS v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Less") 3)) [])`,
  CHEAT_TAC));;

(* OPTION_TYPE, which another file uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let OPTION_TYPE_def = new_specification ["OPTION_TYPE"] (prove
 (`?(OPTION_TYPE':('a->semanticPrimitives_v->bool)->'a
  option->semanticPrimitives_v->bool). (!(a:'a->semanticPrimitives_v->bool)
  (x_1_x2_1_:'a) (v:semanticPrimitives_v). OPTION_TYPE' a (SOME x_1_x2_1_) v
  <=> (?(v2_1:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME
  (TypeStamp (implode "Some") 2)) [v2_1] /\ a x_1_x2_1_ v2_1))
  /\ (!(a:'a->semanticPrimitives_v->bool) (v:semanticPrimitives_v).
  OPTION_TYPE' a NONE v <=> v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "None") 2)) [])`,
  CHEAT_TAC));;

(* APP_LIST_TYPE, which another file uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let APP_LIST_TYPE_def = new_specification ["APP_LIST_TYPE"] (prove
 (`?(APP_LIST_TYPE':('a->semanticPrimitives_v->bool)->'a
  app_list->semanticPrimitives_v->bool). (!(a:'a->semanticPrimitives_v->bool)
  (v:semanticPrimitives_v). APP_LIST_TYPE' a misc_Nil v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Nil") 5)) [])
  /\ (!(a:'a->semanticPrimitives_v->bool) (x_3_x2_1_:'a app_list)
  (x_2_x2_2_:'a app_list) (v:semanticPrimitives_v). APP_LIST_TYPE' a
  (misc_Append x_3_x2_1_ x_2_x2_2_) v <=> (?(v2_1:semanticPrimitives_v)
  (v2_2:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "Append") 5)) [v2_1; v2_2] /\ APP_LIST_TYPE' a x_3_x2_1_ v2_1
  /\ APP_LIST_TYPE' a x_2_x2_2_ v2_2))
  /\ (!(a:'a->semanticPrimitives_v->bool) (x_1_x1_1_:'a list)
  (v:semanticPrimitives_v). APP_LIST_TYPE' a (misc_List x_1_x1_1_) v <=>
  (?(v1_1:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "List") 5)) [v1_1] /\ LIST_TYPE a x_1_x1_1_ v1_1))`,
  CHEAT_TAC));;

(* fst_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let fst_v_def = new_specification ["fst_v"] (prove
 (`?(fst_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* snd_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let snd_v_def = new_specification ["snd_v"] (prove
 (`?(snd_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* o_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let o_1_v_def = new_specification ["o_1_v"] (prove
 (`?(o_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* exp_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let exp_1_v_def = new_specification ["exp_1_v"] (prove
 (`?(exp_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* funpow_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let funpow_v_def = new_specification ["funpow_v"] (prove
 (`?(funpow_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* i_v, which another file uses, is made by ML code of the source; its value
   is a program that the port leaves out *)
let i_v_def = new_specification ["i_v"] (prove
 (`?(i_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* SUM_TYPE, which another file uses, is made by ML code of the source; this
   is what HOL4 knows of it *)
let SUM_TYPE_def = new_specification ["SUM_TYPE"] (prove
 (`?(SUM_TYPE':('a->semanticPrimitives_v->bool)->
  ('b->semanticPrimitives_v->bool)->'a+'b->semanticPrimitives_v->bool).
  (!(a:'a->semanticPrimitives_v->bool) (b:'b->semanticPrimitives_v->bool)
  (x_2_x2_1_:'b) (v:semanticPrimitives_v). SUM_TYPE' a b (INR x_2_x2_1_) v
  <=> (?(v2_1:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME
  (TypeStamp (implode "Inr") 4)) [v2_1] /\ b x_2_x2_1_ v2_1))
  /\ (!(a:'a->semanticPrimitives_v->bool) (b:'b->semanticPrimitives_v->bool)
  (x_1_x1_1_:'a) (v:semanticPrimitives_v). SUM_TYPE' a b (INL x_1_x1_1_) v
  <=> (?(v1_1:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME
  (TypeStamp (implode "Inl") 4)) [v1_1] /\ a x_1_x1_1_ v1_1))`,
  CHEAT_TAC));;

(* and the interface *)
let _ = unhide_overloads ();;
