(* ======================================================== *)
(*  MapProg: ported from HOL4's
    basis/MapProgScript.sml
    A definition theory, with 1 definition and 10 theorems.  Needed
    by 7 files of the port.  *)
(* ======================================================== *)

(*
  This module contains CakeML code implementing a functional map type
  using a self-balancing binary tree.
*)

needs "basis/ArrayProg.ml";;
needs "basis/pure/mlmap.ml";;
needs "basis/pure/mlstring.ml";;
needs "lib/balanced_map.ml";;
needs "lib/ternaryComparisons.ml";;
needs "lib/toto.ml";;
needs "misc/misc.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "MapProg"
  ["ArrayProg"; "ml_prog"; "ml_translator"];;

(* HOL4 MapProgScript.sml:11: ML code, not ported *)

(* HOL4 MapProgScript.sml:13-15: ML code, not ported *)

(* HOL4 MapProgScript.sml:17-19: ML code, not ported *)

(* HOL4 MapProgScript.sml:21: ML code, not ported *)

(* HOL4 MapProgScript.sml:23-25: ML code, not ported *)

(* Helpers *)
(* HOL4 MapProgScript.sml:28-32: ML code, not ported *)

(* deletefindmax_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let deletefindmax_side_def = new_specification
  ["MapProg_deletefindmax_side"] (prove
 (`?(deletefindmax_side':('a,'b)balanced_map->bool).
  !(a0:('a,'b)balanced_map). deletefindmax_side' a0 <=> (!(x10_v13_:num)
  (x9_v12_:'a) (x8_v11_:'b) (x7_v10_:('a,'b)balanced_map)
  (x6_v9_:('a,'b)balanced_map). (a0 = Tip ==> F) /\ (a0 = Bin x10_v13_
  x9_v12_ x8_v11_ x7_v10_ x6_v9_ ==> (!(x5_v8_:num) (x4_v7_:'a) (x3_v6_:'b)
  (x2_v5_:('a,'b)balanced_map) (x1_v4_:('a,'b)balanced_map). x6_v9_ = Bin
  x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ==> T /\ deletefindmax_side' (Bin x5_v8_
  x4_v7_ x3_v6_ x2_v5_ x1_v4_))))`,
  CHEAT_TAC));;

(* [local] *)
let deleteFindmax_side_thm = prove
 (`!m. ~(m = Tip) ==> MapProg_deletefindmax_side m`,
  CHEAT_TAC);;
(* HOL4 MapProgScript.sml:44: ML code, not ported *)

(* HOL4 MapProgScript.sml:46: ML code, not ported *)

(* deletefindmin_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let deletefindmin_side_def = new_specification
  ["MapProg_deletefindmin_side"] (prove
 (`?(deletefindmin_side':('a,'b)balanced_map->bool).
  !(a0:('a,'b)balanced_map). deletefindmin_side' a0 <=> (!(x10_v13_:num)
  (x9_v12_:'a) (x8_v11_:'b) (x7_v10_:('a,'b)balanced_map)
  (x6_v9_:('a,'b)balanced_map). (a0 = Tip ==> F) /\ (a0 = Bin x10_v13_
  x9_v12_ x8_v11_ x7_v10_ x6_v9_ ==> (!(x5_v8_:num) (x4_v7_:'a) (x3_v6_:'b)
  (x2_v5_:('a,'b)balanced_map) (x1_v4_:('a,'b)balanced_map). x7_v10_ = Bin
  x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ==> T /\ deletefindmin_side' (Bin x5_v8_
  x4_v7_ x3_v6_ x2_v5_ x1_v4_))))`,
  CHEAT_TAC));;

(* [local] *)
let deleteFindmin_side_thm = prove
 (`!m. ~(m = Tip) ==> MapProg_deletefindmin_side m`,
  CHEAT_TAC);;
(* HOL4 MapProgScript.sml:58: ML code, not ported *)

(* HOL4 MapProgScript.sml:60: ML code, not ported *)

(* glue_side, which the next block uses, is made by ML code of the source;
   this is its definition *)
let glue_side_def = new_definition
  `MapProg_glue_side (v23:('a,'b)balanced_map) (v24:('a,'b)balanced_map) <=>
  (!(v22:num) (v21:'a) (v20:'b) (v19:('a,'b)balanced_map)
  (v18:('a,'b)balanced_map). v23 = Bin v22 v21 v20 v19 v18 ==> (!(v17:num)
  (v16:'a) (v15:'b) (v14:('a,'b)balanced_map) (v13:('a,'b)balanced_map). v24
  = Bin v17 v16 v15 v14 v13 ==> (balanced_map__size (Bin v22 v21 v20 v19 v18)
  > balanced_map__size (Bin v17 v16 v15 v14 v13) ==>
  MapProg_deletefindmax_side (Bin v22 v21 v20 v19 v18))
  /\ (~(balanced_map__size (Bin v22 v21 v20 v19 v18) > balanced_map__size
  (Bin v17 v16 v15 v14 v13)) ==> MapProg_deletefindmin_side (Bin v17 v16 v15
  v14 v13))))`;;

(* [local] *)
let glue_side_thm = prove
 (`!m n. MapProg_glue_side m n`,
  CHEAT_TAC);;
(* HOL4 MapProgScript.sml:69: ML code, not ported *)

(* HOL4 MapProgScript.sml:71-90: ML code, not ported *)

(* Exported functions *)
(* HOL4 MapProgScript.sml:93-118: ML code, not ported *)

(* HOL4 MapProgScript.sml:120: ML code, not ported *)

(* HOL4 MapProgScript.sml:122: ML code, not ported *)

(* provides the Map.map name for the map type *)
(* HOL4 MapProgScript.sml:125-127: ML code, not ported *)

(* HOL4 MapProgScript.sml:129-174: ML code, not ported *)

(* HOL4 MapProgScript.sml:176: ML code, not ported *)

(* this is here so that the type name is accessible without the full name *)
(* HOL4 MapProgScript.sml:179-181: ML code, not ported *)

(* HOL4 MapProgScript.sml:183: ML code, not ported *)

(*----------------------------------------------------------------------*
   general tooling for adding mlmap support for fmaps
 *----------------------------------------------------------------------*)

(* BALANCED_MAP_TYPE, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let BALANCED_MAP_TYPE_def = new_specification ["BALANCED_MAP_TYPE"] (prove
 (`?(BALANCED_MAP_TYPE':('k->semanticPrimitives_v->bool)->
  ('w->semanticPrimitives_v->bool)->('k
  ,'w)balanced_map->semanticPrimitives_v->bool).
  (!(k:'k->semanticPrimitives_v->bool) (w:'w->semanticPrimitives_v->bool)
  (x_5_x2_1_:num) (x_4_x2_2_:'k) (x_3_x2_3_:'w)
  (x_2_x2_4_:('k,'w)balanced_map) (x_1_x2_5_:('k,'w)balanced_map)
  (v:semanticPrimitives_v). BALANCED_MAP_TYPE' k w (Bin x_5_x2_1_ x_4_x2_2_
  x_3_x2_3_ x_2_x2_4_ x_1_x2_5_) v <=> (?(v2_1:semanticPrimitives_v)
  (v2_2:semanticPrimitives_v) (v2_3:semanticPrimitives_v)
  (v2_4:semanticPrimitives_v) (v2_5:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Bin") 9)) [v2_1; v2_2;
  v2_3; v2_4; v2_5] /\ NUM x_5_x2_1_ v2_1 /\ k x_4_x2_2_ v2_2 /\ w x_3_x2_3_
  v2_3 /\ BALANCED_MAP_TYPE' k w x_2_x2_4_ v2_4 /\ BALANCED_MAP_TYPE' k w
  x_1_x2_5_ v2_5)) /\ (!(k:'k->semanticPrimitives_v->bool)
  (w:'w->semanticPrimitives_v->bool) (v:semanticPrimitives_v).
  BALANCED_MAP_TYPE' k w Tip v <=> v = semanticPrimitives_Conv (SOME
  (TypeStamp (implode "Tip") 9)) [])`,
  CHEAT_TAC));;

(* MAP_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let MAP_TYPE_def = new_specification ["MAP_TYPE"] (prove
 (`?(MAP_TYPE':('a->semanticPrimitives_v->bool)->
  ('b->semanticPrimitives_v->bool)->('a
  ,'b)mlmap_map->semanticPrimitives_v->bool).
  !(a:'a->semanticPrimitives_v->bool) (b:'b->semanticPrimitives_v->bool)
  (x_2_x1_1_:'a->'a->ordering) (x_1_x1_2_:('a,'b)balanced_map)
  (v:semanticPrimitives_v). MAP_TYPE' a b (Map x_2_x1_1_ x_1_x1_2_) v <=>
  (?(v1_1:semanticPrimitives_v) (v1_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Map") 10)) [v1_1; v1_2]
  /\ Arrow a (Arrow a ORDERING_TYPE) x_2_x1_1_ v1_1 /\ BALANCED_MAP_TYPE a b
  x_1_x1_2_ v1_2)`,
  CHEAT_TAC));;

let MapProg_FMAP_TYPE_def = new_definition
  `MapProg_FMAP_TYPE cmp a b f v =
     (?m. map_ok m /\ mlmap_to_fmap m = f /\ MAP_TYPE a b m v /\
         cmp_of m = cmp)`;;

(* [local] *)
let MAP_TYPE_empty_IMP_FMAP_TYPE = prove
 (`MAP_TYPE a b (mlmap_empty cmp) v /\ TotOrd cmp ==>
   MapProg_FMAP_TYPE cmp a b FEMPTY v`,
  CHEAT_TAC);;

(* [local] *)
let IMP_FMAP_TYPE_FLOOKUP = prove
 (`(Arrow (MAP_TYPE b a) (Arrow b (OPTION_TYPE a))) mlmap_lookup v ==>
   (Arrow (MapProg_FMAP_TYPE cmp b a) (Arrow b (OPTION_TYPE a))) FLOOKUP v`,
  CHEAT_TAC);;

(* [local] *)
let IMP_FMAP_TYPE_FUPDATE = prove
 (`(Arrow (MAP_TYPE b a) (Arrow (b:'a->semanticPrimitives_v->bool) (Arrow a
  (MAP_TYPE b a)))) mlmap_insert v ==>
   (Arrow (MapProg_FMAP_TYPE cmp b a) (Arrow b (Arrow a (MapProg_FMAP_TYPE
     cmp b a)))) fmap_update v`,
  CHEAT_TAC);;

(* [local] *)
let IMP_FMAP_TYPE_DOMSUB = prove
 (`(Arrow (MAP_TYPE b a) (Arrow (b:'a->semanticPrimitives_v->bool) (MAP_TYPE b
  a))) mlmap_delete v ==>
   (Arrow (MapProg_FMAP_TYPE cmp b a) (Arrow b (MapProg_FMAP_TYPE cmp b
     a))) (\\) v`,
  CHEAT_TAC);;

(* [local] *)
let IMP_FMAP_TYPE_FUNION = prove
 (`(Arrow (MAP_TYPE b a) (Arrow (MAP_TYPE b a) (MAP_TYPE b a))) mlmap_union v
  ==>
   (Arrow (MapProg_FMAP_TYPE cmp b a) (Arrow (MapProg_FMAP_TYPE cmp b a)
     (MapProg_FMAP_TYPE cmp b a))) FUNION v`,
  CHEAT_TAC);;

let IMP_FMAP_TYPE_ops = prove
 (`MAP_TYPE (key:'k->semanticPrimitives_v->bool)
  (a:'a->semanticPrimitives_v->bool) (mlmap_empty cmp) v /\ TotOrd cmp ==>
   MapProg_FMAP_TYPE cmp key a FEMPTY v /\
   ((Arrow (MAP_TYPE key a) (Arrow key (OPTION_TYPE a))) mlmap_lookup v1 ==>
    (Arrow (MapProg_FMAP_TYPE cmp key a) (Arrow key (OPTION_TYPE a)))
      FLOOKUP v1) /\
   ((Arrow (MAP_TYPE key a) (Arrow key (Arrow a (MAP_TYPE key a))))
     mlmap_insert v1 ==>
    (Arrow (MapProg_FMAP_TYPE cmp key a) (Arrow key (Arrow a
      (MapProg_FMAP_TYPE cmp key a)))) fmap_update v1) /\
   ((Arrow (MAP_TYPE key a) (Arrow key (MAP_TYPE key a))) mlmap_delete v1
     ==>
    (Arrow (MapProg_FMAP_TYPE cmp key a) (Arrow key (MapProg_FMAP_TYPE cmp
      key a))) (\\) v1) /\
   ((Arrow (MAP_TYPE key a) (Arrow (MAP_TYPE key a) (MAP_TYPE key a)))
     mlmap_union v1 ==>
    (Arrow (MapProg_FMAP_TYPE cmp key a) (Arrow (MapProg_FMAP_TYPE cmp key
      a) (MapProg_FMAP_TYPE cmp key a))) FUNION v1)`,
  CHEAT_TAC);;

(* lookup_1_v_0, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let lookup_1_v_0_def = new_specification ["lookup_1_v_0"] (prove
 (`?(lookup_1_v_0':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* union_1_v, which the next block uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let union_1_v_def = new_specification ["MapProg_union_1_v"] (prove
 (`?(union_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* delete_1_v_0, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let delete_1_v_0_def = new_specification ["delete_1_v_0"] (prove
 (`?(delete_1_v_0':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* insert_1_v, which the next block uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let insert_1_v_def = new_specification ["MapProg_insert_1_v"] (prove
 (`?(insert_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* HOL4 MapProgScript.sml:285-289: HOL4 computes this statement *)
let mlmap_op_v_thms = prove
 (`Arrow (MAP_TYPE (b:'b->semanticPrimitives_v->bool)
  (a:'a->semanticPrimitives_v->bool)) (Arrow b (OPTION_TYPE a)) mlmap_lookup
  lookup_1_v_0 /\ Arrow (MAP_TYPE a b) (Arrow (MAP_TYPE a b) (MAP_TYPE a b))
  mlmap_union MapProg_union_1_v /\ Arrow (MAP_TYPE a b) (Arrow a (MAP_TYPE a
  b)) mlmap_delete delete_1_v_0 /\ Arrow (MAP_TYPE a b) (Arrow a (Arrow b
  (MAP_TYPE a b))) mlmap_insert MapProg_insert_1_v`,
  CHEAT_TAC);;

(* ratio_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let ratio_refs_def = new_definition
  `MapProg_ratio_refs = []`;;

(* delta_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let delta_refs_def = new_definition
  `MapProg_delta_refs = []`;;

(* empty_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let empty_refs_def = new_definition
  `empty_refs = []`;;

(* and the interface *)
let _ = unhide_overloads ();;
