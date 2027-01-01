(* ======================================================== *)
(*  SetProg: ported from HOL4's
    basis/SetProgScript.sml
    A definition theory, with no definitions and 3 theorems.  Needed
    by 7 files of the port.  *)
(* ======================================================== *)

(*
  This module contains CakeML code implementing a functional set type
  using a self-balancing binary tree.
*)

needs "basis/MapProg.ml";;
needs "basis/pure/mlset.ml";;
needs "lib/balanced_map.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "SetProg"
  ["MapProg"; "ml_prog"; "ml_translator"; "mlset"];;

(* HOL4 SetProgScript.sml:11: ML code, not ported *)

(* HOL4 SetProgScript.sml:13: ML code, not ported *)

(* HOL4 SetProgScript.sml:15-17: ML code, not ported *)

(* HOL4 SetProgScript.sml:19-21: ML code, not ported *)

(* Helpers *)

(* HOL4 SetProgScript.sml:25-30: ML code, not ported *)

(* deletefindmax_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let SetProg_deletefindmax_side_def = new_specification
  ["SetProg_deletefindmax_side"] (prove
 (`?(deletefindmax_side':('a,'b)balanced_map->bool).
  !(a0:('a,'b)balanced_map). deletefindmax_side' a0 <=> (!(x10_v13_:num)
  (x9_v12_:'a) (x8_v11_:'b) (x7_v10_:('a,'b)balanced_map)
  (x6_v9_:('a,'b)balanced_map). (a0 = Tip ==> F) /\ (a0 = Bin x10_v13_
  x9_v12_ x8_v11_ x7_v10_ x6_v9_ ==> (!(x5_v8_:num) (x4_v7_:'a) (x3_v6_:'b)
  (x2_v5_:('a,'b)balanced_map) (x1_v4_:('a,'b)balanced_map). x6_v9_ = Bin
  x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ==> T /\ deletefindmax_side' (Bin x5_v8_
  x4_v7_ x3_v6_ x2_v5_ x1_v4_))))`,
  CHEAT_TAC));;

(* deleteFindmax_side_thm[local] *)
let SetProg_deleteFindmax_side_thm = prove
 (`!m. ~(m = Tip) ==> SetProg_deletefindmax_side m`,
  CHEAT_TAC);;
(* HOL4 SetProgScript.sml:42: ML code, not ported *)

(* HOL4 SetProgScript.sml:44: ML code, not ported *)

(* deletefindmin_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let SetProg_deletefindmin_side_def = new_specification
  ["SetProg_deletefindmin_side"] (prove
 (`?(deletefindmin_side':('a,'b)balanced_map->bool).
  !(a0:('a,'b)balanced_map). deletefindmin_side' a0 <=> (!(x10_v13_:num)
  (x9_v12_:'a) (x8_v11_:'b) (x7_v10_:('a,'b)balanced_map)
  (x6_v9_:('a,'b)balanced_map). (a0 = Tip ==> F) /\ (a0 = Bin x10_v13_
  x9_v12_ x8_v11_ x7_v10_ x6_v9_ ==> (!(x5_v8_:num) (x4_v7_:'a) (x3_v6_:'b)
  (x2_v5_:('a,'b)balanced_map) (x1_v4_:('a,'b)balanced_map). x7_v10_ = Bin
  x5_v8_ x4_v7_ x3_v6_ x2_v5_ x1_v4_ ==> T /\ deletefindmin_side' (Bin x5_v8_
  x4_v7_ x3_v6_ x2_v5_ x1_v4_))))`,
  CHEAT_TAC));;

(* deleteFindmin_side_thm[local] *)
let SetProg_deleteFindmin_side_thm = prove
 (`!m. ~(m = Tip) ==> SetProg_deletefindmin_side m`,
  CHEAT_TAC);;
(* HOL4 SetProgScript.sml:56: ML code, not ported *)

(* HOL4 SetProgScript.sml:58: ML code, not ported *)

(* glue_side, which the next block uses, is made by ML code of the source;
   this is its definition *)
let SetProg_glue_side_def = new_definition
  `SetProg_glue_side (v23:('a,'b)balanced_map) (v24:('a,'b)balanced_map) <=>
  (!(v22:num) (v21:'a) (v20:'b) (v19:('a,'b)balanced_map)
  (v18:('a,'b)balanced_map). v23 = Bin v22 v21 v20 v19 v18 ==> (!(v17:num)
  (v16:'a) (v15:'b) (v14:('a,'b)balanced_map) (v13:('a,'b)balanced_map). v24
  = Bin v17 v16 v15 v14 v13 ==> (balanced_map__size (Bin v22 v21 v20 v19 v18)
  > balanced_map__size (Bin v17 v16 v15 v14 v13) ==>
  SetProg_deletefindmax_side (Bin v22 v21 v20 v19 v18))
  /\ (~(balanced_map__size (Bin v22 v21 v20 v19 v18) > balanced_map__size
  (Bin v17 v16 v15 v14 v13)) ==> SetProg_deletefindmin_side (Bin v17 v16 v15
  v14 v13))))`;;

(* glue_side_thm[local] *)
let SetProg_glue_side_thm = prove
 (`!m n. SetProg_glue_side m n`,
  CHEAT_TAC);;
(* HOL4 SetProgScript.sml:67: ML code, not ported *)

(* HOL4 SetProgScript.sml:69-88: ML code, not ported *)

(* Exported functions *)
(* HOL4 SetProgScript.sml:91-109: ML code, not ported *)

(* HOL4 SetProgScript.sml:111: ML code, not ported *)

(* HOL4 SetProgScript.sml:113: ML code, not ported *)

(* provides the Set.set name for the set type *)
(* HOL4 SetProgScript.sml:116-117: ML code, not ported *)

(* HOL4 SetProgScript.sml:119-154: ML code, not ported *)

(* HOL4 SetProgScript.sml:156: ML code, not ported *)

(* HOL4 SetProgScript.sml:158-159: ML code, not ported *)

(* HOL4 SetProgScript.sml:161: ML code, not ported *)

(* Remove all overloads introduced by loading mlset: *)

(* ratio_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let SetProg_ratio_refs_def = new_definition
  `SetProg_ratio_refs = []`;;

(* delta_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let SetProg_delta_refs_def = new_definition
  `SetProg_delta_refs = []`;;

(* empty_1_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let empty_1_refs_def = new_definition
  `empty_1_refs = []`;;

(* and the interface *)
let _ = unhide_overloads ();;
