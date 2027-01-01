(* ======================================================== *)
(*  unify_cv: ported from HOL4's
    compiler/inference/unify_cvScript.sml
    A definition theory, with no definitions and 15 theorems.
    Needed by backend_cv.ml and infer_cv.ml.  *)
(* ======================================================== *)

(*
  Translating unifyTheory to cv equations for use with cv_eval
*)

needs "basis/pure/basis_cv.ml";;
needs "compiler/inference/infer_t.ml";;
needs "compiler/inference/unify.ml";;
needs "lib/cv_std.ml";;
needs "lib/cv_type.ml";;
needs "lib/fmsp.ml";;
needs "lib/sptree.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "unify_cv"
  ["basis_cv"; "unify"];;

(* HOL4 unify_cvScript.sml:10: ML code, not ported *)

(* tcvwalk_pre, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let tcvwalk_pre_def = new_specification ["tcvwalk_pre"] (prove
 (`?(tcvwalk_pre':infer_t spt->num->bool). !(s:infer_t spt) (t:num). cwfs s
  ==> tcvwalk_pre' s t`,
  CHEAT_TAC));;

let tcvwalk_pre = prove
 (`!s t. cwfs s ==> tcvwalk_pre s t`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:24: ML code, not ported *)

(* tcwalk_pre, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let tcwalk_pre_def = new_specification ["tcwalk_pre"] (prove
 (`?(tcwalk_pre':infer_t spt->infer_t->bool). !(s:infer_t spt) (t:infer_t).
  cwfs s ==> tcwalk_pre' s t`,
  CHEAT_TAC));;

let tcwalk_pre = prove
 (`cwfs s ==> tcwalk_pre s t`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:32: ML code, not ported *)

(* tcocwl_pre, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let tcocwl_pre_def = new_specification ["tcocwl_pre"] (prove
 (`?(tcocwl_pre':infer_t spt->num->(infer_t list) list->bool). !(s:infer_t
  spt) (n:num) (wl:(infer_t list) list). cwfs s ==> tcocwl_pre' s n wl`,
  CHEAT_TAC));;

let tcocwl_pre = prove
 (`!s n wl. cwfs s ==> tcocwl_pre s n wl`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:46: ML code, not ported *)

(* tcwalkstar_p1_pre, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "tcwalkstar_p1_pre"
  `:infer_t spt->infer_t list->kclkont list->bool`;;

(* tcwalkstar_p2_pre, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "tcwalkstar_p2_pre"
  `:infer_t spt->infer_t list->kclkont list->bool`;;

let tcwalkstar_p1_pre_thm = prove
 (`cwfs s ==> (tcwalkstar_p1_pre s its ks <=>
               (!v its' ks'. kcwalkstarwl_code s (F,its,ks) =
                            INL (v,its',ks') ==>
                            (v ==> tcwalkstar_p2_pre s its' ks') /\
                            (~v ==> tcwalkstar_p1_pre s its' ks')))`,
  CHEAT_TAC);;

let tcwalkstar_p2_pre_thm = prove
 (`cwfs s ==> (tcwalkstar_p2_pre s its ks <=>
               (!v its' ks'. kcwalkstarwl_code s (T,its,ks) =
                            INL (v,its',ks') ==>
                            (v ==> tcwalkstar_p2_pre s its' ks') /\
                            (~v ==> tcwalkstar_p1_pre s its' ks')))`,
  CHEAT_TAC);;

let tcwalkstar_pre = prove
 (`!s its ks. cwfs s ==>
              tcwalkstar_p1_pre s its ks /\ tcwalkstar_p2_pre s its ks`,
  CHEAT_TAC);;

(* cwalkstar_pre, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "cwalkstar_pre" `:infer_t spt->infer_t->bool`;;

(* HOL4 unify_cvScript.sml:90: HOL4 computes this statement *)
let tcwalkstar_pre_def = prove
 (`!(s:infer_t spt) (it:infer_t). cwalkstar_pre s it <=> cwfs s
  /\ tcwalkstar_p1_pre s [it] [] /\ ~(tcwalkstar_p1 s [it] [] = [])`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:92: ML code, not ported *)

(* tcunify_pre, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let tcunify_pre_def = new_specification ["tcunify_pre"] (prove
 (`?(tcunify_pre':infer_t spt->(infer_t list#infer_t list) list->bool).
  !(s:infer_t spt) (wl:(infer_t list#infer_t list) list). cwfs s ==>
  tcunify_pre' s wl`,
  CHEAT_TAC));;

let tcunify_pre_thm = prove
 (`cwfs s ==>
   (tcunify_pre s wl <=>
      (!s' wl'. cunify_code (s,wl) = INL (s',wl') ==> tcunify_pre s' wl'))`,
  CHEAT_TAC);;

let tcunify_pre = prove
 (`!s wl. cwfs s ==> tcunify_pre s wl`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:119: ML code, not ported *)

(* cunify_pre, which the next block uses, is made by ML code of the source;
   this is its definition *)
let cunify_pre_def = new_definition
  `cunify_pre (s:infer_t spt) (t1:infer_t) (t2:infer_t) <=> cwfs s`;;

(* [cv_pre] *)
let cunify_pre = prove
 (`cunify_pre s t1 t2 <=> cwfs s`,
  CHEAT_TAC);;

(* HOL4 unify_cvScript.sml:127: the overload from_infer_t, which the port
   expands *)

let from_option_OPTION_MAP = prove
 (`from_option f (OPTION_MAP g x) = from_option (f o g) x`,
  CHEAT_TAC);;

(* [local] *)
let to_encode_infer_t_o_f = prove
 (`sp2fm (sptree_map encode_infer_t (fromAList (fmap_to_alist s))) =
   encode_infer_t o_f s`,
  CHEAT_TAC);;
add_simp to_encode_infer_t_o_f;;

let t_wfs_IMP_cwfs = prove
 (`t_wfs s ==> cwfs (fromAList (fmap_to_alist s))`,
  CHEAT_TAC);;

(* from_infer_t_infer_t_infer_t and from_infer_t_infer_t_infer_t___1, which
   the next block uses, are made by ML code of the source; this is what HOL4
   knows of it *)
let from_infer_t_infer_t_infer_t_def = new_specification
  ["from_infer_t_infer_t_infer_t"; "from_infer_t_infer_t_infer_t___1"]
  (prove
 (`?(from_infer_t_infer_t_infer_t':infer_t->cv)
  (from_infer_t_infer_t_infer_t___1':infer_t list->cv). (!(v01:num).
  from_infer_t_infer_t_infer_t' (Infer_Tvar_db v01) = cv_Pair (cv_Num 0)
  (cv_Num v01)) /\ (!(v02:infer_t list) (v11:num).
  from_infer_t_infer_t_infer_t' (Infer_Tapp v02 v11) = cv_Pair (cv_Num 1)
  (cv_Pair (from_infer_t_infer_t_infer_t___1' v02) (cv_Num v11)))
  /\ (!(v01:num). from_infer_t_infer_t_infer_t' (Infer_Tuvar v01) = cv_Pair
  (cv_Num 2) (cv_Num v01)) /\ from_infer_t_infer_t_infer_t___1' [] = cv_Num 0
  /\ (!(v0:infer_t) (v1:infer_t list). from_infer_t_infer_t_infer_t___1'
  (CONS v0 v1) = cv_Pair (from_infer_t_infer_t_infer_t' v0)
  (from_infer_t_infer_t_infer_t___1' v1))`,
  CHEAT_TAC));;

(* cv_tcvwalk, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let cv_tcvwalk_def = new_specification ["cv_tcvwalk"] (prove
 (`?(cv_tcvwalk':cv->cv->cv). !(cv_s:cv) (cv_n:cv). cv_tcvwalk' cv_s cv_n =
  (let cv0 = cv_lookup cv_n cv_s in cv_if (cv_ispair cv0) (cv_if (cv_lt
  (cv_Num 0) (cv_fst (cv_snd cv0))) (cv_if (cv_lt (cv_Num 1) (cv_fst (cv_snd
  cv0))) (cv_tcvwalk' cv_s (cv_snd (cv_snd cv0))) (cv_Pair (cv_Num 1)
  (cv_Pair (cv_fst (cv_snd (cv_snd cv0))) (cv_snd (cv_snd (cv_snd cv0))))))
  (cv_if (cv_ispair (cv_snd cv0)) (cv_Pair (cv_Num 0) (cv_snd (cv_snd cv0)))
  (cv_Num 0))) (cv_Pair (cv_Num 2) cv_n))`,
  CHEAT_TAC));;

(* cv_tcwalk, which the next block uses, is made by ML code of the source;
   this is its definition *)
let cv_tcwalk_def = new_definition
  `cv_tcwalk (cv_s:cv) (cv_it:cv) = cv_if (cv_lt (cv_Num 0) (cv_fst cv_it))
  (cv_if (cv_lt (cv_Num 1) (cv_fst cv_it)) (cv_tcvwalk cv_s (cv_snd cv_it))
  (cv_Pair (cv_Num 1) (cv_Pair (cv_fst (cv_snd cv_it)) (cv_snd (cv_snd
  cv_it))))) (cv_if (cv_ispair cv_it) (cv_Pair (cv_Num 0) (cv_snd cv_it))
  (cv_Num 0))`;;

(* cv_tcocwl, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let cv_tcocwl_def = new_specification ["cv_tcocwl"] (prove
 (`?(cv_tcocwl':cv->cv->cv->cv). !(cv_s:cv) (cv_n:cv) (cv_is:cv). cv_tcocwl'
  cv_s cv_n cv_is = cv_if (cv_ispair cv_is) (cv_if (cv_ispair (cv_fst cv_is))
  (let cv0 = cv_tcwalk cv_s (cv_fst (cv_fst cv_is)) in cv_if (cv_lt (cv_Num
  0) (cv_fst cv0)) (cv_if (cv_lt (cv_Num 1) (cv_fst cv0)) (cv_if (cv_eq cv_n
  (cv_snd cv0)) (cv_Num 1) (cv_tcocwl' cv_s cv_n (cv_Pair (cv_snd (cv_fst
  cv_is)) (cv_snd cv_is)))) (cv_tcocwl' cv_s cv_n (cv_Pair (cv_fst (cv_snd
  cv0)) (cv_Pair (cv_snd (cv_fst cv_is)) (cv_snd cv_is))))) (cv_if (cv_ispair
  cv0) (cv_tcocwl' cv_s cv_n (cv_Pair (cv_snd (cv_fst cv_is)) (cv_snd
  cv_is))) (cv_Num 0))) (cv_tcocwl' cv_s cv_n (cv_snd cv_is))) (cv_Num 0)`,
  CHEAT_TAC));;

(* cv_tcunify, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let cv_tcunify_def = new_specification ["cv_tcunify"] (prove
 (`?(cv_tcunify':cv->cv->cv). !(cv_s:cv) (cv_wl:cv). cv_tcunify' cv_s cv_wl =
  cv_if (cv_ispair cv_wl) (cv_if (cv_ispair (cv_fst cv_wl)) (cv_if (cv_ispair
  (cv_fst (cv_fst cv_wl))) (cv_if (cv_ispair (cv_snd (cv_fst cv_wl))) (let
  cv0 = cv_tcwalk cv_s (cv_fst (cv_fst (cv_fst cv_wl))) in cv_if (cv_lt
  (cv_Num 0) (cv_fst cv0)) (cv_if (cv_lt (cv_Num 1) (cv_fst cv0)) (let cv1 =
  cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl))) in cv_if (cv_lt (cv_Num 0)
  (cv_fst cv1)) (cv_if (cv_lt (cv_Num 1) (cv_fst cv1)) (cv_if (cv_eq (cv_snd
  cv0) (cv_snd cv1)) (cv_tcunify' cv_s (cv_Pair (cv_Pair (cv_snd (cv_fst
  (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl)))
  (cv_tcunify' (cv_insert (cv_snd cv0) (cv_Pair (cv_Num 2) (cv_snd cv1))
  cv_s) (cv_Pair (cv_Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd
  (cv_fst cv_wl)))) (cv_snd cv_wl)))) (cv_if (cv_tcocwl cv_s (cv_snd cv0)
  (cv_Pair (cv_fst (cv_snd cv1)) (cv_Num 0))) (cv_Num 0) (cv_tcunify'
  (cv_insert (cv_snd cv0) (cv_Pair (cv_Num 1) (cv_Pair (cv_fst (cv_snd cv1))
  (cv_snd (cv_snd cv1)))) cv_s) (cv_Pair (cv_Pair (cv_snd (cv_fst (cv_fst
  cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))))) (cv_if
  (cv_ispair cv1) (cv_tcunify' (cv_insert (cv_snd cv0) (cv_Pair (cv_Num 0)
  (cv_snd cv1)) cv_s) (cv_Pair (cv_Pair (cv_snd (cv_fst (cv_fst cv_wl)))
  (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))) (cv_Num 0))) (let cv1 =
  cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl))) in cv_if (cv_lt (cv_Num 0)
  (cv_fst cv1)) (cv_if (cv_lt (cv_Num 1) (cv_fst cv1)) (cv_if (cv_tcocwl cv_s
  (cv_snd cv1) (cv_Pair (cv_fst (cv_snd cv0)) (cv_Num 0))) (cv_Num 0)
  (cv_tcunify' (cv_insert (cv_snd cv1) (cv_Pair (cv_Num 1) (cv_Pair (cv_fst
  (cv_snd cv0)) (cv_snd (cv_snd cv0)))) cv_s) (cv_Pair (cv_Pair (cv_snd
  (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl)))) (cv_snd
  cv_wl)))) (cv_if (cv_eq (cv_snd (cv_snd cv0)) (cv_snd (cv_snd cv1)))
  (cv_tcunify' cv_s (cv_Pair (cv_Pair (cv_fst (cv_snd cv0)) (cv_fst (cv_snd
  cv1))) (cv_Pair (cv_Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd
  (cv_fst cv_wl)))) (cv_snd cv_wl)))) (cv_Num 0))) (cv_Num 0))) (cv_if
  (cv_ispair cv0) (let cv1 = cv_tcwalk cv_s (cv_fst (cv_snd (cv_fst cv_wl)))
  in cv_if (cv_lt (cv_Num 0) (cv_fst cv1)) (cv_if (cv_lt (cv_Num 1) (cv_fst
  cv1)) (cv_tcunify' (cv_insert (cv_snd cv1) (cv_Pair (cv_Num 0) (cv_snd
  cv0)) cv_s) (cv_Pair (cv_Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd
  (cv_snd (cv_fst cv_wl)))) (cv_snd cv_wl))) (cv_Num 0)) (cv_if (cv_ispair
  cv1) (cv_if (cv_eq (cv_snd cv0) (cv_snd cv1)) (cv_tcunify' cv_s (cv_Pair
  (cv_Pair (cv_snd (cv_fst (cv_fst cv_wl))) (cv_snd (cv_snd (cv_fst cv_wl))))
  (cv_snd cv_wl))) (cv_Num 0)) (cv_Num 0))) (cv_Num 0))) (cv_Num 0)) (cv_if
  (cv_ispair (cv_snd (cv_fst cv_wl))) (cv_Num 0) (cv_tcunify' cv_s (cv_snd
  cv_wl)))) (cv_Num 0)) (cv_Pair (cv_Num 1) cv_s)`,
  CHEAT_TAC));;

(* cv_cunify, which the next block uses, is made by ML code of the source;
   this is its definition *)
let cv_cunify_def = new_definition
  `cv_cunify (cv_s:cv) (cv_t1:cv) (cv_t2:cv) = cv_tcunify cv_s (cv_Pair
  (cv_Pair (cv_Pair cv_t1 (cv_Num 0)) (cv_Pair cv_t2 (cv_Num 0)))
    (cv_Num 0))`;;

(* [cv_rep] *)
let cv_rep_t_unify = prove
 (`t_wfs s ==>
   from_option (from_fmap from_infer_t_infer_t_infer_t) (t_unify s t1 t2) =
   cv_cunify (from_fmap from_infer_t_infer_t_infer_t s)
     (from_infer_t_infer_t_infer_t t1) (from_infer_t_infer_t_infer_t t2)`,
  CHEAT_TAC);;

(* cv_cwalkstar, which the next block uses, is made by ML code of the
   source; this is its definition *)
let cv_cwalkstar_def = new_definition
  `cv_cwalkstar (cv_s:cv) (cv_it:cv) = cv_fst (cv_tcwalkstar_p1 cv_s (cv_Pair
  cv_it (cv_Num 0)) (cv_Num 0))`;;

(* cv_tcwalkstar_p1, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "cv_tcwalkstar_p1" `:cv->cv->cv->cv`;;

(* [cv_rep] *)
let cv_rep_t_walkstar = prove
 (`t_wfs s ==>
   from_infer_t_infer_t_infer_t (t_walkstar s t) =
   cv_cwalkstar (from_fmap from_infer_t_infer_t_infer_t s)
     (from_infer_t_infer_t_infer_t t)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
