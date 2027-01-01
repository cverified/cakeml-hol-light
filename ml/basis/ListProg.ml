(* ======================================================== *)
(*  ListProg: ported from HOL4's
    basis/ListProgScript.sml
    A definition theory, with 7 definitions and 23 theorems.  Needed
    by VectorProg.ml and candle_kernel_perms.ml.  *)
(* ======================================================== *)

(*
  Module about the built-in list type.
*)

needs "basis/OptionProg.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "lib/mergesort.ml";;
needs "lib/set_sep.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "ListProg"
  ["OptionProg"; "cf"; "ml_prog"; "ml_translator"; "mllist"; "std_prelude"];;

let _ = do_list hide_constant ["fv"];;

(* HOL4 ListProgScript.sml:10: ML code, not ported *)

(* HOL4 ListProgScript.sml:12: ML code, not ported *)

(* HOL4 ListProgScript.sml:14: ML code, not ported *)

(* HOL4 ListProgScript.sml:16-17: ML code, not ported *)

(* HOL4 ListProgScript.sml:19: ML code, not ported *)

(* HOL4 ListProgScript.sml:21-23: ML code, not ported *)

(* HOL4 ListProgScript.sml:25-26: ML code, not ported *)

(* HOL4 ListProgScript.sml:28-33: ML code, not ported *)

(* HOL4 ListProgScript.sml:35-42: ML code, not ported *)

(* New list-append translation *)
(* HOL4 ListProgScript.sml:45: ML code, not ported *)
(* list_append_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let list_append_v_def = new_specification ["list_append_v"] (prove
 (`?(list_append_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* HOL4 ListProgScript.sml:46-47: HOL4 computes this statement *)
(* [allow_rebind] *)
let append_v_thm = prove
 (`Arrow (LIST_TYPE (a:'a->semanticPrimitives_v->bool)) (Arrow (LIST_TYPE a)
  (LIST_TYPE a)) APPEND list_append_v`,
  CHEAT_TAC);;

(* Old list-append translation *)
(* HOL4 ListProgScript.sml:50: code that the source has in a comment *)
(* Theorem append_v_thm = append_v_thm *)

(* HOL4 ListProgScript.sml:53-57: a theorem that HOL4 states as the value of
   an ML expression: hd_side_def *)

(* HOL4 ListProgScript.sml:59: ML code, not ported *)

(* HOL4 ListProgScript.sml:61: ML code, not ported *)

(* HOL4 ListProgScript.sml:63-64: ML code, not ported *)

(* [local] *)
let nth_thm = prove
 (`mllist_nth l 0 = HD l /\
   mllist_nth l (SUC n) = mllist_nth (TL l) n`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:73-74: ML code, not ported *)

(* HOL4 ListProgScript.sml:76-77: ML code, not ported *)

(* HOL4 ListProgScript.sml:79-81: ML code, not ported *)

(* HOL4 ListProgScript.sml:83-84: ML code, not ported *)

(* HOL4 ListProgScript.sml:86-87: ML code, not ported *)

(* HOL4 ListProgScript.sml:89-90: ML code, not ported *)

(* the let is introduced to produce slight better code (smaller stack frames) *)
(* [local] *)
let MAP_let = prove
 (`MAP f xs =
   match xs with [] -> []
   | (CONS y ys) -> let z = f y in CONS z (MAP f ys)`,
  CHEAT_TAC);;

let MAP_ind = prove
 (`!P. (!f xs. (!y ys z. xs = CONS y ys /\ z = f y ==> P f ys) ==> P f xs) ==>
       (!f xs. P f xs)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:109: ML code, not ported *)

(* HOL4 ListProgScript.sml:111-112: ML code, not ported *)

(* HOL4 ListProgScript.sml:114-116: ML code, not ported *)

(* HOL4 ListProgScript.sml:118-120: ML code, not ported *)

(* HOL4 ListProgScript.sml:122-125: ML code, not ported *)

(* HOL4 ListProgScript.sml:127: ML code, not ported *)

(* HOL4 ListProgScript.sml:129: ML code, not ported *)

(* HOL4 ListProgScript.sml:131-133: ML code, not ported *)

(* HOL4 ListProgScript.sml:135-136: ML code, not ported *)

(* HOL4 ListProgScript.sml:138: ML code, not ported *)

(* HOL4 ListProgScript.sml:140-142: ML code, not ported *)

(* HOL4 ListProgScript.sml:144-145: ML code, not ported *)

(* HOL4 ListProgScript.sml:147-149: ML code, not ported *)

(* HOL4 ListProgScript.sml:151: ML code, not ported *)

(* HOL4 ListProgScript.sml:153-154: ML code, not ported *)

(* HOL4 ListProgScript.sml:156: ML code, not ported *)

(* HOL4 ListProgScript.sml:158: ML code, not ported *)

(* HOL4 ListProgScript.sml:160: ML code, not ported *)

(* HOL4 ListProgScript.sml:162: ML code, not ported *)

(* HOL4 ListProgScript.sml:164-165: ML code, not ported *)

(* HOL4 ListProgScript.sml:167-168: ML code, not ported *)

(* HOL4 ListProgScript.sml:170-172: ML code, not ported *)
cake_declare "List_tabulate_v" `:semanticPrimitives_v`;;

(* tabulate_aux_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let tabulate_aux_v_def = new_specification ["tabulate_aux_v"] (prove
 (`?(tabulate_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let tabulate_aux_inv_spec = prove
 (`!f fv' A heap_inv n m nv mv acc accv ls.
     NUM n nv /\ NUM m mv /\ LIST_TYPE A acc accv /\
     ls = APPEND (REVERSE acc) (list_of_seq (f o ITER n SUC) (m - n)) /\
     (!i iv. NUM i iv /\ n <= i /\ i < m ==>
             app p fv' [iv] heap_inv (POSTv (\v. cond (A (f i) v) *
               heap_inv))) ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (List_tabulate_v) [nv; mv; fv'; accv] heap_inv
       (POSTv (\lv. cond (LIST_TYPE A ls lv) * heap_inv))`,
  CHEAT_TAC);;
(* HOL4 ListProgScript.sml:218: ML code, not ported *)

(* HOL4 ListProgScript.sml:220-221: ML code, not ported *)

(* HOL4 ListProgScript.sml:223-225: ML code, not ported *)
(* tabulate_1_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let tabulate_1_v_def = new_specification ["tabulate_1_v"] (prove
 (`?(tabulate_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let tabulate_inv_spec = prove
 (`!f fv' A heap_inv n nv ls.
     NUM n nv /\ ls = list_of_seq f n /\
     (!i iv. NUM i iv /\ i < n ==> app p fv' [iv] heap_inv (POSTv (\v. cond
       (A (f i) v) * heap_inv))) ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (List_tabulate_v) [nv; fv'] heap_inv (POSTv (\lv. cond (LIST_TYPE A ls
       lv) * heap_inv))`,
  CHEAT_TAC);;
(* HOL4 ListProgScript.sml:242: ML code, not ported *)

(* HOL4 ListProgScript.sml:244: ML code, not ported *)

let ZIP_ind = prove
 (`!P. (!v. (!x4 x3 x2 x1. v = (CONS x4 x3,CONS x2 x1) ==> P (x3,x1)) ==> P
  v) ==> (!v. P v)`,
  CHEAT_TAC);;

let ZIP_eq = prove
 (`UNCURRY ZIP x =
     match x with (CONS x xs,CONS y ys) -> CONS (x,y) (ZIP xs ys)
     | _ -> []`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:262: ML code, not ported *)

(* HOL4 ListProgScript.sml:264: ML code, not ported *)

(* HOL4 ListProgScript.sml:266: ML code, not ported *)

let UNZIP_eq = prove
 (`!xs.
     UNZIP xs =
       match xs with
         [] -> ([],[])
       | CONS (y,z) xs ->
           let (ys,zs) = UNZIP xs in
             (CONS y ys,CONS z zs)`,
  CHEAT_TAC);;

let UNZIP_ind = prove
 (`!P. (!v. (!x4 x3. v = CONS x4 x3 ==> (!x2 x1. x4 = (x2,x1) ==> P x3)) ==>
  P v) ==> (!v. P v)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:288: ML code, not ported *)

(* HOL4 ListProgScript.sml:290-295: ML code, not ported *)

(* HOL4 ListProgScript.sml:297-298: ML code, not ported *)

(* [local] *)
let SPLITP_alt = prove
 (`SPLITP P [] = ([],[]) /\
   SPLITP P (CONS x l) =
   (if P x then ([],CONS x l) else let (l',l'') = SPLITP P l in
       (CONS x l',l''))`,
  CHEAT_TAC);;
(* HOL4 ListProgScript.sml:309-310: ML code, not ported *)

(* HOL4 ListProgScript.sml:312-316: a theorem that HOL4 states as the value
   of an ML expression: last_side_def *)

(* HOL4 ListProgScript.sml:318-322: a theorem that HOL4 states as the value
   of an ML expression: nth_side_def *)

let LUPDATE_ind = prove
 (`!P. (!e n. P e n []) /\ (!e n x xs. (!e n. P e n xs) ==> P e n (CONS x
  xs)) ==> (!e n xs. P e n xs)`,
  CHEAT_TAC);;

let LUPDATE_eq = prove
 (`LUPDATE e n xs =
     match xs with [] -> []
     | CONS y ys -> if n = 0 then CONS e ys else CONS y (LUPDATE e (n - 1)
       ys)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:339-340: ML code, not ported *)

(* HOL4 ListProgScript.sml:342-343: ML code, not ported *)

(* HOL4 ListProgScript.sml:345: ML code, not ported *)

(* HOL4 ListProgScript.sml:347-353: ML code, not ported *)

(* mergesortn_tail_ind, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let mergesortn_tail_ind_def = new_specification ["mergesortn_tail_ind"] (prove
 (`?(mergesortn_tail_ind':('a->bool)->bool). mergesortn_tail_ind' (:'a) <=>
  (!(P:bool->('a->'a->bool)->num->'a list->bool). (!(v27:bool)
  (v28:'a->'a->bool) (v29:num) (v30:'a list). (!(x1_n_:num). v29 = SUC x1_n_
  ==> ~(SUC x1_n_ = 1) ==> ~(SUC x1_n_ = 2) ==> ~(SUC x1_n_ = 3) ==> P (~v27)
  v28 (SUC x1_n_ - DIV2 (SUC x1_n_)) (DROP (DIV2 (SUC x1_n_)) v30) /\ P
  (~v27) v28 (DIV2 (SUC x1_n_)) v30) ==> P v27 v28 v29 v30) ==> (!(v27:bool)
  (v28:'a->'a->bool) (v29:num) (v30:'a list). P v27 v28 v29 v30))`,
  CHEAT_TAC));;

(* [local] *)
let mergesortn_tail_ind = prove
 (`mergesortn_tail_ind (:'a)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:368: ML code, not ported *)

(* mergesortn_tail_side, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let mergesortn_tail_side_def = new_specification
  ["mergesortn_tail_side"] (prove
 (`?(mergesortn_tail_side':bool->('a->'a->bool)->num->'a list->bool).
  !(a0:bool) (a1:'a->'a->bool) (a2:num) (a3:'a list). mergesortn_tail_side'
  a0 a1 a2 a3 <=> (!(x1_n_:num). a2 = SUC x1_n_ ==> ~(SUC x1_n_ = 1) ==>
  ~(SUC x1_n_ = 2) ==> ~(SUC x1_n_ = 3) ==> (((T /\ T)
  /\ mergesortn_tail_side' (~a0) a1 (SUC x1_n_ - DIV2 (SUC x1_n_)) (DROP
  (DIV2 (SUC x1_n_)) a3)) /\ mergesortn_tail_side' (~a0) a1 (DIV2 (SUC
  x1_n_)) a3) /\ DIV2 (SUC x1_n_) <= SUC x1_n_)`,
  CHEAT_TAC));;

(* [local] *)
let mergesortn_tail_side = prove
 (`!w x y z. mergesortn_tail_side w x y z`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:392-393: ML code, not ported *)

(* HOL4 ListProgScript.sml:395: ML code, not ported *)

(* HOL4 ListProgScript.sml:397: ML code, not ported *)

(* HOL4 ListProgScript.sml:399: ML code, not ported *)

(* HOL4 ListProgScript.sml:401-402: ML code, not ported *)

(* finite maps -- depend on lists *)

(* HOL4 ListProgScript.sml:406: ML code, not ported *)

let FMAP_EQ_ALIST_def = new_definition
  `FMAP_EQ_ALIST f l <=> (ALOOKUP l = FLOOKUP f)`;;

let FMAP_TYPE_def = new_definition
  `ListProg_FMAP_TYPE (a:'a->semanticPrimitives_v->bool)
  (b:'b->semanticPrimitives_v->bool) (f:('a,'b)fmap) =
     (\v. ?l. LIST_TYPE (PAIR_TYPE a b) l v /\ FMAP_EQ_ALIST f l)`;;

(* HOL4 ListProgScript.sml:417-418: the ML values that the definitions below
   antiquote *)

(* HOL4 ListProgScript.sml:420-421: ML code, not ported *)

(* HOL4 ListProgScript.sml:423-430: a theorem that HOL4 states as the value
   of an ML expression: Eval_FLOOKUP *)

(* HOL4 ListProgScript.sml:432: ML code, not ported *)
let AUPDATE_def = new_definition
  `AUPDATE l ((x:'a),(y:'b)) = CONS (x,y) l`;;
(* HOL4 ListProgScript.sml:436: ML code, not ported *)

(* [local] *)
let FMAP_EQ_ALIST_UPDATE = prove
 (`FMAP_EQ_ALIST f l ==> FMAP_EQ_ALIST (FUPDATE f (x,y)) (AUPDATE l (x,y))`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:446-455: a theorem that HOL4 states as the value
   of an ML expression: Eval_FUPDATE *)

(* HOL4 ListProgScript.sml:457: the ML values that the definitions below
   antiquote *)

(* HOL4 ListProgScript.sml:459-467: a theorem that HOL4 states as the value
   of an ML expression: Eval_FEMPTY *)

let AEVERY_AUX_def,AEVERY_AUX_ind = define_guess
  `(AEVERY_AUX aux P [] = T) /\
   (AEVERY_AUX aux P (CONS ((x:'a),(y:'b)) xs) =
         if MEMBER x aux then AEVERY_AUX aux P xs else P (x,y)
             /\ AEVERY_AUX (CONS x aux) P xs)`;;
let AEVERY_def = new_definition
  `AEVERY = AEVERY_AUX []`;;
(* HOL4 ListProgScript.sml:478-480: ML code, not ported *)

(* [local] *)
let AEVERY_AUX_THM = prove
 (`!l aux P. AEVERY_AUX aux P l <=>
               (!x y. (ALOOKUP l x = SOME y) /\ ~(MEM x aux) ==> P (x,y))`,
  CHEAT_TAC);;

(* [local] *)
let AEVERY_THM = prove
 (`AEVERY P l <=> (!x y. (ALOOKUP l x = SOME y) ==> P (x,y))`,
  CHEAT_TAC);;

(* [local] *)
let AEVERY_EQ_FEVERY = prove
 (`FMAP_EQ_ALIST f l ==> (AEVERY P l <=> FEVERY P f)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:505-515: a theorem that HOL4 states as the value
   of an ML expression: Eval_FEVERY *)

(* HOL4 ListProgScript.sml:517: ML code, not ported *)
let AMAP_def,AMAP_ind = define_guess
  `(AMAP f [] = []) /\
   (AMAP f (CONS ((x:'a),(y:'b)) xs) = CONS (x,((f y):'c)) (AMAP f xs))`;;
(* HOL4 ListProgScript.sml:522: ML code, not ported *)

(* [local] *)
let ALOOKUP_AMAP = prove
 (`!l. ALOOKUP (AMAP f l) a =
         match ALOOKUP l a with NONE -> NONE | SOME x -> SOME (f x)`,
  CHEAT_TAC);;

(* [local] *)
let FMAP_EQ_ALIST_o_f = prove
 (`FMAP_EQ_ALIST m l ==> FMAP_EQ_ALIST (x o_f m) (AMAP x l)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:539-548: a theorem that HOL4 states as the value
   of an ML expression: Eval_o_f *)

(* TODO: quick fix on account of hol2deep not accepting ``$++`` *)
(* HOL4 ListProgScript.sml:551-561: the ML values that the definitions below
   antiquote *)

(* HOL4 ListProgScript.sml:563-577: a theorem that HOL4 states as the value
   of an ML expression: Eval_FUNION *)

(* HOL4 ListProgScript.sml:579: ML code, not ported *)
let ADEL_def,ADEL_ind = define_guess
  `(ADEL [] z = []) /\
   (ADEL (CONS ((x:'a),(y:'b)) xs) z = if x = z then ADEL xs z else CONS
    (x,y) (ADEL xs z))`;;
(* HOL4 ListProgScript.sml:584: ML code, not ported *)

(* [local] *)
let ALOOKUP_ADEL = prove
 (`!l a x. ALOOKUP (ADEL l a) x = if x = a then NONE else ALOOKUP l x`,
  CHEAT_TAC);;

(* [local] *)
let FMAP_EQ_ALIST_ADEL = prove
 (`!x l. FMAP_EQ_ALIST x l ==>
           FMAP_EQ_ALIST (x \\ a) (ADEL l a)`,
  CHEAT_TAC);;

(* HOL4 ListProgScript.sml:602-610: a theorem that HOL4 states as the value
   of an ML expression: Eval_fmap_domsub *)

(* HOL4 ListProgScript.sml:612: ML code, not ported *)

(* exists_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let exists_v_def = new_specification ["exists_v"] (prove
 (`?(exists_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* length_aux_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let length_aux_v_def = new_specification ["length_aux_v"] (prove
 (`?(length_aux_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* length_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let length_v_def = new_specification ["length_v"] (prove
 (`?(length_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* map_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let map_1_v_def = new_specification ["ListProg_map_1_v"] (prove
 (`?(map_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* member_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let member_v_def = new_specification ["member_v"] (prove
 (`?(member_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* filter_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let ListProg_filter_v_def = new_specification ["ListProg_filter_v"] (prove
 (`?(filter_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* every_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let every_v_def = new_specification ["every_v"] (prove
 (`?(every_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* sort2_tail_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let sort2_tail_v_def = new_specification ["sort2_tail_v"] (prove
 (`?(sort2_tail_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* sort3_tail_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let sort3_tail_v_def = new_specification ["sort3_tail_v"] (prove
 (`?(sort3_tail_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* div2_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let div2_v_def = new_specification ["div2_v"] (prove
 (`?(div2_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* rev_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let rev_1_v_def = new_specification ["rev_1_v"] (prove
 (`?(rev_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* drop_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let drop_1_v_def = new_specification ["drop_1_v"] (prove
 (`?(drop_1_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* merge_tail_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let merge_tail_v_def = new_specification ["merge_tail_v"] (prove
 (`?(merge_tail_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* mergesortn_tail_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let mergesortn_tail_v_def = new_specification ["mergesortn_tail_v"] (prove
 (`?(mergesortn_tail_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* mergesort_tail_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let mergesort_tail_v_def = new_specification ["mergesort_tail_v"] (prove
 (`?(mergesort_tail_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* sort_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let sort_v_def = new_specification ["sort_v"] (prove
 (`?(sort_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* null_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let null_v_def = new_specification ["null_v"] (prove
 (`?(null_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* flat_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let flat_v_def = new_specification ["flat_v"] (prove
 (`?(flat_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* alookup_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let alookup_v_def = new_specification ["alookup_v"] (prove
 (`?(alookup_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* zip_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let zip_v_def = new_specification ["zip_v"] (prove
 (`?(zip_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* rev_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let rev_v_def = new_specification ["rev_v"] (prove
 (`?(rev_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* reverse_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let reverse_v_def = new_specification ["reverse_v"] (prove
 (`?(reverse_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* hd_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let hd_v_def = new_specification ["hd_v"] (prove
 (`?(hd_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* all_distinct_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let all_distinct_v_def = new_specification ["all_distinct_v"] (prove
 (`?(all_distinct_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["fv"];;

(* and the interface *)
let _ = unhide_overloads ();;
