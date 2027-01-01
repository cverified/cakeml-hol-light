(* ======================================================== *)
(*  backend_cv: ported from HOL4's
    cv_translator/backend_cvScript.sml
    A definition theory, with 41 definitions and 68 theorems.
    Needed by backend_32_cv.ml, backend_64_cv.ml,
    backend_ag32_cv.ml, backend_arm8_cv.ml and backend_x64_cv.ml.  *)
(* ======================================================== *)

(*
  Translate non-target-specific backend functions to cv equations.
*)

needs "basis/pure/basis_cv.ml";;
needs "basis/pure/mlint.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvi.ml";;
needs "compiler/backend/bvl.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_known.ml";;
needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/export.ml";;
needs "compiler/backend/reg_alloc/reg_alloc.ml";;
needs "compiler/backend/serialiser/backend_enc_dec.ml";;
needs "compiler/backend/serialiser/num_tree_enc_dec.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_alloc.ml";;
needs "compiler/backend/word_copy.ml";;
needs "compiler/backend/word_cse.ml";;
needs "compiler/backend/word_inst.ml";;
needs "compiler/backend/word_simp.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "compiler/inference/infer_cv.ml";;
needs "compiler/inference/unify_cv.ml";;
needs "cv_translator/to_data_cv.ml";;
needs "lib/balanced_map.ml";;
needs "lib/cv_std.ml";;
needs "lib/mergesort.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/namespace.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "backend_cv"
  ["backend"; "basis_cv"; "export"; "infer_cv"; "mllist"; "to_data_cv";
   "unify_cv"];;

let _ = do_list hide_constant ["data"; "id"];;

(* HOL4 backend_cvScript.sml:11: ML code, not ported *)

(* the clauses in 7 quotations: a is ast_t and locs; es is (exp list),
   (_)list, (_#_)list and (_#_#_)list; funs is ((varN # varN # exp) list) and
   (_)list; pes is ((pat # exp) list) and (_)list; x is varN and (varN
   option), which one quotation cannot typecheck *)
(* the termination relation that HOL4 gives is
     MEASURE (\x. match x with INL (p,e) -> flat_exp_size e
                        | INR (INL (p,e)) -> list_size flat_exp_size e
                        | INR (INR (INL (p,e))) -> list_size (flat_exp_size o
                          SND) e
                        | INR (INR (INR (p,e))) -> list_size (flat_exp_size o
                          SND o SND) e)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 backend_cvScript.sml:48-56: the tactic that proves the termination *)
let collect_conses_def,collect_conses_ind = define_guess_clauses
  [`(collect_conses p (ast_Raise e) = collect_conses p e) /\
    (collect_conses p (ast_Handle e pes) =
         collect_conses_list2 (collect_conses p e) pes) /\
    (collect_conses p (ast_Mat e pes) =
         collect_conses_list2 (collect_conses p e) pes) /\
    (collect_conses p (ast_Lit l) = p)`;
   `(collect_conses p (ast_Con cn es) =
         match cn with NONE -> collect_conses_list p es
         | SOME c ->
             let x = (c,LENGTH es) in
               collect_conses_list (if MEM x p then p else CONS x p) es) /\
    (collect_conses p (ast_Var v) = p) /\
    (collect_conses p (ast_Fun x e) = collect_conses p e) /\
    (collect_conses p (ast_App op es) = collect_conses_list p es) /\
    (collect_conses p (ast_Log lop e1 e2) =
         collect_conses (collect_conses p e2) e1) /\
    (collect_conses p (ast_If e1 e2 e3) =
         collect_conses (collect_conses (collect_conses p e3) e2) e1)`;
   `(collect_conses p (ast_Let x e1 e2) =
         collect_conses (collect_conses p e2) e1) /\
    (collect_conses p (ast_Tannot e a) = collect_conses p e)`;
   `(collect_conses p (ast_Lannot e a) = collect_conses p e) /\
    (collect_conses p (ast_Letrec funs e) =
         collect_conses_list3 (collect_conses p e) funs) /\
    (collect_conses_list p [] = p)`;
   `(collect_conses_list p (CONS e es) =
         collect_conses_list (collect_conses p e) es) /\
    (collect_conses_list2 p [] = p)`;
   `(collect_conses_list2 p (CONS (v,e) es) =
         collect_conses_list2 (collect_conses p e) es) /\
    (collect_conses_list3 p [] = p)`;
   `collect_conses_list3 p (CONS (v,x,e) es) =
         collect_conses_list3 (collect_conses p e) es`];;

(* HOL4 backend_cvScript.sml:58: ML code, not ported *)

(* collect_conses_pre and collect_conses_list_pre and
   collect_conses_list2_pre and collect_conses_list3_pre, which the next
   block uses, are made by ML code of the source; this is what HOL4 knows of
   it *)
let collect_conses_pre_def = new_specification ["collect_conses_pre";
  "collect_conses_list_pre"; "collect_conses_list2_pre";
  "collect_conses_list3_pre"] (prove
 (`?(collect_conses_pre':((mlstring,mlstring)namespace_id#num)
  list->ast_exp->bool)
  (collect_conses_list_pre':((mlstring,mlstring)namespace_id#num)
  list->ast_exp list->bool)
  (collect_conses_list2_pre':((mlstring,mlstring)namespace_id#num)
  list->(ast_pat#ast_exp) list->bool)
  (collect_conses_list3_pre':((mlstring,mlstring)namespace_id#num)
  list->(mlstring#mlstring#ast_exp) list->bool).
  (!(p:((mlstring,mlstring)namespace_id#num) list) (v3:ast_exp).
  collect_conses_pre' p v3) /\ (!(p:((mlstring,mlstring)namespace_id#num)
  list) (v2:ast_exp list). collect_conses_list_pre' p v2)
  /\ (!(p:((mlstring,mlstring)namespace_id#num) list) (v1:(ast_pat#ast_exp)
  list). collect_conses_list2_pre' p v1)
  /\ (!(p:((mlstring,mlstring)namespace_id#num) list)
  (v:(mlstring#mlstring#ast_exp) list). collect_conses_list3_pre' p v)`,
  CHEAT_TAC));;

(* [cv_pre] *)
let collect_conses_pre = prove
 (`(!p v. collect_conses_pre p v) /\
   (!p v. collect_conses_list_pre p v) /\
   (!p v. collect_conses_list2_pre p v) /\
   (!p v. collect_conses_list3_pre p v)`,
  CHEAT_TAC);;

let do_con_checks_def = define_cases
  `(do_con_checks cenv [] = T) /\
   (do_con_checks cenv (CONS (c,n) rest) =
      match nsLookup cenv c with NONE -> F
      | SOME (l,_) -> l = n /\ do_con_checks cenv rest)`;;

(* HOL4 backend_cvScript.sml:78: ML code, not ported *)
(* do_con_checks_pre, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let do_con_checks_pre_def = new_specification ["do_con_checks_pre"] (prove
 (`?(do_con_checks_pre':('a,'b,'c#'d)namespace->(('a,'b)namespace_id#'c)
  list->bool). !(cenv:('a,'b,'c#'d)namespace) (v:(('a,'b)namespace_id#'c)
  list). do_con_checks_pre' cenv v`,
  CHEAT_TAC));;

(* [cv_pre] *)
let do_con_checks_pre = prove
 (`!cenv v. do_con_checks_pre cenv v`,
  CHEAT_TAC);;

(* [local] *)
let collect_conses_acc_lemma = prove
 (`(!(p:((mlstring,mlstring)namespace_id#num) list) v q p.
      collect_conses p v = q ==>
      set_of_list p UNION set_of_list (collect_conses [] v) = set_of_list q)
        /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v q p.
      collect_conses_list p v = q ==>
      set_of_list p UNION set_of_list (collect_conses_list [] v) =
        set_of_list q) /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v q p.
      collect_conses_list2 p v = q ==>
      set_of_list p UNION set_of_list (collect_conses_list2 [] v) =
        set_of_list q) /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v q p.
      collect_conses_list3 p v = q ==>
      set_of_list p UNION set_of_list (collect_conses_list3 [] v) =
        set_of_list q)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:117-118: HOL4 computes this statement *)
(* [local] *)
let collect_conses_acc = prove
 (`(!(v3:ast_exp) (p:((mlstring,mlstring)namespace_id#num) list). set_of_list
  (collect_conses p v3) = set_of_list p UNION set_of_list (collect_conses []
  v3)) /\ (!(v2:ast_exp list) (p:((mlstring,mlstring)namespace_id#num) list).
  set_of_list (collect_conses_list p v2) = set_of_list p UNION set_of_list
  (collect_conses_list [] v2)) /\ (!(v1:(ast_pat#ast_exp) list)
  (p:((mlstring,mlstring)namespace_id#num) list). set_of_list
  (collect_conses_list2 p v1) = set_of_list p UNION set_of_list
  (collect_conses_list2 [] v1)) /\ (!(v:(mlstring#mlstring#ast_exp) list)
  (p:((mlstring,mlstring)namespace_id#num) list). set_of_list
  (collect_conses_list3 p v) = set_of_list p UNION set_of_list
  (collect_conses_list3 [] v))`,
  CHEAT_TAC);;

let do_con_checks_set = prove
 (`!xs. do_con_checks cenv xs =
        (!c n. MEM (c,n) xs ==> (?y. nsLookup cenv c = SOME (n,y)))`,
  CHEAT_TAC);;

let do_con_checks_collect_conses_thm = prove
 (`(!(p:((mlstring,mlstring)namespace_id#num) list) v.
      do_con_checks env_c (collect_conses [] v) =
      ast_every_exp (one_con_check env_c) v) /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v.
      do_con_checks env_c (collect_conses_list [] v) =
      ALL (ast_every_exp (one_con_check env_c)) v) /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v.
      do_con_checks env_c (collect_conses_list2 [] v) =
      ALL (\(x,e). ast_every_exp (one_con_check env_c) e) v) /\
   (!(p:((mlstring,mlstring)namespace_id#num) list) v.
      do_con_checks env_c (collect_conses_list3 [] v) =
      ALL (\(x,y,e). ast_every_exp (one_con_check env_c) e) v)`,
  CHEAT_TAC);;

let to_do_con_checks_list3 = prove
 (`ALL (\(f,n,e). ast_every_exp (one_con_check env_c) e) funs =
   do_con_checks env_c (collect_conses_list3 [] funs)`,
  CHEAT_TAC);;

let to_do_con_checks = prove
 (`ast_every_exp (one_con_check env_c) e =
   do_con_checks env_c (collect_conses [] e)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:177: ML code, not ported *)

(* HOL4 backend_cvScript.sml:179-181: ML code, not ported *)

(* evaluate_dec_check_cons_dec_list_pre and evaluate_dec_check_cons_dec_pre,
   which the next block uses, are made by ML code of the source; this is
   what HOL4 knows of it *)
let evaluate_dec_check_cons_dec_list_pre_def = new_specification
  ["evaluate_dec_check_cons_dec_list_pre";
  "evaluate_dec_check_cons_dec_pre"] (prove
 (`?(evaluate_dec_check_cons_dec_list_pre':(mlstring,mlstring,num
  #stamp)namespace->dec list->bool)
  (evaluate_dec_check_cons_dec_pre':(mlstring,mlstring,num
  #stamp)namespace->dec->bool).
  (!(env_c:(mlstring,mlstring,num#stamp)namespace) (v1:dec list).
  evaluate_dec_check_cons_dec_list_pre' env_c v1)
  /\ (!(env_c:(mlstring,mlstring,num#stamp)namespace) (v:dec).
  evaluate_dec_check_cons_dec_pre' env_c v)`,
  CHEAT_TAC));;

(* [cv_pre] *)
let evaluate_dec_check_cons_dec_list_pre = prove
 (`(!env_c v. evaluate_dec_check_cons_dec_list_pre env_c v) /\
   (!env_c v. evaluate_dec_check_cons_dec_pre env_c v)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:191-192: ML code, not ported *)

(* HOL4 backend_cvScript.sml:194-206: ML code, not ported *)

(* HOL4 backend_cvScript.sml:208: ML code, not ported *)

(* [local] *)
let make_cv_term_provable = prove
 (`(if n < 30 then x else y) = (if n = 0 then x else if 30 <= n then y else
  x)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:216-217: ML code, not ported *)

(* num_list_enc_dec_num_to_chars_pre, which the next block uses, is made by
   ML code of the source; this is what HOL4 knows of it *)
let num_list_enc_dec_num_to_chars_pre_def = new_specification
  ["num_list_enc_dec_num_to_chars_pre"] (prove
 (`?(num_list_enc_dec_num_to_chars_pre':num->bool). !(n:num).
  num_list_enc_dec_num_to_chars_pre' n`,
  CHEAT_TAC));;

(* [cv_pre,local] *)
let num_list_enc_dec_num_to_chars_pre = prove
 (`!n. num_list_enc_dec_num_to_chars_pre n`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:226: ML code, not ported *)

(* [local,cv_inline] *)
let backend_cv_spt_enc_def = spt_enc_def;;

(* HOL4 backend_cvScript.sml:230-235: ML code, not ported *)

(* environment encoding *)

(* HOL4 backend_cvScript.sml:239-242: ML code, not ported *)

(* HOL4 backend_cvScript.sml:244-267: the ML values that the definitions
   below antiquote *)

(* HOL4 backend_cvScript.sml:269-270: ML code, not ported *)

(* HOL4 backend_cvScript.sml:272: ML code, not ported *)

(* HOL4 backend_cvScript.sml:274-276: ML code, not ported *)

(* HOL4 backend_cvScript.sml:278: ML code, not ported *)

(* closLang const encoding *)

(* HOL4 backend_cvScript.sml:282-284: ML code, not ported *)

(* HOL4 backend_cvScript.sml:286-290: the ML values that the definitions
   below antiquote *)

(* const_enc_aux and const_enc_aux_list, which the next block uses, are made
   by ML code of the source; this is what HOL4 knows of it *)
let const_enc_aux_def = new_specification ["const_enc_aux";
  "const_enc_aux_list"] (prove
 (`?(const_enc_aux':const->num_tree) (const_enc_aux_list':const
  list->num_tree list). (!(v03:num) (v1:const list). const_enc_aux'
  (ConstCons v03 v1) = Tree 0 [num_enc' v03; Tree 0 (const_enc_aux_list'
  v1)]) /\ (!(v02:int). const_enc_aux' (ConstInt v02) = Tree 1 [int_enc'
  v02]) /\ (!(v01:mlstring). const_enc_aux' (ConstStr v01) = Tree 2
  [backend_enc_dec_mlstring_enc' v01]) /\ (!(v0:64 word). const_enc_aux'
  (ConstWord64 v0) = Tree 3 [word64_enc' v0]) /\ const_enc_aux_list' [] = []
  /\ (!(h:const) (t:const list). const_enc_aux_list' (CONS h t) = CONS
  (const_enc_aux' h) (const_enc_aux_list' t))`,
  CHEAT_TAC));;

(* HOL4 backend_cvScript.sml:292-295: the definition *)

(* HOL4 backend_cvScript.sml:297: ML code, not ported *)

(* [cv_inline,local] *)
let const_enc_aux_thm = prove
 (`closLang_const_enc' = const_enc_aux /\
   MAP closLang_const_enc' = const_enc_aux_list`,
  CHEAT_TAC);;

(* bvl_exp encoding *)

(* HOL4 backend_cvScript.sml:310-312: ML code, not ported *)

(* HOL4 backend_cvScript.sml:314-318: the ML values that the definitions
   below antiquote *)

(* bvl_exp_enc_aux and bvl_exp_enc_aux_list, which the next block uses, are
   made by ML code of the source; this is what HOL4 knows of it *)
let bvl_exp_enc_aux_def = new_specification ["bvl_exp_enc_aux";
  "bvl_exp_enc_aux_list"] (prove
 (`?(bvl_exp_enc_aux':bvl_exp->num_tree) (bvl_exp_enc_aux_list':bvl_exp
  list->num_tree list). (!(v01:num). bvl_exp_enc_aux' (bvl_Var v01) = Tree 0
  [num_enc' v01]) /\ (!(v02:bvl_exp) (v13:bvl_exp) (v21:bvl_exp).
  bvl_exp_enc_aux' (bvl_If v02 v13 v21) = Tree 1 [bvl_exp_enc_aux' v02;
  bvl_exp_enc_aux' v13; bvl_exp_enc_aux' v21]) /\ (!(v03:bvl_exp list)
  (v13:bvl_exp). bvl_exp_enc_aux' (bvl_Let v03 v13) = Tree 2 [Tree 0
  (bvl_exp_enc_aux_list' v03); bvl_exp_enc_aux' v13]) /\ (!(v02:bvl_exp).
  bvl_exp_enc_aux' (bvl_Raise v02) = Tree 3 [bvl_exp_enc_aux' v02])
  /\ (!(v02:bvl_exp) (v13:bvl_exp). bvl_exp_enc_aux' (bvl_Handle v02 v13) =
  Tree 4 [bvl_exp_enc_aux' v02; bvl_exp_enc_aux' v13]) /\ (!(v02:bvl_exp).
  bvl_exp_enc_aux' (bvl_Tick v02) = Tree 5 [bvl_exp_enc_aux' v02])
  /\ (!(v01:num) (v12:num option) (v2:bvl_exp list). bvl_exp_enc_aux'
  (bvl_Call v01 v12 v2) = Tree 6 [num_enc' v01; option_enc' num_enc' v12;
  Tree 0 (bvl_exp_enc_aux_list' v2)]) /\ (!(v01:num) (v11:num).
  bvl_exp_enc_aux' (bvl_Force v01 v11) = Tree 7 [num_enc' v01; num_enc' v11])
  /\ (!(v0:clos_op) (v1:bvl_exp list). bvl_exp_enc_aux' (bvl_Op v0 v1) = Tree
  8 [closLang_op_enc' v0; Tree 0 (bvl_exp_enc_aux_list' v1)])
  /\ bvl_exp_enc_aux_list' [] = [] /\ (!(h:bvl_exp) (t:bvl_exp list).
  bvl_exp_enc_aux_list' (CONS h t) = CONS (bvl_exp_enc_aux' h)
  (bvl_exp_enc_aux_list' t))`,
  CHEAT_TAC));;

(* HOL4 backend_cvScript.sml:320-323: the definition *)

(* HOL4 backend_cvScript.sml:325: ML code, not ported *)

(* [cv_inline,local] *)
let bvl_exp_enc_aux_thm = prove
 (`bvl_exp_enc' = bvl_exp_enc_aux /\
   MAP bvl_exp_enc' = bvl_exp_enc_aux_list`,
  CHEAT_TAC);;

(* bvi_exp encoding *)

(* the handler recurses under an option, so [option_enc'] is unfolded
   here too, unlike the blocks above. *)
(* HOL4 backend_cvScript.sml:340-343: ML code, not ported *)

(* HOL4 backend_cvScript.sml:345-349: the ML values that the definitions
   below antiquote *)

(* bvi_exp_enc_aux and bvi_exp_enc_aux_list, which the next block uses, are
   made by ML code of the source; this is what HOL4 knows of it *)
let bvi_exp_enc_aux_def = new_specification ["bvi_exp_enc_aux";
  "bvi_exp_enc_aux_list"] (prove
 (`?(bvi_exp_enc_aux':bvi_exp->num_tree) (bvi_exp_enc_aux_list':bvi_exp
  list->num_tree list). (!(v01:num). bvi_exp_enc_aux' (bvi_Var v01) = Tree 0
  [num_enc' v01]) /\ (!(v22:bvi_exp) (v13:bvi_exp) (v03:bvi_exp).
  bvi_exp_enc_aux' (bvi_If v03 v13 v22) = Tree 1 [bvi_exp_enc_aux' v03;
  bvi_exp_enc_aux' v13; bvi_exp_enc_aux' v22]) /\ (!(v13:bvi_exp) (v0:bvi_exp
  list). bvi_exp_enc_aux' (bvi_Let v0 v13) = Tree 2 [Tree 0
  (bvi_exp_enc_aux_list' v0); bvi_exp_enc_aux' v13]) /\ (!(v03:bvi_exp).
  bvi_exp_enc_aux' (bvi_Raise v03) = Tree 3 [bvi_exp_enc_aux' v03])
  /\ (!(v03:bvi_exp). bvi_exp_enc_aux' (bvi_Tick v03) = Tree 4
  [bvi_exp_enc_aux' v03]) /\ (!(v31:bvi_exp option) (v21:bvi_exp list)
  (v12:num option) (v01:num). bvi_exp_enc_aux' (bvi_Call v01 v12 v21 v31) =
  Tree 5 [num_enc' v01; (match v12 with NONE -> Tree 0 [] | SOME x -> Tree 1
  [num_enc' x]); Tree 0 (bvi_exp_enc_aux_list' v21); (match v31 with NONE ->
  Tree 0 [] | SOME a -> Tree 1 [bvi_exp_enc_aux' a])]) /\ (!(v1:num)
  (v01:num). bvi_exp_enc_aux' (bvi_Force v01 v1) = Tree 6 [num_enc' v01;
  num_enc' v1]) /\ (!(v11:bvi_exp list) (v02:clos_op). bvi_exp_enc_aux'
  (bvi_Op v02 v11) = Tree 7 [closLang_op_enc' v02; Tree 0
  (bvi_exp_enc_aux_list' v11)]) /\ (!(v4:bvi_exp) (v3:bvi_exp list) (v2:num)
  (v1:num) (v01:num). bvi_exp_enc_aux' (bvi_LetCall v01 v1 v2 v3 v4) = Tree 8
  [num_enc' v01; num_enc' v1; num_enc' v2; Tree 0 (bvi_exp_enc_aux_list' v3);
  bvi_exp_enc_aux' v4]) /\ (!(v0:bvi_exp list). bvi_exp_enc_aux' (bvi_Return
  v0) = Tree 9 [Tree 0 (bvi_exp_enc_aux_list' v0)]) /\ bvi_exp_enc_aux_list'
  [] = [] /\ (!(t:bvi_exp list) (h:bvi_exp). bvi_exp_enc_aux_list' (CONS h t)
  = CONS (bvi_exp_enc_aux' h) (bvi_exp_enc_aux_list' t))`,
  CHEAT_TAC));;

(* HOL4 backend_cvScript.sml:351-354: the definition *)

(* HOL4 backend_cvScript.sml:356: ML code, not ported *)

(* [cv_inline,local] *)
let bvi_exp_enc_aux_thm = prove
 (`bvi_exp_enc' = bvi_exp_enc_aux /\
   MAP bvi_exp_enc' = bvi_exp_enc_aux_list`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:369: ML code, not ported *)

(* closLang_exp encoding *)

(* HOL4 backend_cvScript.sml:373-376: ML code, not ported *)

(* HOL4 backend_cvScript.sml:378-384: the ML values that the definitions
   below antiquote *)

(* closLang_exp_enc_aux and closLang_exp_enc_aux_list and
   closLang_exp_enc_aux_list1, which the next block uses, are made by ML
   code of the source; this is what HOL4 knows of it *)
let closLang_exp_enc_aux_def = new_specification
  ["closLang_exp_enc_aux"; "closLang_exp_enc_aux_list";
  "closLang_exp_enc_aux_list1"] (prove
 (`?(closLang_exp_enc_aux':clos_exp->num_tree)
  (closLang_exp_enc_aux_list':clos_exp list->num_tree list)
  (closLang_exp_enc_aux_list1':(num#clos_exp) list->num_tree list).
  (!(v12:num) (v0:tra). closLang_exp_enc_aux' (clos_Var v0 v12) = Tree 0
  [backend_common_tra_enc' v0; num_enc' v12]) /\ (!(v33:clos_exp)
  (v22:clos_exp) (v13:clos_exp) (v0:tra). closLang_exp_enc_aux' (clos_If v0
  v13 v22 v33) = Tree 1 [backend_common_tra_enc' v0; closLang_exp_enc_aux'
  v13; closLang_exp_enc_aux' v22; closLang_exp_enc_aux' v33])
  /\ (!(v22:clos_exp) (v14:clos_exp list) (v0:tra). closLang_exp_enc_aux'
  (clos_Let v0 v14 v22) = Tree 2 [backend_common_tra_enc' v0; Tree 0
  (closLang_exp_enc_aux_list' v14); closLang_exp_enc_aux' v22])
  /\ (!(v13:clos_exp) (v0:tra). closLang_exp_enc_aux' (clos_Raise v0 v13) =
  Tree 3 [backend_common_tra_enc' v0; closLang_exp_enc_aux' v13])
  /\ (!(v22:clos_exp) (v13:clos_exp) (v0:tra). closLang_exp_enc_aux'
  (clos_Handle v0 v13 v22) = Tree 4 [backend_common_tra_enc' v0;
  closLang_exp_enc_aux' v13; closLang_exp_enc_aux' v22]) /\ (!(v13:clos_exp)
  (v0:tra). closLang_exp_enc_aux' (clos_Tick v0 v13) = Tree 5
  [backend_common_tra_enc' v0; closLang_exp_enc_aux' v13]) /\ (!(v32:clos_exp
  list) (v23:num) (v12:num) (v0:tra). closLang_exp_enc_aux' (clos_Call v0 v12
  v23 v32) = Tree 6 [backend_common_tra_enc' v0; num_enc' v12; num_enc' v23;
  Tree 0 (closLang_exp_enc_aux_list' v32)]) /\ (!(v32:clos_exp list)
  (v22:clos_exp) (v11:num option) (v0:tra). closLang_exp_enc_aux' (clos_App
  v0 v11 v22 v32) = Tree 7 [backend_common_tra_enc' v0; option_enc' num_enc'
  v11; closLang_exp_enc_aux' v22; Tree 0 (closLang_exp_enc_aux_list' v32)])
  /\ (!(v4:clos_exp) (v31:num) (v21:(num list) option) (v11:num option)
  (v02:mlstring). closLang_exp_enc_aux' (clos_Fn v02 v11 v21 v31 v4) = Tree 8
  [backend_enc_dec_mlstring_enc' v02; option_enc' num_enc' v11; option_enc'
  (list_enc' num_enc') v21; num_enc' v31; closLang_exp_enc_aux' v4])
  /\ (!(v4:clos_exp) (v3:(num#clos_exp) list) (v21:(num list) option)
  (v11:num option) (v01:mlstring list). closLang_exp_enc_aux' (clos_Letrec
  v01 v11 v21 v3 v4) = Tree 9 [Tree 0 (MAP backend_enc_dec_mlstring_enc'
  v01); option_enc' num_enc' v11; option_enc' (list_enc' num_enc') v21; Tree
  0 (closLang_exp_enc_aux_list1' v3); closLang_exp_enc_aux' v4])
  /\ (!(v2:clos_exp list) (v1:clos_op) (v0:tra). closLang_exp_enc_aux'
  (clos_Op v0 v1 v2) = Tree 10 [backend_common_tra_enc' v0; closLang_op_enc'
  v1; Tree 0 (closLang_exp_enc_aux_list' v2)]) /\ closLang_exp_enc_aux_list'
  [] = [] /\ (!(t1:clos_exp list) (h:clos_exp). closLang_exp_enc_aux_list'
  (CONS h t1) = CONS (closLang_exp_enc_aux' h) (closLang_exp_enc_aux_list'
  t1)) /\ closLang_exp_enc_aux_list1' [] = [] /\ (!(t:(num#clos_exp) list)
  (p_2:clos_exp) (p_1:num). closLang_exp_enc_aux_list1' (CONS (p_1,p_2) t) =
  CONS (Tree 0 [num_enc' p_1; closLang_exp_enc_aux' p_2])
  (closLang_exp_enc_aux_list1' t))`,
  CHEAT_TAC));;

(* HOL4 backend_cvScript.sml:386-391: the definition *)

(* HOL4 backend_cvScript.sml:393: ML code, not ported *)

(* closLang_exp_enc_aux_pre and closLang_exp_enc_aux_list_pre and
   closLang_exp_enc_aux_list1_pre, which the next block uses, are made by ML
   code of the source; this is what HOL4 knows of it *)
let closLang_exp_enc_aux_pre_def = new_specification
  ["closLang_exp_enc_aux_pre"; "closLang_exp_enc_aux_list_pre";
  "closLang_exp_enc_aux_list1_pre"] (prove
 (`?(closLang_exp_enc_aux_pre':clos_exp->bool)
  (closLang_exp_enc_aux_list_pre':clos_exp list->bool)
  (closLang_exp_enc_aux_list1_pre':(num#clos_exp) list->bool).
  (!(v2:clos_exp). closLang_exp_enc_aux_pre' v2) /\ (!(v1:clos_exp list).
  closLang_exp_enc_aux_list_pre' v1) /\ (!(v:(num#clos_exp) list).
  closLang_exp_enc_aux_list1_pre' v)`,
  CHEAT_TAC));;

(* [cv_pre,local] *)
let closLang_exp_enc_aux_pre = prove
 (`(!v. closLang_exp_enc_aux_pre v) /\
   (!v. closLang_exp_enc_aux_list_pre v) /\
   (!v. closLang_exp_enc_aux_list1_pre v)`,
  CHEAT_TAC);;

(* [cv_inline,local] *)
let closLang_exp_enc_aux_thm = prove
 (`closLang_exp_enc' = closLang_exp_enc_aux /\
   MAP closLang_exp_enc' = closLang_exp_enc_aux_list /\
   MAP (pair_enc' num_enc' closLang_exp_enc') = closLang_exp_enc_aux_list1`,
  CHEAT_TAC);;

(* closLang val_approx encoding *)

(* HOL4 backend_cvScript.sml:417-419: ML code, not ported *)

(* HOL4 backend_cvScript.sml:421-425: the ML values that the definitions
   below antiquote *)

(* val_approx_enc_aux and val_approx_enc_aux_list, which the next block
   uses, are made by ML code of the source; this is what HOL4 knows of it *)
let val_approx_enc_aux_def = new_specification ["val_approx_enc_aux";
  "val_approx_enc_aux_list"] (prove
 (`?(val_approx_enc_aux':val_approx->num_tree)
  (val_approx_enc_aux_list':val_approx list->num_tree list). (!(v01:num)
  (v11:num). val_approx_enc_aux' (clos_known_ClosNoInline v01 v11) = Tree 0
  [num_enc' v01; num_enc' v11]) /\ (!(v01:num) (v11:num) (v2:clos_exp)
  (v3:num). val_approx_enc_aux' (clos_known_Clos v01 v11 v2 v3) = Tree 1
  [num_enc' v01; num_enc' v11; closLang_exp_enc' v2; num_enc' v3])
  /\ (!(v01:num) (v1:val_approx list). val_approx_enc_aux' (clos_known_Tuple
  v01 v1) = Tree 2 [num_enc' v01; Tree 0 (val_approx_enc_aux_list' v1)])
  /\ (!(v0:int). val_approx_enc_aux' (clos_known_Int v0) = Tree 3 [int_enc'
  v0]) /\ val_approx_enc_aux' clos_known_Other = Tree 4 []
  /\ val_approx_enc_aux' clos_known_Impossible = Tree 5 []
  /\ val_approx_enc_aux_list' [] = [] /\ (!(h:val_approx) (t:val_approx
  list). val_approx_enc_aux_list' (CONS h t) = CONS (val_approx_enc_aux' h)
  (val_approx_enc_aux_list' t))`,
  CHEAT_TAC));;

(* HOL4 backend_cvScript.sml:427-430: the definition *)

(* HOL4 backend_cvScript.sml:432: ML code, not ported *)

(* [cv_inline,local] *)
let val_approx_enc_aux_thm = prove
 (`clos_known_val_approx_enc' = val_approx_enc_aux /\
   MAP clos_known_val_approx_enc' = val_approx_enc_aux_list`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:443: ML code, not ported *)

(* HOL4 backend_cvScript.sml:445-447: ML code, not ported *)

(* ------------------------------------------------------------------------ *)

(* HOL4 backend_cvScript.sml:451-462: ML code, not ported *)

let split_at_pki_def,split_at_pki_ind = define_guess
  `(split_at_pki p k [] i acc = k (REVERSE acc) []) /\
   (split_at_pki p k (CONS h t) i acc =
      if p i h then k (REVERSE acc) (CONS h t) else split_at_pki p k t
          (i + (1:num)) (CONS h acc))`;;

(* [cv_inline] *)
let split_at_pki_thm = prove
 (`splitAtPki p k xs = split_at_pki p k (xs:'a list) 0 []`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:483-485: ML code, not ported *)

let map_pair_def,map_pair_ind = define_guess
  `(map_pair f g [] = []) /\
   (map_pair f g (CONS (x,y) xs) = CONS (f x,g y) (map_pair f g xs))`;;

(* [cv_inline] *)
let map_pair_thm = prove
 (`MAP (f ## g) = map_pair f g`,
  CHEAT_TAC);;

let max_var_exp_list_def = new_definition
  `max_var_exp_list ls = MAX_LIST (MAP (\x. max_var_exp x) ls)`;;

(* [local] *)
let max_var_exp_list_thm = prove
 (`max_var_exp_list ([]:('a word_exp) list) = 0 /\
   (!e (es:('a word_exp) list).
     max_var_exp_list (CONS e es) = MAX (max_var_exp e) (max_var_exp_list
       es))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:511-513: HOL4 computes this statement *)
let max_var_exp_eq = prove
 (`(!(num':num). max_var_exp (word_Var num') = num') /\ (!(exp:'a word_exp).
  max_var_exp (word_Load exp) = max_var_exp exp) /\ (!(wop:asm_binop) (ls:('a
  word_exp) list). max_var_exp (word_Op wop ls) = max_var_exp_list ls)
  /\ (!(sh:ast_shift) (exp2:'a word_exp) (exp1:'a word_exp). max_var_exp
  (word_Shift sh exp1 exp2) = MAX (max_var_exp exp1) (max_var_exp exp2))
  /\ (!(v:'a word). max_var_exp (word_Const v) = 0) /\ (!(v2:store_name).
  max_var_exp (word_Lookup v2) = 0) /\ max_var_exp_list [] = 0 /\ (!(e:'a
  word_exp) (es:('a word_exp) list). max_var_exp_list (CONS e es) = MAX
  (max_var_exp e) (max_var_exp_list es))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:515-517: ML code, not ported *)

let check_partial_col'_def = new_definition
  `check_partial_col' f xs t ft = check_partial_col (total_colour f) xs t ft`;;

let check_col'_def = new_definition
  `check_col' f t = check_col (total_colour f) t`;;

let check_clash_tree'_def = new_definition
  `check_clash_tree' f x live flive = check_clash_tree (total_colour f) x
  live flive`;;

let apply_nummap_key'_def = new_definition
  `apply_nummap_key' f = apply_nummap_key (total_colour f)`;;

let apply_nummaps_key'_def = new_definition
  `apply_nummaps_key' f = apply_nummaps_key (total_colour f)`;;

let apply_colour_imm'_def = new_definition
  `apply_colour_imm' f = apply_colour_imm (total_colour f)`;;

let apply_colour_exp'_def = new_definition
  `apply_colour_exp' f = apply_colour_exp (total_colour f)`;;

let apply_colour_exp'_list_def = new_definition
  `apply_colour_exp'_list f = MAP (\x. apply_colour_exp' f x)`;;

let apply_colour_inst'_def = new_definition
  `apply_colour_inst' f = apply_colour_inst (total_colour f)`;;

let apply_colour'_def = new_definition
  `apply_colour' f = apply_colour (total_colour f)`;;

(* HOL4 backend_cvScript.sml:559-569: ML code, not ported *)

(* HOL4 backend_cvScript.sml:571-575: the ML values that the definitions
   below antiquote *)

(* HOL4 backend_cvScript.sml:577: HOL4 computes this statement *)
let check_partial_col'_eq = prove
 (`check_partial_col' (colour:num spt) [] (t:1 spt) (ft:1 spt) = SOME (t,ft)
  /\ check_partial_col' colour (CONS (x:num) (xs:num list)) t ft = (match
  sptree_lookup x t with NONE -> (match sptree_lookup (total_colour colour x)
  ft with NONE -> check_partial_col' colour xs (sptree_insert x one t)
  (sptree_insert (total_colour colour x) one ft) | SOME v -> NONE) | SOME v1
  -> check_partial_col' colour xs t ft)`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:578: HOL4 computes this statement *)
let check_col'_eq = prove
 (`check_col' (colour:num spt) (t:'a spt) = (let names = MAP (total_colour
  colour o FST) (toAList t) in (if ALL_DISTINCT names then SOME (t,fromAList
  (MAP (\(x:num). (x,one)) names)) else NONE))`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:579: HOL4 computes this statement *)
let check_clash_tree'_eq = prove
 (`check_clash_tree' (colour:num spt) (reg_alloc_Delta (w:num list) (r:num
  list)) (live:1 spt) (flive:1 spt) = (match check_partial_col' colour w live
  flive with NONE -> NONE | SOME v -> (let del_w = numset_list_delete w live
  in (let fdel_w = numset_list_delete (MAP (total_colour colour) w) flive in
  check_partial_col' colour r del_w fdel_w))) /\ check_clash_tree' colour
  (reg_alloc_Set (t:1 spt)) live flive = check_col' colour t
  /\ check_clash_tree' colour (reg_alloc_Branch (topt:(1 spt) option)
  (t1:clash_tree) (t2:clash_tree)) live flive = (match check_clash_tree'
  colour t1 live flive with NONE -> NONE | SOME v1 -> (match v1 with
  (t1_out,ft1_out) -> (match check_clash_tree' colour t2 live flive with NONE
  -> NONE | SOME v -> (match v with (t2_out,ft2_out) -> (match topt with NONE
  -> check_partial_col' colour (MAP FST (toAList (difference t2_out t1_out)))
  t1_out ft1_out | SOME t -> check_col' colour t))))) /\ check_clash_tree'
  colour (reg_alloc_Seq t1 t2) live flive = (match check_clash_tree' colour
  t2 live flive with NONE -> NONE | SOME v -> (match v with (t2_out,ft2_out)
  -> check_clash_tree' colour t1 t2_out ft2_out))`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:580: HOL4 computes this statement *)
let apply_colour'_eq = prove
 (`apply_colour' (colour:num spt) word_Skip = word_Skip /\ apply_colour'
  colour (word_Move (pri:num) (ls:(num#num) list)) = word_Move pri (ZIP (MAP
  (total_colour colour o FST) ls) (MAP (total_colour colour o SND) ls))
  /\ apply_colour' colour (word_Inst (i:'a asm_inst)) = word_Inst
  (apply_colour_inst' colour i) /\ apply_colour' colour (word_Assign
  (num':num) (exp:'a word_exp)) = word_Assign (total_colour colour num')
  (apply_colour_exp' colour exp) /\ apply_colour' colour (word_Get num'
  (store:store_name)) = word_Get (total_colour colour num') store
  /\ apply_colour' colour (word_Store exp num') = word_Store
  (apply_colour_exp' colour exp) (total_colour colour num') /\ apply_colour'
  colour (word_Call (ret:(num list#(1 spt#1 spt)#'a word_prog#num#num)
  option) (dest:num option) (args:num list) (h:(num#'a word_prog#num#num)
  option)) = (let ret' = (match ret with NONE -> NONE | SOME v7 -> (match v7
  with (vs,v2) -> (match v2 with (cutset,v4) -> (match v4 with
  (ret_handler,v6) -> (match v6 with (l1,l2) -> SOME (MAP (total_colour
  colour) vs,apply_nummaps_key' colour cutset,apply_colour' colour
  ret_handler,(l1:num),l2)))))) in (let args' = MAP (total_colour colour)
  args in (let h' = (match h with NONE -> NONE | SOME v1 -> (match v1 with
  (v,v3) -> (match v3 with (prog,v5) -> (match v5 with (l1,l2) -> SOME
  (total_colour colour (v:num),apply_colour' colour prog,l1,l2))))) in
  word_Call ret' dest args' h'))) /\ apply_colour' colour (word_Seq (s1:'a
  word_prog) (s2:'a word_prog)) = word_Seq (apply_colour' colour s1)
  (apply_colour' colour s2) /\ apply_colour' colour (word_MustTerminate s1) =
  word_MustTerminate (apply_colour' colour s1) /\ apply_colour' colour
  (word_If (cmp:cmp) (r1:num) (ri:'a asm_reg_imm) (e2:'a word_prog) (e3:'a
  word_prog)) = word_If cmp (total_colour colour r1) (apply_colour_imm'
  colour ri) (apply_colour' colour e2) (apply_colour' colour e3)
  /\ apply_colour' colour (word_Install r1 (r2:num) (r3:num) (r4:num)
  (numset:1 spt#1 spt)) = word_Install (total_colour colour r1) (total_colour
  colour r2) (total_colour colour r3) (total_colour colour r4)
  (apply_nummaps_key' colour numset) /\ apply_colour' colour
  (word_CodeBufferWrite r1 r2) = word_CodeBufferWrite (total_colour colour
  r1) (total_colour colour r2) /\ apply_colour' colour (word_DataBufferWrite
  r1 r2) = word_DataBufferWrite (total_colour colour r1) (total_colour colour
  r2) /\ apply_colour' colour (word_FFI (ffi_index:mlstring) (ptr1:num)
  (len1:num) (ptr2:num) (len2:num) numset) = word_FFI ffi_index (total_colour
  colour ptr1) (total_colour colour len1) (total_colour colour ptr2)
  (total_colour colour len2) (apply_nummaps_key' colour numset)
  /\ apply_colour' colour (word_LocValue (r:num) l1) = word_LocValue
  (total_colour colour r) l1 /\ apply_colour' colour (word_Alloc num' numset)
  = word_Alloc (total_colour colour num') (apply_nummaps_key' colour numset)
  /\ apply_colour' colour (word_StoreConsts (a:num) (b1:num) (c:num) (d:num)
  (ws:(bool#'a word) list)) = word_StoreConsts (total_colour colour a)
  (total_colour colour b1) (total_colour colour c) (total_colour colour d) ws
  /\ apply_colour' colour (word_Raise num') = word_Raise (total_colour colour
  num') /\ apply_colour' colour (word_Return (num1:num) (nums:num list)) =
  word_Return (total_colour colour num1) (MAP (total_colour colour) nums)
  /\ apply_colour' colour word_Tick = word_Tick /\ apply_colour' colour
  (word_Set (n:store_name) exp) = word_Set n (apply_colour_exp' colour exp)
  /\ apply_colour' colour (word_OpCurrHeap (b:asm_binop) (n1:num) (n2:num)) =
  word_OpCurrHeap b (total_colour colour n1) (total_colour colour n2)
  /\ apply_colour' colour (word_ShareInst (op:memop) v exp) = word_ShareInst
  op (total_colour colour v) (apply_colour_exp' colour exp) /\ apply_colour'
  colour (word_Loop (names:1 spt) (body:'a word_prog) (exit_names:1 spt)) =
  word_Loop (apply_nummap_key' colour names) (apply_colour' colour body)
  (apply_nummap_key' colour exit_names) /\ apply_colour' colour (word_Break
  (v45:num)) = word_Break v45 /\ apply_colour' colour (word_Continue
  (v46:num)) = word_Continue v46`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:581: HOL4 computes this statement *)
let apply_colour_inst'_eq = prove
 (`apply_colour_inst' (colour:num spt) asm_Skip = asm_Skip
  /\ apply_colour_inst' colour (asm_Const (reg:num) (w:'a word)) = asm_Const
  (total_colour colour reg) w /\ apply_colour_inst' colour (asm_Arith
  (asm_Binop (bop:asm_binop) (r1:num) (r2:num) (ri:'a asm_reg_imm))) =
  asm_Arith (asm_Binop bop (total_colour colour r1) (total_colour colour r2)
  (apply_colour_imm' colour ri)) /\ apply_colour_inst' colour (asm_Arith
  (asm_Shift (shift':ast_shift) r1 r2 ri)) = asm_Arith (asm_Shift shift'
  (total_colour colour r1) (total_colour colour r2) (apply_colour_imm' colour
  ri)) /\ apply_colour_inst' colour (asm_Arith (asm_Div r1 r2 (r3:num))) =
  asm_Arith (asm_Div (total_colour colour r1) (total_colour colour r2)
  (total_colour colour r3)) /\ apply_colour_inst' colour (asm_Arith
  (asm_AddCarry r1 r2 r3 (r4:num))) = asm_Arith (asm_AddCarry (total_colour
  colour r1) (total_colour colour r2) (total_colour colour r3) (total_colour
  colour r4)) /\ apply_colour_inst' colour (asm_Arith (asm_AddOverflow r1 r2
  r3 r4)) = asm_Arith (asm_AddOverflow (total_colour colour r1) (total_colour
  colour r2) (total_colour colour r3) (total_colour colour r4))
  /\ apply_colour_inst' colour (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) =
  asm_Arith (asm_SubOverflow (total_colour colour r1) (total_colour colour
  r2) (total_colour colour r3) (total_colour colour r4))
  /\ apply_colour_inst' colour (asm_Arith (asm_LongMul r1 r2 r3 r4)) =
  asm_Arith (asm_LongMul (total_colour colour r1) (total_colour colour r2)
  (total_colour colour r3) (total_colour colour r4)) /\ apply_colour_inst'
  colour (asm_Arith (asm_LongDiv r1 r2 r3 r4 (r5:num))) = asm_Arith
  (asm_LongDiv (total_colour colour r1) (total_colour colour r2)
  (total_colour colour r3) (total_colour colour r4) (total_colour colour r5))
  /\ apply_colour_inst' colour (asm_Mem asm_Load (r:num) (Addr (a:num) w)) =
  asm_Mem asm_Load (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_Mem asm_Store r (Addr a w)) = asm_Mem
  asm_Store (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_Mem asm_Load32 r (Addr a w)) = asm_Mem
  asm_Load32 (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_Mem asm_Store32 r (Addr a w)) = asm_Mem
  asm_Store32 (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_Mem asm_Load8 r (Addr a w)) = asm_Mem
  asm_Load8 (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_Mem asm_Store8 r (Addr a w)) = asm_Mem
  asm_Store8 (total_colour colour r) (Addr (total_colour colour a) w)
  /\ apply_colour_inst' colour (asm_FP (FPLess r (f1:num) (f2:num))) = asm_FP
  (FPLess (total_colour colour r) f1 f2) /\ apply_colour_inst' colour (asm_FP
  (FPLessEqual r f1 f2)) = asm_FP (FPLessEqual (total_colour colour r) f1 f2)
  /\ apply_colour_inst' colour (asm_FP (FPEqual r f1 f2)) = asm_FP (FPEqual
  (total_colour colour r) f1 f2) /\ apply_colour_inst' colour (asm_FP
  (FPMovToReg r1 r2 (d:num))) = asm_FP (FPMovToReg (total_colour colour r1)
  (total_colour colour r2) d) /\ apply_colour_inst' colour (asm_FP
  (FPMovFromReg d r1 r2)) = asm_FP (FPMovFromReg d (total_colour colour r1)
  (total_colour colour r2)) /\ apply_colour_inst' colour (asm_Mem asm_Load16
  (v6:num) (Addr (v80:num) (v81:'a word))) = asm_Mem asm_Load16 v6 (Addr v80
  v81) /\ apply_colour_inst' colour (asm_Mem asm_Store16 v6 (Addr v80 v81)) =
  asm_Mem asm_Store16 v6 (Addr v80 v81) /\ apply_colour_inst' colour (asm_FP
  (FPAbs (v93:num) (v94:num))) = asm_FP (FPAbs v93 v94) /\ apply_colour_inst'
  colour (asm_FP (FPNeg (v95:num) (v96:num))) = asm_FP (FPNeg v95 v96)
  /\ apply_colour_inst' colour (asm_FP (FPSqrt (v97:num) (v98:num))) = asm_FP
  (FPSqrt v97 v98) /\ apply_colour_inst' colour (asm_FP (FPAdd (v99:num)
  (v100:num) (v101:num))) = asm_FP (FPAdd v99 v100 v101)
  /\ apply_colour_inst' colour (asm_FP (FPSub (v102:num) (v103:num)
  (v104:num))) = asm_FP (FPSub v102 v103 v104) /\ apply_colour_inst' colour
  (asm_FP (FPMul (v105:num) (v106:num) (v107:num))) = asm_FP (FPMul v105 v106
  v107) /\ apply_colour_inst' colour (asm_FP (FPDiv (v108:num) (v109:num)
  (v110:num))) = asm_FP (FPDiv v108 v109 v110) /\ apply_colour_inst' colour
  (asm_FP (FPFma (v111:num) (v112:num) (v113:num))) = asm_FP (FPFma v111 v112
  v113) /\ apply_colour_inst' colour (asm_FP (FPMov (v114:num) (v115:num))) =
  asm_FP (FPMov v114 v115) /\ apply_colour_inst' colour (asm_FP (FPToInt
  (v122:num) (v123:num))) = asm_FP (FPToInt v122 v123) /\ apply_colour_inst'
  colour (asm_FP (FPFromInt (v124:num) (v125:num))) = asm_FP (FPFromInt v124
  v125)`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:582: HOL4 computes this statement *)
let apply_colour_imm'_eq = prove
 (`apply_colour_imm' (colour:num spt) (asm_Reg (n:num)) = asm_Reg
  (total_colour colour n) /\ apply_colour_imm' colour (asm_Imm (v3:'a word))
  = asm_Imm v3`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:583: HOL4 computes this statement *)
let apply_colour_nummap_key'_eq = prove
 (`apply_nummap_key' (colour:num spt) (names:'a spt) = fromAList (MAP
  (\((x:num),(y:'a)). (total_colour colour x,y)) (toAList names))`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:584: HOL4 computes this statement *)
let apply_colour_nummaps_key'_eq = prove
 (`apply_nummaps_key' (colour:num spt) (names:'a spt#'b spt) = (fromAList
  (MAP (\((x:num),(y1:'a)). (total_colour colour x,y1)) (toAList (FST
  names))),fromAList (MAP (\((x:num),(y:'b)). (total_colour colour x,y))
  (toAList (SND names))))`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:585-588: HOL4 computes this statement *)
let apply_colour_exp'_eq = prove
 (`apply_colour_exp' (colour:num spt) (word_Var (num':num)) = word_Var
  (total_colour colour num') /\ apply_colour_exp' colour (word_Load (exp:'a
  word_exp)) = word_Load (apply_colour_exp' colour exp) /\ apply_colour_exp'
  colour (word_Op (wop:asm_binop) (ls:('a word_exp) list)) = word_Op wop
  (apply_colour_exp'_list colour ls) /\ apply_colour_exp' colour (word_Shift
  (sh:ast_shift) exp (nexp:'a word_exp)) = word_Shift sh (apply_colour_exp'
  colour exp) (apply_colour_exp' colour nexp) /\ apply_colour_exp' colour
  (word_Const (v2:'a word)) = word_Const v2 /\ apply_colour_exp' colour
  (word_Lookup (v4:store_name)) = word_Lookup v4 /\ apply_colour_exp'_list
  (f:num spt) [] = [] /\ apply_colour_exp'_list f (CONS (h:'a word_exp)
  (t:('a word_exp) list)) = CONS (apply_colour_exp' f h)
  (apply_colour_exp'_list f t)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:590-591: the ML values that the definitions
   below antiquote *)

let every_stack_var'_def = new_definition
  `every_stack_var' m = every_stack_var (\n. m <= (n:num))`;;

let every_name'_def = new_definition
  `every_name' m = every_name (\n. m <= (n:num))`;;

(* HOL4 backend_cvScript.sml:601: ML code, not ported *)

(* HOL4 backend_cvScript.sml:603-605: ML code, not ported *)

(* HOL4 backend_cvScript.sml:607: HOL4 computes this statement *)
let every_stack_var'_eq = prove
 (`(every_stack_var' (m:num) (word_FFI (ffi_index:mlstring) (cptr:num)
  (clen:num) (ptr:num) (len:num) (names1:1 spt#1 spt)) <=> every_name' m
  names1) /\ (every_stack_var' m (word_Install (v0:num) (v13:num) (v2:num)
  (v31:num) names1) <=> every_name' m names1) /\ (every_stack_var' m
  (word_Call (ret:(num list#(1 spt#1 spt)#'a word_prog#num#num) option)
  (dest:num option) (args:num list) (h:(num#'a word_prog#num#num) option))
  <=> (match ret with NONE -> T | SOME v6 -> (match v6 with (v7,v8) -> (match
  v8 with (v9,v10) -> (match v10 with (v11,v12) -> every_name' m v9
  /\ every_stack_var' m v11 /\ (match h with NONE -> T | SOME v1 -> (match v1
  with (v2,v3) -> (match v3 with (v4,v5) -> every_stack_var' m v4))))))))
  /\ (every_stack_var' m (word_Alloc (num':num) (numset:1 spt#1 spt)) <=>
  every_name' m numset) /\ (every_stack_var' m (word_MustTerminate (s1:'a
  word_prog)) <=> every_stack_var' m s1) /\ (every_stack_var' m (word_Seq s1
  (s2:'a word_prog)) <=> every_stack_var' m s1 /\ every_stack_var' m s2)
  /\ (every_stack_var' m (word_If (cmp:cmp) (r1:num) (ri:'a asm_reg_imm)
  (e2:'a word_prog) (e3:'a word_prog)) <=> every_stack_var' m e2
  /\ every_stack_var' m e3) /\ (every_stack_var' m (word_Loop (names:1 spt)
  (body:'a word_prog) (exit_names:1 spt)) <=> every_stack_var' m body)
  /\ (every_stack_var' m word_Skip <=> T) /\ (every_stack_var' m (word_Move
  (v14:num) (v15:(num#num) list)) <=> T) /\ (every_stack_var' m (word_Inst
  (v16:'a asm_inst)) <=> T) /\ (every_stack_var' m (word_Assign (v17:num)
  (v18:'a word_exp)) <=> T) /\ (every_stack_var' m (word_Get (v19:num)
  (v20:store_name)) <=> T) /\ (every_stack_var' m (word_Set (v21:store_name)
  (v22:'a word_exp)) <=> T) /\ (every_stack_var' m (word_Store (v23:'a
  word_exp) (v24:num)) <=> T) /\ (every_stack_var' m (word_StoreConsts
  (v42:num) (v43:num) (v44:num) (v45:num) (v46:(bool#'a word) list)) <=> T)
  /\ (every_stack_var' m (word_Raise (v47:num)) <=> T) /\ (every_stack_var' m
  (word_Return (v48:num) (v49:num list)) <=> T) /\ (every_stack_var' m
  (word_Break (v50:num)) <=> T) /\ (every_stack_var' m (word_Continue
  (v51:num)) <=> T) /\ (every_stack_var' m word_Tick <=> T)
  /\ (every_stack_var' m (word_OpCurrHeap (v52:asm_binop) (v53:num)
  (v54:num)) <=> T) /\ (every_stack_var' m (word_LocValue (v55:num)
  (v56:num)) <=> T) /\ (every_stack_var' m (word_CodeBufferWrite (v62:num)
  (v63:num)) <=> T) /\ (every_stack_var' m (word_DataBufferWrite (v64:num)
  (v65:num)) <=> T) /\ (every_stack_var' m (word_ShareInst (v72:memop)
  (v73:num) (v74:'a word_exp)) <=> T)`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:608: HOL4 computes this statement *)
let every_name'_eq = prove
 (`every_name' (m:num) (t:1 spt#1 spt) <=> ALL (\(n:num). m <= n) (MAP FST
  (toAList (FST t))) /\ ALL (\(n:num). m <= n) (MAP FST (toAList (SND t)))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:610-612: HOL4 computes this statement *)
let oracle_colour_ok_eq = prove
 (`!(k:num) (col_opt:(num spt) option) (tree:clash_tree) (prog:'a word_prog)
  (ls:(num#num) list). oracle_colour_ok k col_opt tree prog ls = (match
  col_opt with NONE -> NONE | SOME col -> (if every_even_colour col
  /\ ~(check_clash_tree' col tree LN LN = NONE) then (let prog =
  apply_colour' col prog in (if every_stack_var' (2 * k) prog /\ ALL
  (\((x:num),(y:num)). ~(total_colour col x = total_colour col y)) ls then
  SOME prog else NONE)) else NONE))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:614: ML code, not ported *)

(* HOL4 backend_cvScript.sml:616: ML code, not ported *)

(* HOL4 backend_cvScript.sml:618: ML code, not ported *)
(* check_partial_col'_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let check_partial_col'_pre_def = new_specification
  ["check_partial_col'_pre"] (prove
 (`?(check_partial_col'_pre':num spt->num list->1 spt->1 spt->bool).
  !(colour:num spt) (v:num list) (t:1 spt) (ft:1 spt).
  check_partial_col'_pre' colour v t ft`,
  CHEAT_TAC));;

(* [cv_pre] *)
let check_partial_col'_pre = prove
 (`!colour v t ft. check_partial_col'_pre colour v t ft`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:625: ML code, not ported *)
(* check_clash_tree'_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let check_clash_tree'_pre_def = new_specification
  ["check_clash_tree'_pre"] (prove
 (`?(check_clash_tree'_pre':num spt->clash_tree->1 spt->1 spt->bool).
  !(colour:num spt) (v:clash_tree) (live:1 spt) (flive:1 spt).
  check_clash_tree'_pre' colour v live flive`,
  CHEAT_TAC));;

(* [cv_pre] *)
let check_clash_tree'_pre = prove
 (`!colour v live flive. check_clash_tree'_pre colour v live flive`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:632-633: ML code, not ported *)

let get_reads_exp_list_def = new_definition
  `get_reads_exp_list xs = FLAT (MAP (\a. get_reads_exp a) xs)`;;

(* [local] *)
let get_reads_exp_list_thm = prove
 (`get_reads_exp_list ([]:('a word_exp) list) = [] /\
   (!x (xs:('a word_exp) list).
     get_reads_exp_list (CONS x xs) = APPEND (get_reads_exp x)
       (get_reads_exp_list xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:647-649: HOL4 computes this statement *)
let get_reads_exp_eq = prove
 (`(!(num':num). get_reads_exp (word_Var num') = [num']) /\ (!(exp:'a
  word_exp). get_reads_exp (word_Load exp) = get_reads_exp exp)
  /\ (!(wop:asm_binop) (ls:('a word_exp) list). get_reads_exp (word_Op wop
  ls) = get_reads_exp_list ls) /\ (!(sh:ast_shift) (nexp:'a word_exp) (exp:'a
  word_exp). get_reads_exp (word_Shift sh exp nexp) = APPEND (get_reads_exp
  exp) (get_reads_exp nexp)) /\ (!(v:'a word). get_reads_exp (word_Const v) =
  []) /\ (!(v2:store_name). get_reads_exp (word_Lookup v2) = [])
  /\ get_reads_exp_list [] = [] /\ (!(x:'a word_exp) (xs:('a word_exp) list).
  get_reads_exp_list (CONS x xs) = APPEND (get_reads_exp x)
  (get_reads_exp_list xs))`,
  CHEAT_TAC);;


let get_live_exps_def = new_definition
  `get_live_exps ls = big_union (MAP (\a. get_live_exp a) ls)`;;

(* [local] *)
let get_live_exps_thm = prove
 (`get_live_exps ([]:('a word_exp) list) = LN /\
   get_live_exps (CONS x (xs:('a word_exp) list)) = sptree_union
     (get_live_exp x) (get_live_exps xs)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:663-666: HOL4 computes this statement *)
(* [local] *)
let get_live_exp_eq = prove
 (`(!(num':num). get_live_exp (word_Var num') = sptree_insert num' one LN)
  /\ (!(exp:'a word_exp). get_live_exp (word_Load exp) = get_live_exp exp)
  /\ (!(wop:asm_binop) (ls:('a word_exp) list). get_live_exp (word_Op wop ls)
  = get_live_exps ls) /\ (!(sh:ast_shift) (nexp:'a word_exp) (exp:'a
  word_exp). get_live_exp (word_Shift sh exp nexp) = sptree_union
  (get_live_exp exp) (get_live_exp nexp)) /\ (!(v:'a word). get_live_exp
  (word_Const v) = LN) /\ (!(v2:store_name). get_live_exp (word_Lookup v2) =
  LN) /\ get_live_exps [] = LN /\ (!(xs:('a word_exp) list) (x:'a word_exp).
  get_live_exps (CONS x xs) = sptree_union (get_live_exp x) (get_live_exps
  xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:668: ML code, not ported *)

(* word_alloc_get_live_exp_pre and get_live_exps_pre, which the next block
   uses, are made by ML code of the source; this is what HOL4 knows of it *)
let word_alloc_get_live_exp_pre_def = new_specification
  ["word_alloc_get_live_exp_pre"; "get_live_exps_pre"] (prove
 (`?(word_alloc_get_live_exp_pre':'a word_exp->bool) (get_live_exps_pre':('a
  word_exp) list->bool). (!(v1:'a word_exp). word_alloc_get_live_exp_pre' v1)
  /\ (!(v:('a word_exp) list). get_live_exps_pre' v)`,
  CHEAT_TAC));;

(* [cv_pre] *)
let word_alloc_get_live_exp_pre = prove
 (`(!(v:'a word_exp). word_alloc_get_live_exp_pre v) /\
   (!(v:('a word_exp) list). get_live_exps_pre v)`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:677-678: ML code, not ported *)

let pull_exp_list_def = new_definition
  `pull_exp_list ls = MAP (\a. pull_exp a) ls`;;

(* [local] *)
let pull_exp_list_thm = prove
 (`pull_exp_list ([]:('a word_exp) list) = [] /\
   (!x (xs:('a word_exp) list).
     pull_exp_list (CONS x xs) = CONS (pull_exp x) (pull_exp_list xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:692-694: HOL4 computes this statement *)
let pull_exp_eq = prove
 (`(!(ls:('a word_exp) list). pull_exp (word_Op asm_Sub ls) = (let new_ls =
  pull_exp_list ls in convert_sub new_ls)) /\ pull_exp (word_Op asm_Add []) =
  op_consts asm_Add /\ pull_exp (word_Op asm_And []) = op_consts asm_And
  /\ pull_exp (word_Op asm_Or []) = op_consts asm_Or /\ pull_exp (word_Op
  asm_Xor []) = op_consts asm_Xor /\ (!(x:'a word_exp). pull_exp (word_Op
  asm_Add [x]) = pull_exp x) /\ (!(x:'a word_exp). pull_exp (word_Op asm_And
  [x]) = pull_exp x) /\ (!(x:'a word_exp). pull_exp (word_Op asm_Or [x]) =
  pull_exp x) /\ (!(x:'a word_exp). pull_exp (word_Op asm_Xor [x]) = pull_exp
  x) /\ (!(v25:('a word_exp) list) (v24:'a word_exp) (v18:'a word_exp).
  pull_exp (word_Op asm_Add (CONS v18 (CONS v24 v25))) = (let new_ls =
  pull_exp_list (CONS v18 (CONS v24 v25)) in (let pull_ls = pull_ops asm_Add
  new_ls [] in optimize_consts asm_Add pull_ls))) /\ (!(v37:('a word_exp)
  list) (v36:'a word_exp) (v30:'a word_exp). pull_exp (word_Op asm_And (CONS
  v30 (CONS v36 v37))) = (let new_ls = pull_exp_list (CONS v30 (CONS v36
  v37)) in (let pull_ls = pull_ops asm_And new_ls [] in optimize_consts
  asm_And pull_ls))) /\ (!(v49:('a word_exp) list) (v48:'a word_exp) (v42:'a
  word_exp). pull_exp (word_Op asm_Or (CONS v42 (CONS v48 v49))) = (let
  new_ls = pull_exp_list (CONS v42 (CONS v48 v49)) in (let pull_ls = pull_ops
  asm_Or new_ls [] in optimize_consts asm_Or pull_ls))) /\ (!(v61:('a
  word_exp) list) (v60:'a word_exp) (v54:'a word_exp). pull_exp (word_Op
  asm_Xor (CONS v54 (CONS v60 v61))) = (let new_ls = pull_exp_list (CONS v54
  (CONS v60 v61)) in (let pull_ls = pull_ops asm_Xor new_ls [] in
  optimize_consts asm_Xor pull_ls))) /\ (!(exp:'a word_exp). pull_exp
  (word_Load exp) = word_Load (pull_exp exp)) /\ (!(shift':ast_shift)
  (nexp:'a word_exp) (exp:'a word_exp). pull_exp (word_Shift shift' exp nexp)
  = word_Shift shift' (pull_exp exp) (pull_exp nexp)) /\ (!(v:'a word).
  pull_exp (word_Const v) = word_Const v) /\ (!(v1:num). pull_exp (word_Var
  v1) = word_Var v1) /\ (!(v2:store_name). pull_exp (word_Lookup v2) =
  word_Lookup v2) /\ pull_exp_list [] = [] /\ (!(x:'a word_exp) (xs:('a
  word_exp) list). pull_exp_list (CONS x xs) = CONS (pull_exp x)
  (pull_exp_list xs))`,
  CHEAT_TAC);;

let flatten_exp_list_def = new_definition
  `flatten_exp_list ls = MAP (\a. flatten_exp a) ls`;;

(* [local] *)
let flatten_exp_list_thm = prove
 (`flatten_exp_list ([]:('a word_exp) list) = [] /\
   (!x (xs:('a word_exp) list).
     flatten_exp_list (CONS x xs) = CONS (flatten_exp x) (flatten_exp_list
       xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:708-710: HOL4 computes this statement *)
let flatten_exp_eq = prove
 (`(!(exps:('a word_exp) list). flatten_exp (word_Op asm_Sub exps) = word_Op
  asm_Sub (flatten_exp_list exps)) /\ flatten_exp (word_Op asm_Add []) =
  op_consts asm_Add /\ flatten_exp (word_Op asm_And []) = op_consts asm_And
  /\ flatten_exp (word_Op asm_Or []) = op_consts asm_Or /\ flatten_exp
  (word_Op asm_Xor []) = op_consts asm_Xor /\ (!(x:'a word_exp). flatten_exp
  (word_Op asm_Add [x]) = flatten_exp x) /\ (!(x:'a word_exp). flatten_exp
  (word_Op asm_And [x]) = flatten_exp x) /\ (!(x:'a word_exp). flatten_exp
  (word_Op asm_Or [x]) = flatten_exp x) /\ (!(x:'a word_exp). flatten_exp
  (word_Op asm_Xor [x]) = flatten_exp x) /\ (!(x:'a word_exp) (v23:('a
  word_exp) list) (v22:'a word_exp). flatten_exp (word_Op asm_Add (CONS x
  (CONS v22 v23))) = word_Op asm_Add [flatten_exp (word_Op asm_Add (CONS v22
  v23)); flatten_exp x]) /\ (!(x:'a word_exp) (v33:('a word_exp) list)
  (v32:'a word_exp). flatten_exp (word_Op asm_And (CONS x (CONS v32 v33))) =
  word_Op asm_And [flatten_exp (word_Op asm_And (CONS v32 v33)); flatten_exp
  x]) /\ (!(x:'a word_exp) (v43:('a word_exp) list) (v42:'a word_exp).
  flatten_exp (word_Op asm_Or (CONS x (CONS v42 v43))) = word_Op asm_Or
  [flatten_exp (word_Op asm_Or (CONS v42 v43)); flatten_exp x]) /\ (!(x:'a
  word_exp) (v53:('a word_exp) list) (v52:'a word_exp). flatten_exp (word_Op
  asm_Xor (CONS x (CONS v52 v53))) = word_Op asm_Xor [flatten_exp (word_Op
  asm_Xor (CONS v52 v53)); flatten_exp x]) /\ (!(exp:'a word_exp).
  flatten_exp (word_Load exp) = word_Load (flatten_exp exp))
  /\ (!(shift':ast_shift) (nexp:'a word_exp) (exp:'a word_exp). flatten_exp
  (word_Shift shift' exp nexp) = word_Shift shift' (flatten_exp exp)
  (flatten_exp nexp)) /\ (!(v:'a word). flatten_exp (word_Const v) =
  word_Const v) /\ (!(v1:num). flatten_exp (word_Var v1) = word_Var v1)
  /\ (!(v2:store_name). flatten_exp (word_Lookup v2) = word_Lookup v2)
  /\ flatten_exp_list [] = [] /\ (!(x:'a word_exp) (xs:('a word_exp) list).
  flatten_exp_list (CONS x xs) = CONS (flatten_exp x) (flatten_exp_list xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:712: ML code, not ported *)

let lookup_listCmp_def = new_definition
  `lookup_listCmp = balanced_map_lookup listCmp`;;

(* HOL4 backend_cvScript.sml:718: ML code, not ported *)

(* HOL4 backend_cvScript.sml:720-722: the ML values that the definitions
   below antiquote *)

(* HOL4 backend_cvScript.sml:724: ML code, not ported *)
(* lookup_listCmp_pre, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let lookup_listCmp_pre_def = new_specification ["lookup_listCmp_pre"] (prove
 (`?(lookup_listCmp_pre':num list->(num list,'a)balanced_map->bool). !(k:num
  list) (v:(num list,'a)balanced_map). lookup_listCmp_pre' k v`,
  CHEAT_TAC));;

(* [cv_pre] *)
let lookup_listCmp_pre = prove
 (`!k v. lookup_listCmp_pre k v`,
  CHEAT_TAC);;

let insert_listCmp_def = new_definition
  `insert_listCmp = balanced_map_insert listCmp`;;

(* HOL4 backend_cvScript.sml:735-737: the ML values that the definitions
   below antiquote *)

(* HOL4 backend_cvScript.sml:739-741: ML code, not ported *)

(* HOL4 backend_cvScript.sml:743-745: ML code, not ported *)

(* HOL4 backend_cvScript.sml:747: ML code, not ported *)
(* insert_listCmp_pre, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let insert_listCmp_pre_def = new_specification ["insert_listCmp_pre"] (prove
 (`?(insert_listCmp_pre':num list->'a->(num list,'a)balanced_map->bool).
  !(k:num list) (v:'a) (t:(num list,'a)balanced_map). insert_listCmp_pre' k v
  t`,
  CHEAT_TAC));;

(* [cv_pre] *)
let insert_listCmp_pre = prove
 (`!k v t. insert_listCmp_pre k v t`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:754-794: ML code, not ported *)

(* HOL4 backend_cvScript.sml:796: ML code, not ported *)
(* word_cse_word_cse_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let word_cse_word_cse_pre_def = new_specification
  ["word_cse_word_cse_pre"] (prove
 (`?(word_cse_word_cse_pre':knowledge->'a word_prog->bool). !(data:knowledge)
  (v:'a word_prog). word_cse_word_cse_pre' data v`,
  CHEAT_TAC));;

(* [cv_pre,local] *)
let word_cse_word_cse_pre = prove
 (`!data v. word_cse_word_cse_pre data v`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:804: ML code, not ported *)

(* HOL4 backend_cvScript.sml:806-809: ML code, not ported *)

let ssa_cc_trans_exp_list_def = new_definition
  `ssa_cc_trans_exp_list t = MAP (\a. ssa_cc_trans_exp t a)`;;

(* [local] *)
let list_thm = prove
 (`(!t. ssa_cc_trans_exp_list t ([]:('a word_exp) list) = []) /\
   (!x (xs:('a word_exp) list) t.
     ssa_cc_trans_exp_list t (CONS x xs) = CONS (ssa_cc_trans_exp t x)
       (ssa_cc_trans_exp_list t xs))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:823-825: HOL4 computes this statement *)
let ssa_cc_trans_exp_eq = prove
 (`(!(t:num spt) (num':num). ssa_cc_trans_exp t (word_Var num') = word_Var
  (option_lookup t num')) /\ (!(t:num spt) (exp:'a word_exp).
  ssa_cc_trans_exp t (word_Load exp) = word_Load (ssa_cc_trans_exp t exp))
  /\ (!(wop:asm_binop) (t:num spt) (ls:('a word_exp) list). ssa_cc_trans_exp
  t (word_Op wop ls) = word_Op wop (ssa_cc_trans_exp_list t ls)) /\ (!(t:num
  spt) (sh:ast_shift) (nexp:'a word_exp) (exp:'a word_exp). ssa_cc_trans_exp
  t (word_Shift sh exp nexp) = word_Shift sh (ssa_cc_trans_exp t exp)
  (ssa_cc_trans_exp t nexp)) /\ (!(v2:'a word) (t:num spt). ssa_cc_trans_exp
  t (word_Const v2) = word_Const v2) /\ (!(v4:store_name) (t:num spt).
  ssa_cc_trans_exp t (word_Lookup v4) = word_Lookup v4) /\ (!(t:num spt).
  ssa_cc_trans_exp_list t [] = []) /\ (!(x:'a word_exp) (xs:('a word_exp)
  list) (t:num spt). ssa_cc_trans_exp_list t (CONS x xs) = CONS
  (ssa_cc_trans_exp t x) (ssa_cc_trans_exp_list t xs))`,
  CHEAT_TAC);;

let const_fp_exp_list_def = new_definition
  `const_fp_exp_list ls cs = MAP (\a. const_fp_exp a cs) ls`;;

(* list_thm[local] *)
let backend_cv_list_thm = prove
 (`(!cs. const_fp_exp_list ([]:('a word_exp) list) cs = []) /\
   (!x (xs:('a word_exp) list) cs.
     const_fp_exp_list (CONS x xs) cs = CONS (const_fp_exp x cs)
       (const_fp_exp_list xs cs))`,
  CHEAT_TAC);;

let const_fp_exp_eq =
  SIMP_RULE [GSYM const_fp_exp_list_def] (end_itlist CONJ (CONJUNCTS (CONJ
  const_fp_exp_def backend_cv_list_thm)));;

(* HOL4 backend_cvScript.sml:843-847: ML code, not ported *)

(* HOL4 backend_cvScript.sml:849: ML code, not ported *)

(* word_simp_push_out_if_aux_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let word_simp_push_out_if_aux_pre_def = new_specification
  ["word_simp_push_out_if_aux_pre"] (prove
 (`?(word_simp_push_out_if_aux_pre':'a word_prog->bool). !(p:'a word_prog).
  word_simp_push_out_if_aux_pre' p`,
  CHEAT_TAC));;

(* [cv_pre] *)
let word_simp_push_out_if_aux_pre = prove
 (`!p. word_simp_push_out_if_aux_pre p`,
  CHEAT_TAC);;
(* HOL4 backend_cvScript.sml:857: ML code, not ported *)

(* HOL4 backend_cvScript.sml:859: ML code, not ported *)

let adjust_vars_def,adjust_vars_ind = define_guess
  `(adjust_vars [] = []) /\
   (adjust_vars (CONS x xs) = CONS (adjust_var x) (adjust_vars xs))`;;

let to_adjust_vars = prove
 (`MAP adjust_var = adjust_vars`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:872-881: ML code, not ported *)

let get_words_def,get_words_ind = define_guess
  `get_words x1 =
   match x1 with
     [] -> []
   | CONS (_,word_Word w) ws -> CONS w (get_words ws)
   | CONS _ ws -> CONS (n2w 0) (get_words ws)`;;

let to_get_words = prove
 (`MAP (get_Word o SND) ws = get_words ws`,
  CHEAT_TAC);;

let map_compile_part_def,map_compile_part_ind = define_guess
  `(map_compile_part c [] = []) /\
   (map_compile_part c (CONS p ps) = CONS (data_to_word_compile_part c p)
    (map_compile_part c ps))`;;

let to_map_compile_part = prove
 (`!ps. MAP (data_to_word_compile_part c) ps = map_compile_part c ps`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:907-911: ML code, not ported *)

(* HOL4 backend_cvScript.sml:913-914: ML code, not ported *)

let sort_canonize_def = new_definition
  `sort_canonize (ls:(num#num#num)list) =
     sort ((\(p1,x1,y1) (p2,x2,y2). if x1 = x2 then (if y1 = y2 then p1 <
       p2 else y1 < y2) else x1 < x2)) ls`;;

let merge_tail_canonize_def = new_definition
  `merge_tail_canonize b (ls:(num#num#num)list) accl accr =
     merge_tail b ((\(p1,x1,y1) (p2,x2,y2). if x1 = x2 then (if y1 = y2
       then p1 < p2 else y1 < y2) else x1 < x2)) ls accl accr`;;

(* HOL4 backend_cvScript.sml:926-929: ML code, not ported *)

(* HOL4 backend_cvScript.sml:931: ML code, not ported *)

(* merge_tail_canonize_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let merge_tail_canonize_pre_def = new_specification
  ["merge_tail_canonize_pre"] (prove
 (`?(merge_tail_canonize_pre':bool->(num#num#num) list->(num#num#num)
  list->(num#num#num) list->bool). !(negate':bool) (v0:(num#num#num) list)
  (v:(num#num#num) list) (acc:(num#num#num) list). merge_tail_canonize_pre'
  negate' v0 v acc`,
  CHEAT_TAC));;

(* [cv_pre] *)
let merge_tail_canonize_pre = prove
 (`!negate' v0 v acc. merge_tail_canonize_pre negate' v0 v acc`,
  CHEAT_TAC);;

let mergesortN_tail_canonize_def = new_definition
  `mergesortN_tail_canonize b n (ls:(num#num#num)list) =
     mergesortN_tail b ((\(p1,x1,y1) (p2,x2,y2). if x1 = x2 then (if y1 =
       y2 then p1 < p2 else y1 < y2) else x1 < x2)) n ls`;;

(* HOL4 backend_cvScript.sml:951-954: ML code, not ported *)

(* [local] *)
let c2b_b2c = prove
 (`c2b (b2c b) = b`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:963: ML code, not ported *)

(* HOL4 backend_cvScript.sml:965-973: a proof *)

(* mergesortN_tail_canonize_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let mergesortN_tail_canonize_pre_def = new_specification
  ["mergesortN_tail_canonize_pre"] (prove
 (`?(mergesortN_tail_canonize_pre':bool->num->(num#num#num) list->bool).
  !(negate':bool) (n:num) (l:(num#num#num) list).
  mergesortN_tail_canonize_pre' negate' n l`,
  CHEAT_TAC));;

(* [cv_pre] *)
let mergesortN_tail_canonize_pre = prove
 (`!negate' n l. mergesortN_tail_canonize_pre negate' n l`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:984: ML code, not ported *)

(* HOL4 backend_cvScript.sml:986: ML code, not ported *)

(* HOL4 backend_cvScript.sml:988: ML code, not ported *)

(* HOL4 backend_cvScript.sml:990-995: ML code, not ported *)

(* [local] *)
let eq_toChar = prove
 (`!n. n < 16 ==> EL n "0123456789ABCDEF" = toChar n`,
  CHEAT_TAC);;

let byte_to_string_eq_toChar_toChar = prove
 (`byte_to_string b =
     implode (CONS (CHR 48) (CONS (CHR 120) (CONS (toChar (w2n b DIV 16))
                              (CONS (toChar (w2n b MOD 16)) []))))`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:1016: ML code, not ported *)
(* export_byte_to_string_pre, which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let export_byte_to_string_pre_def = new_specification
  ["export_byte_to_string_pre"] (prove
 (`?(export_byte_to_string_pre':8 word->bool). !(b:8 word).
  export_byte_to_string_pre' b`,
  CHEAT_TAC));;

(* [cv_pre] *)
let export_byte_to_string_pre = prove
 (`!b. export_byte_to_string_pre b`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:1027: ML code, not ported *)

let chunks16_def,chunks16_ind = define_guess
  `chunks16 f xs =
     match xs with
       [] -> misc_Nil
     | (CONS x0 (CONS x1 (CONS x2 (CONS x3 (CONS x4 (CONS x5 (CONS x6 (CONS
       x7 (CONS x8 (CONS x9 (CONS x10 (CONS x11 (CONS x12 (CONS x13 (CONS x14
       (CONS x15 ys)))))))))))))))) ->
          SmartAppend
            (f [x0; x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13;
              x14; x15])
            (chunks16 f ys)
     | other -> f other`;;

let split16_eq_chunks16 = prove
 (`!f xs. split16 f xs = chunks16 f xs`,
  CHEAT_TAC);;

let comma_cat_byte_to_string_def,comma_cat_byte_to_string_ind = define_guess
  `comma_cat_byte_to_string x =
    match x with
      [] -> [newl_strlit]
    | [x] -> [byte_to_string x; newl_strlit]
    | (CONS x xs) -> CONS (byte_to_string x) (CONS comm_strlit
      (comma_cat_byte_to_string xs))`;;

let comma_cat_word_to_string_def,comma_cat_word_to_string_ind = define_guess
  `comma_cat_word_to_string x =
    match x with
      [] -> [newl_strlit]
    | [x] -> [word_to_string x; newl_strlit]
    | (CONS x xs) -> CONS (word_to_string x) (CONS comm_strlit
      (comma_cat_word_to_string xs))`;;

(* HOL4 backend_cvScript.sml:1069-1073: ML code, not ported *)

let to_comma_cat_byte_to_string = prove
 (`!xs. comma_cat byte_to_string xs =
        comma_cat_byte_to_string xs`,
  CHEAT_TAC);;

let to_comma_cat_word_to_string = prove
 (`!xs. comma_cat word_to_string xs =
        comma_cat_word_to_string xs`,
  CHEAT_TAC);;

let words_line_byte_def = new_definition
  `words_line_byte word_directive ls =
     misc_List (CONS word_directive (comma_cat_byte_to_string ls))`;;

let words_line_word_def = new_definition
  `words_line_word word_directive ls =
     misc_List (CONS word_directive (comma_cat_word_to_string ls))`;;

(* HOL4 backend_cvScript.sml:1107-1108: ML code, not ported *)

let to_words_line_byte = prove
 (`words_line wd byte_to_string = words_line_byte wd`,
  CHEAT_TAC);;

let to_words_line_word = prove
 (`words_line wd word_to_string = words_line_word wd`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:1124-1128: ML code, not ported *)

(* HOL4 backend_cvScript.sml:1130: ML code, not ported *)

(* word_copy_copy_prop_prog_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let word_copy_copy_prop_prog_pre_def = new_specification
  ["word_copy_copy_prop_prog_pre"] (prove
 (`?(word_copy_copy_prop_prog_pre':'a word_prog->copy_state->bool). !(v:'a
  word_prog) (cs:copy_state). word_copy_copy_prop_prog_pre' v cs`,
  CHEAT_TAC));;

(* [cv_pre] *)
let word_copy_copy_prop_prog_pre = prove
 (`!v cs. word_copy_copy_prop_prog_pre v cs`,
  CHEAT_TAC);;

(* HOL4 backend_cvScript.sml:1140: ML code, not ported *)

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["data";
   "id"];;

(* and the interface *)
let _ = unhide_overloads ();;
