(* ======================================================== *)
(*  word_simpProof: ported from HOL4's
    compiler/backend/proofs/word_simpProofScript.sml
    A proof theory about word_simp.ml, with 4 definitions and 72
    theorems.  Needed by data_to_word_gcProof.ml,
    word_gcFunctions.ml and word_to_wordProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for word_simp
*)

needs "basis/pure/mllist.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/semantics/wordProps.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_simp.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/sorting.ml";;
needs "lib/sptree.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "word_simpProof"
  ["mllist"; "wordLang"; "wordProps"; "wordSem"; "word_simp"];;

let _ = do_list hide_constant ["dummy"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["addr","asmSem_addr";
   "addr","labSem_addr"];;
(* HOL4 ancestors outside the port: alist *)

(* HOL4 word_simpProofScript.sml:10: the ML values that the definitions
   below antiquote *)

(** verification of Seq_assoc **)

let evaluate_SmartSeq = prove
 (`wordSem_evaluate (word_simp_SmartSeq p1 p2,s) = wordSem_evaluate (word_Seq
  p1 p2,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

(* evaluate_Seq_Skip *)
let word_simpProof_evaluate_Seq_Skip = prove
 (`!p1 s. wordSem_evaluate (word_Seq p1 word_Skip,s) = wordSem_evaluate
  (p1,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let evaluate_Skip_Seq = prove
 (`wordSem_evaluate (word_Seq word_Skip p,s) = wordSem_evaluate
  (p,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let evaluate_Loop_body_cong = prove
 (`!(s:('a,'c,'ffi)wordSem_state) names c c' exit_names.
   (!(v:('a,'c,'ffi)wordSem_state). wordSem_evaluate (c',v) =
     wordSem_evaluate (c,v)) ==>
   wordSem_evaluate (word_Loop names c' exit_names,s) = wordSem_evaluate
     (word_Loop names c exit_names,s)`,
  CHEAT_TAC);;

let evaluate_Loop_body_cong_gc = prove
 (`!(s:('a,'c,'ffi)wordSem_state) names c c' exit_names.
   (!(v:('a,'c,'ffi)wordSem_state). R (wordSem_state_gc_fun v) ==>
     wordSem_evaluate (c',v) = wordSem_evaluate (c,v)) ==>
   R (wordSem_state_gc_fun s) ==>
   wordSem_evaluate (word_Loop names c' exit_names,s) = wordSem_evaluate
     (word_Loop names c exit_names,s)`,
  CHEAT_TAC);;

let evaluate_Seq_assoc_lemma = prove
 (`!p1 p2 s. wordSem_evaluate (Seq_assoc p1 p2,s) = wordSem_evaluate
  (word_Seq p1 p2,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let evaluate_Seq_assoc = prove
 (`!p s. wordSem_evaluate (Seq_assoc word_Skip p,s) = wordSem_evaluate
  (p,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let dest_If_Eq_Imm_thm = prove
 (`dest_If_Eq_Imm x2 = SOME (n,w,p1,p2) <=>
    x2 = word_If asm_Equal n (asm_Imm w) p1 p2`,
  CHEAT_TAC);;

let dest_If_thm = prove
 (`dest_If x2 = SOME (g1,g2,g3,g4,g5) <=> x2 = word_If g1 g2 g3 g4 g5`,
  CHEAT_TAC);;

let dest_Seq_IMP = prove
 (`word_simp_dest_Seq p1 = (x1,x2) ==> wordSem_evaluate (p1,s) =
  wordSem_evaluate (word_Seq x1 x2,(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let dest_Seq_Assign_Const_IMP = prove
 (`dest_Seq_Assign_Const v p = SOME (q,w) ==>
    wordSem_evaluate (p,s) = wordSem_evaluate (word_Seq q (word_Assign v
      (word_Const w)),(s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

(** verification of const_fp **)

(* gc *)

let is_gc_word_const_def = define_cases
  `(is_gc_word_const (word_Loc _ _) = T) /\
   (is_gc_word_const (word_Word w) = is_gc_const w)`;;

let gc_fun_const_ok_def = new_definition
  `gc_fun_const_ok (f:('a word_loc) list#('a word->'a word_loc)#('a
  word->bool)#(store_name,'a word_loc)fmap->(('a word_loc) list#('a word->'a
  word_loc)#(store_name,'a word_loc)fmap) option) =
     (!x y. f x = SOME y ==> ALL2 (\a b. is_gc_word_const a ==> b = a)
       (FST x) (FST y))`;;


let sf_gc_consts_def = define_general
  `sf_gc_consts (StackFrame _ l0 sv h) (StackFrame _ l0' sw h') =
   (ALL2 (\(ak,av) (bk,bv). (ak = bk) /\ (is_gc_word_const av ==> bv =
     av)) sv sw /\ l0 = l0' /\ h = h')`;;

(* HOL4 word_simpProofScript.sml:146-152: code that the source has in a
   comment *)

let sf_gc_consts_refl = prove
 (`!x. sf_gc_consts x x`,
  CHEAT_TAC);;

let sf_gc_consts_trans = prove
 (`!a b c. sf_gc_consts a b /\ sf_gc_consts b c ==>
           sf_gc_consts a c`,
  CHEAT_TAC);;

(* Assign *)

let strip_const_thm = prove
 (`!xs x s. strip_const xs = SOME x ==> MAP (\a. wordSem_word_exp s a) xs =
  MAP (SOME o word_Word) x`,
  CHEAT_TAC);;

let the_words_thm = prove
 (`!x. the_words (MAP (SOME o word_Word) x) = SOME x`,
  CHEAT_TAC);;

let const_fp_exp_word_exp = prove
 (`!e cs s. (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
  (word_Word w)) ==>
            wordSem_word_exp s (const_fp_exp e cs) = wordSem_word_exp s e`,
  CHEAT_TAC);;

let const_fp_exp_word_exp_const = prove
 (`!e cs s c. (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
  (word_Word w)) /\
              const_fp_exp e cs = word_Const c ==>
              wordSem_word_exp s e = SOME (word_Word c)`,
  CHEAT_TAC);;

(* Move *)

let set_vars_move_NONE = prove
 (`!moves x s s' v.
   wordSem_set_vars (MAP FST moves) x s = s' /\
   ALOOKUP moves v = NONE ==>
   wordSem_get_var v s' = wordSem_get_var v s`,
  CHEAT_TAC);;

let set_vars_move_SOME = prove
 (`!moves x v w s s'.
   wordSem_set_vars (MAP FST moves) x s = s' /\
   wordSem_get_vars (MAP SND moves) s = SOME x /\
   ALOOKUP moves v = SOME w ==>
   wordSem_get_var v s' = wordSem_get_var w s`,
  CHEAT_TAC);;

let get_var_move_thm = prove
 (`!s s' moves x v.
   wordSem_get_vars (MAP SND moves) s = SOME x /\
   wordSem_set_vars (MAP FST moves) x s = s' ==>
   wordSem_get_var v s' = (match ALOOKUP moves v with SOME w ->
     wordSem_get_var w s
     | NONE -> wordSem_get_var v s)`,
  CHEAT_TAC);;

let lookup_const_fp_move_cs_NONE = prove
 (`!moves v cs cs'.
   ALOOKUP moves v = NONE /\
   sptree_lookup v cs = sptree_lookup v cs' ==>
   sptree_lookup v (const_fp_move_cs moves cs cs') = sptree_lookup v cs'`,
  CHEAT_TAC);;

let lookup_const_fp_move_cs_SOME_part = prove
 (`!moves q cs cs' x.
   ~(MEM q (MAP FST moves)) /\
   sptree_lookup q cs' = x ==>
   sptree_lookup q (const_fp_move_cs moves cs cs') = x`,
  CHEAT_TAC);;

(* TODO: In need of cleanup *)
let lookup_const_fp_move_cs_SOME = prove
 (`!moves v w cs cs'.
   ALOOKUP moves v = SOME w /\
   ALL_DISTINCT (MAP FST moves) /\
   sptree_lookup v cs = sptree_lookup v cs' ==>
   sptree_lookup v (const_fp_move_cs moves cs cs') = sptree_lookup w cs`,
  CHEAT_TAC);;

let lookup_const_fp_move_cs = prove
 (`!v moves cs.
   ALL_DISTINCT (MAP FST moves) ==>
   sptree_lookup v (const_fp_move_cs moves cs cs) = (match ALOOKUP moves v
     with SOME w -> sptree_lookup w cs
     | NONE -> sptree_lookup v cs)`,
  CHEAT_TAC);;

(* If *)

let get_var_imm_cs_imp_get_var_imm = prove
 (`!x y s cs. (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
  (word_Word w)) /\
              get_var_imm_cs x cs = SOME y ==>
              wordSem_get_var_imm x s = SOME (word_Word y)`,
  CHEAT_TAC);;

(* Helpful lemmas about locals *)
(*TODO move*)
let get_var_set_var_thm = prove
 (`!k1 k2 v s. wordSem_get_var k1 (wordSem_set_var k2 v s) =
               if k1 = k2 then SOME v else wordSem_get_var k1 s`,
  CHEAT_TAC);;

let get_var_mem_store_thm = prove
 (`!v addr x s. wordSem_mem_store addr x s = SOME s' ==>
                wordSem_get_var v s' = wordSem_get_var v s`,
  CHEAT_TAC);;

let cs_delete_if_set = prove
 (`!x v1 v2 s cs w.
   (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
     (word_Word w)) /\
   sptree_lookup v2 (sptree_delete v1 cs) = SOME w ==>
   wordSem_get_var v2 (wordSem_set_var v1 x s) = SOME (word_Word w)`,
  CHEAT_TAC);;

let cs_delete_if_set_x2 = prove
 (`!x1 x2 v1 v2 v3 s cs w.
   (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
     (word_Word w)) /\
   sptree_lookup v3 (sptree_delete v2 (sptree_delete v1 cs)) = SOME w ==>
   wordSem_get_var v3 (wordSem_set_var v2 x2 (wordSem_set_var v1 x1 s)) =
     SOME (word_Word w)`,
  CHEAT_TAC);;

(* Lookup thms *)

let lookup_inter_eq_some = prove
 (`!m1 m2 k x. sptree_lookup k (inter_eq m1 m2) = SOME x ==>
               sptree_lookup k m1 = SOME x /\ sptree_lookup k m2 = SOME x`,
  CHEAT_TAC);;

let lookup_filter_v_SOME = prove
 (`!t k v f. sptree_lookup k (sptree_filter_v f t) = SOME v ==> f v`,
  CHEAT_TAC);;

let lookup_filter_v_SOME_imp = prove
 (`!t k v f. sptree_lookup k (sptree_filter_v f t) = SOME v ==>
             sptree_lookup k t = SOME v`,
  CHEAT_TAC);;

(* LIST_REL/EVERY2 thms *)

let LIST_REL_prefix = prove
 (`!R l1 l2 l1' l2'. ALL2 R (APPEND l1 l2) (APPEND l1' l2') /\
                     LENGTH l1 = LENGTH l1' ==>
                     ALL2 R l1 l1'`,
  CHEAT_TAC);;

let LIST_REL_append_left = prove
 (`!l0 l1 l2 R.
   ALL2 R (APPEND l0 l1) l2 ==>
   ALL2 R l0 (TAKE (LENGTH l0) l2) /\
   ALL2 R l1 (DROP (LENGTH l0) l2)`,
  CHEAT_TAC);;

(* Stack thms *)

let push_env_set_store_stack = prove
 (`!x1 x2 x3 x4 s. wordSem_state_stack (wordSem_push_env x1 x2
  (wordSem_set_store x3 x4 s)) = wordSem_state_stack (wordSem_push_env x1 x2
  s)`,
  CHEAT_TAC);;

(*TODO delete*)
(* [local] *)
let pop_env_stack_gc = prove
 (`!s. wordSem_pop_env s = SOME s' ==> wordSem_state_gc_fun s' =
  wordSem_state_gc_fun s`,
  CHEAT_TAC);;

let ALOOKUP_LIST_REL_sf_gc_consts = prove
 (`!l1 l2 k v.
   ALL2 (\(ak,av) (bk,bv). ak = bk /\ (is_gc_word_const av ==> bv = av)) l1
     l2 /\
   is_gc_word_const v /\
   ALOOKUP l1 k = SOME v ==>
   ALOOKUP l2 k = SOME v`,
  CHEAT_TAC);;

let ALOOKUP_LIST_REL_sf_gc_consts_NONE = prove
 (`!l1 l2 k v.
   ALL2 (\(ak,av) (bk,bv). ak = bk /\ (is_gc_word_const av ==> bv = av)) l1
     l2 /\
   ALOOKUP l1 k = NONE ==>
   ALOOKUP l2 k = NONE`,
  CHEAT_TAC);;

let ALL_DISTINCT_PERM_FST = prove
 (`!l. ALL_DISTINCT (MAP FST l) /\ PERM l (f l) ==> ALL_DISTINCT (MAP FST (f
  l))`,
  CHEAT_TAC);;

let ALOOKUP_LIST_REL_value_rel = prove
 (`!f l' l k v. ALL2 (\(ak,av) (bk,bv). (ak = bk) /\ (f av ==> bv = av)) l' l
  /\
                ALOOKUP l' k = SOME v /\
                f v ==>
                ALOOKUP l k = SOME v`,
  CHEAT_TAC);;

let ALOOKUP_ALL_DISTINCT_FST_PERM = prove
 (`!l1 l2. ALL_DISTINCT (MAP FST l1) /\ PERM l1 l2 ==> ALOOKUP l1 = ALOOKUP
  l2`,
  CHEAT_TAC);;

let ALOOKUP_ALL_DISTINCT_FST_PERM_SOME = prove
 (`!l1 f k v. ALL_DISTINCT (MAP FST l1) /\
              PERM l1 (f l1) /\
              ALOOKUP l1 k = SOME v ==>
              ALOOKUP (f l1) k = SOME v`,
  CHEAT_TAC);;

let pop_env_gc_fun = prove
 (`!s s'. wordSem_pop_env s = SOME s' ==> wordSem_state_gc_fun s' =
  wordSem_state_gc_fun s`,
  CHEAT_TAC);;

let pop_env_gc_fun_const_ok = prove
 (`!s s'. wordSem_pop_env s = SOME s' /\ gc_fun_const_ok (wordSem_state_gc_fun
  s) ==>
          gc_fun_const_ok (wordSem_state_gc_fun s')`,
  CHEAT_TAC);;

(* HOL4 word_simpProofScript.sml:510-514: code that the source has in a
   comment *)

let evaluate_gc_fun_const_ok = prove
 (`!p s res s'. wordSem_evaluate (p,s) = (res,s') /\ gc_fun_const_ok
  (wordSem_state_gc_fun s) ==>
                gc_fun_const_ok (wordSem_state_gc_fun s')`,
  CHEAT_TAC);;

let get_above_handler_def = new_definition
  `get_above_handler s = match EL (LENGTH (wordSem_state_stack s) -
  (wordSem_state_handler s + 1)) (wordSem_state_stack s) with StackFrame _ _
  _ (SOME (h,_,_)) -> h`;;

let enc_stack_dec_stack_is_gc_word_const = prove
 (`!s s' s'l.
   ALL2 (\a b. is_gc_word_const a ==> b = a) (wordSem_enc_stack s) s'l /\
   wordSem_dec_stack s'l s = SOME s' ==>
   ALL2 sf_gc_consts s s'`,
  CHEAT_TAC);;

let gc_fun_sf_gc_consts = prove
 (`!s s'l s' gc_fun memory'' memory' mdomain store store'.
   gc_fun_const_ok gc_fun /\
   gc_fun (wordSem_enc_stack s,memory'',mdomain,store) = SOME
     (s'l,memory',store') /\
   wordSem_dec_stack s'l s = SOME s' ==>
   ALL2 sf_gc_consts s s'`,
  CHEAT_TAC);;

let gc_sf_gc_consts = prove
 (`!s s'. gc_fun_const_ok (wordSem_state_gc_fun s) /\ wordSem_gc s = SOME s'
  ==> ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')`,
  CHEAT_TAC);;

let gc_handler = prove
 (`!s s'. wordSem_gc s = SOME s' ==> wordSem_state_handler s' =
  wordSem_state_handler s`,
  CHEAT_TAC);;

let sf_gc_consts_get_above_handler = prove
 (`!s s'. ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')
  /\ wordSem_state_handler
          s' = wordSem_state_handler s /\ wordSem_state_handler
          s < LENGTH (wordSem_state_stack s) ==>
          get_above_handler s' = get_above_handler s`,
  CHEAT_TAC);;

let LIST_REL_call_Result = prove
 (`!s s' s'' s''' env handler.
   ALL2 sf_gc_consts (wordSem_state_stack (wordSem_push_env env handler s))
     (wordSem_state_stack s'') /\
   wordSem_pop_env s'' = SOME s''' /\ wordSem_state_handler
   s'' = wordSem_state_handler (wordSem_push_env env handler s) ==>
   ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s''')
     /\ wordSem_state_handler s''' = wordSem_state_handler s`,
  CHEAT_TAC);;

let get_above_handler_call_env_push_env_dec_clock = prove
 (`!s s' s'' args lsz env x0 x1 x2 x3.
   s' = wordSem_call_env args lsz (wordSem_push_env env (SOME (x0,x1,x2,x3))
     (wordSem_dec_clock s)) /\ wordSem_state_handler
   s'' = get_above_handler s' ==> wordSem_state_handler
   s'' = wordSem_state_handler s`,
  CHEAT_TAC);;

let call_env_push_env_dec_clock_handler_length = prove
 (`!s s' args lsz env x0 x1 x2 x3. s' = wordSem_call_env args lsz
  (wordSem_push_env env (SOME (x0,x1,x2,x3)) (wordSem_dec_clock s)) ==>
  wordSem_state_handler
   s' < LENGTH (wordSem_state_stack s')`,
  CHEAT_TAC);;

let EVERY2_trans_LASTN_sf_gc_consts = prove
 (`!l l' l'' n R. n <= LENGTH l /\ ALL2 sf_gc_consts l l' /\ ALL2 sf_gc_consts
  (LASTN n l') l'' ==>
             ALL2 sf_gc_consts (LASTN n l) l''`,
  CHEAT_TAC);;

let LIST_REL_push_env = prove
 (`!R s s' env h. ALL2 R (wordSem_state_stack (wordSem_push_env env h s))
  (wordSem_state_stack s') ==> ALL2 R (wordSem_state_stack s) (TL
  (wordSem_state_stack s'))`,
  CHEAT_TAC);;

(*TODO move*)
let LASTN_LENGTH_CONS = prove
 (`!l h. LASTN (LENGTH l) (CONS h l) = l`,
  CHEAT_TAC);;

let LASTN_TL_res = prove
 (`!l n h t. n < LENGTH l /\ LASTN (n + 1) l = (CONS h t) ==> t = LASTN n l`,
  CHEAT_TAC);;

let HD_LASTN = prove
 (`!l n. 0 < n /\ n <= LENGTH l ==> HD (LASTN n l) = EL (LENGTH l - n) l`,
  CHEAT_TAC);;

let push_env_pop_env_locals_thm = prove
 (`!(s:('a,'c,'ffi)wordSem_state) s' (s'':('a,'c,'ffi)wordSem_state) s''' env
  names (handler:(num#'a word_prog#num#num) option).
   cut_envs names (wordSem_state_locals s) = SOME env /\
   wordSem_push_env env handler s = s' /\
   ALL2 sf_gc_consts (wordSem_state_stack s') (wordSem_state_stack s'') /\
   wordSem_pop_env s'' = SOME s''' ==>
   (!v w. wordSem_get_var v s = SOME w /\ is_gc_word_const w
     /\ ~(sptree_lookup v (all_names names) = NONE) ==> wordSem_get_var v
     s''' = SOME w)`,
  CHEAT_TAC);;

let evaluate_sf_gc_consts = prove
 (`!p s s' res.
   wordSem_evaluate (p,s) = (res,s') /\ gc_fun_const_ok
     (wordSem_state_gc_fun s) ==>
   (match res with NONE ->
       ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')
         /\ wordSem_state_handler
       s' = wordSem_state_handler s
     | SOME (wordSem_Result _ _) ->
       ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')
         /\ wordSem_state_handler
       s' = wordSem_state_handler s
     | SOME (wordSem_Exception _ _) -> wordSem_state_handler
       s < LENGTH (wordSem_state_stack s) ==>
       ALL2 sf_gc_consts (LASTN (wordSem_state_handler s)
         (wordSem_state_stack s)) (wordSem_state_stack s')
         /\ wordSem_state_handler
       s' = get_above_handler s
     | SOME (wordSem_Break _) ->
       ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')
         /\ wordSem_state_handler
       s' = wordSem_state_handler s
     | SOME (wordSem_Continue _) ->
       ALL2 sf_gc_consts (wordSem_state_stack s) (wordSem_state_stack s')
         /\ wordSem_state_handler
       s' = wordSem_state_handler s
     | _ -> T)`,
  CHEAT_TAC);;

(* HOL4 word_simpProofScript.sml:761-851: a proof *)

(* HOL4 word_simpProofScript.sml:853-891: a proof *)

(* HOL4 word_simpProofScript.sml:893: a proof *)

let evaluate_drop_consts_1 = prove
 (`!vs rest s.
   (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
     (word_Word w)) ==>
   wordSem_evaluate (drop_consts cs vs,s) = (NONE,s)`,
  CHEAT_TAC);;

let evaluate_drop_consts = prove
 (`(!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME (word_Word
  w)) ==>
   wordSem_evaluate (word_simp_SmartSeq (drop_consts cs vs) p,s) =
     wordSem_evaluate (p,s)`,
  CHEAT_TAC);;
add_simp evaluate_drop_consts;;

(* [local] *)
let lookup_FOLDR_delete = prove
 (`!l m v w.
     sptree_lookup v (ITLIST sptree_delete l m) = SOME w ==>
     sptree_lookup v m = SOME w /\ ~(MEM v l)`,
  CHEAT_TAC);;

let get_var_set_vars_ignore = prove
 (`!xs l m. ~(MEM v xs) ==> wordSem_get_var v (wordSem_set_vars xs l m) =
  wordSem_get_var v m`,
  CHEAT_TAC);;

let evaluate_const_fp_loop = prove
 (`!p cs p' cs' s res s'.
   wordSem_evaluate (p,s) = (res,s') /\
   const_fp_loop p cs = (p',cs') /\
   gc_fun_const_ok (wordSem_state_gc_fun s) /\
   (!v w. sptree_lookup v cs = SOME w ==> wordSem_get_var v s = SOME
     (word_Word w)) ==>
   wordSem_evaluate (p',s) = (res,s') /\
   (res = NONE ==> (!v w. sptree_lookup v cs' = SOME w ==> wordSem_get_var
     v s' = SOME (word_Word w)))`,
  CHEAT_TAC);;

(* HOL4 word_simpProofScript.sml:1149-1156: a proof *)

(* HOL4 word_simpProofScript.sml:1158: a proof *)

let evaluate_const_fp = prove
 (`!p s. gc_fun_const_ok (wordSem_state_gc_fun s) ==> wordSem_evaluate
  (const_fp p,s) = wordSem_evaluate (p,s)`,
  CHEAT_TAC);;

(* the duplicate-if pass *)

(* [local] *)
let evaluate_try_if_hoist2 = prove
 (`!N p1 interm dummy p2 s.
   try_if_hoist2 N p1 interm dummy p2 = SOME p3 ==>
   gc_fun_const_ok (wordSem_state_gc_fun s) ==>
   wordSem_evaluate (p3,s) = wordSem_evaluate (word_Seq (word_Seq p1
     interm) p2,s)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_try_if_hoist1 = prove
 (`try_if_hoist1 p1 p2 = SOME p3 ==>
   gc_fun_const_ok (wordSem_state_gc_fun s) ==>
   wordSem_evaluate (p3,s) = wordSem_evaluate (word_Seq p1 p2,s)`,
  CHEAT_TAC);;

let evaluate_simp_duplicate_if = prove
 (`!p s. gc_fun_const_ok (wordSem_state_gc_fun s) ==>
   wordSem_evaluate (simp_duplicate_if p,s) = wordSem_evaluate (p,s)`,
  CHEAT_TAC);;

(* [local] *)
let push_out_if_aux_T = prove
 (`!c2 c2' res s s'.
   push_out_if_aux c2 = (c2',T) ==>
   wordSem_evaluate (c2,s) = (res,s') ==> ~(res = NONE)`,
  CHEAT_TAC);;

(* HOL4 word_simpProofScript.sml:1282-1285: ML code, not ported *)

let evaluate_simp_push_out_if = prove
 (`!p s.
   wordSem_evaluate (push_out_if p,s) = wordSem_evaluate (p,s)`,
  CHEAT_TAC);;

(* putting it all together *)

let compile_exp_thm = prove
 (`wordSem_evaluate (prog,(s:('a,'c,'ffi)wordSem_state)) = (res,s2) /\ ~(res =
  SOME wordSem_Error) /\
   gc_fun_const_ok (wordSem_state_gc_fun s) ==>
   wordSem_evaluate (word_simp_compile_exp prog,s) = (res,s2)`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["dummy"];;

(* and the interface *)
let _ = unhide_overloads ();;
