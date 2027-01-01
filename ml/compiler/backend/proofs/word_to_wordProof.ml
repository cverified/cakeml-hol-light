(* ======================================================== *)
(*  word_to_wordProof: ported from HOL4's
    compiler/backend/proofs/word_to_wordProofScript.sml
    A proof theory about word_to_word.ml, with 2 definitions and 27
    theorems.  Needed by data_to_wordProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for word_to_word
*)

needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/proofs/wordConvsProof.ml";;
needs "compiler/backend/proofs/word_allocProof.ml";;
needs "compiler/backend/proofs/word_copyProof.ml";;
needs "compiler/backend/proofs/word_cseProof.ml";;
needs "compiler/backend/proofs/word_elimProof.ml";;
needs "compiler/backend/proofs/word_instProof.ml";;
needs "compiler/backend/proofs/word_removeProof.ml";;
needs "compiler/backend/proofs/word_simpProof.ml";;
needs "compiler/backend/proofs/word_unreachProof.ml";;
needs "compiler/backend/semantics/wordConvs.ml";;
needs "compiler/backend/semantics/wordProps.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_alloc.ml";;
needs "compiler/backend/word_elim.ml";;
needs "compiler/backend/word_inst.ml";;
needs "compiler/backend/word_remove.ml";;
needs "compiler/backend/word_to_word.ml";;
needs "compiler/backend/word_unreach.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/sptree.ml";;
needs "semantics/ffi/ffi.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "word_to_wordProof"
  ["wordConvs"; "wordConvsProof"; "wordProps"; "wordSem"; "word_allocProof";
   "word_copyProof"; "word_cseProof"; "word_elim"; "word_elimProof";
   "word_instProof"; "word_removeProof"; "word_simpProof"; "word_to_word";
   "word_unreach"; "word_unreachProof"];;

let _ = do_list hide_constant ["conf"; "first_name"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;

(* HOL4 word_to_wordProofScript.sml:17: an overload that the source brings
   to the front: Call, written out as word_Call *)

(* HOL4 word_to_wordProofScript.sml:19-23: a proof *)

let FST_compile_single = prove
 (`FST (word_to_word_compile_single a b c d e) = FST (FST e)`,
  CHEAT_TAC);;
add_simp FST_compile_single;;

(*Chains up compile_single theorems*)
let compile_single_lem = prove
 (`!prog n st.
   sptree_domain (wordSem_state_locals st) = set_of_list (even_list n) /\
   gc_fun_const_ok (wordSem_state_gc_fun st) ==>
   (?perm'.
   let (res,rst) = wordSem_evaluate (prog,wordSem_state_permute_fupd (K
     perm') st) in
   let (_,_,cprog) = (word_to_word_compile_single t k a c
     ((name,n,prog),col)) in
   if (res = SOME wordSem_Error) then T else let (res',rcst) =
     wordSem_evaluate (cprog,st) in
     res = res' /\
     word_state_eq_rel rst rcst /\
     (match res with
       NONE -> T
     | SOME (wordSem_Break _) -> T
     | SOME (wordSem_Continue _) -> T
     | SOME _ -> wordSem_state_locals rst = wordSem_state_locals rcst))`,
  CHEAT_TAC);;

(* [local] *)
let rm_perm = prove
 (`wordSem_state_permute_fupd (K (wordSem_state_permute s))
     s = s`,
  CHEAT_TAC);;

(* HOL4 word_to_wordProofScript.sml:165: ML code, not ported *)

(* find_code_thm[local] *)
let word_to_wordProof_find_code_thm = prove
 (`(!n v. sptree_lookup n (wordSem_state_code st) = SOME v ==>
          (?t k a c col.
          sptree_lookup n l = SOME (SND (word_to_word_compile_single t k a c
            ((n,v),col))))) /\
   wordSem_find_code o1 (add_ret_loc o' x) (wordSem_state_code st)
     (wordSem_state_stack_size st) = SOME (args,prog,locsize) ==>
   (?t k a c col n prog'.
   SND (word_to_word_compile_single t k a c ((n,LENGTH args,prog),col)) =
     (LENGTH args,prog') /\
   wordSem_find_code o1 (add_ret_loc o' x) l (wordSem_state_stack_size st)
     = SOME (args,prog',locsize))`,
  CHEAT_TAC);;

(* [local] *)
let pop_env_termdep = prove
 (`wordSem_pop_env rst = SOME x ==> wordSem_state_termdep x =
  wordSem_state_termdep rst`,
  CHEAT_TAC);;

(* The t k a c parameters don't need to be existentially quantified *)
let word_to_wordProof_code_rel_def = new_definition
  `word_to_wordProof_code_rel stc ttc <=>
   (!n v. sptree_lookup n stc = SOME v ==>
          (?col t k a c.
          sptree_lookup n ttc = SOME (SND (word_to_word_compile_single t
            k a c ((n,v),col)))))`;;

(* [local] *)
let compile_single_eta = prove
 (`word_to_word_compile_single t k a c ((p,x),y) =
   (p,SND (word_to_word_compile_single t k a c ((p,x),y)))`,
  CHEAT_TAC);;


(* [local] *)
let code_rel_union_fromAList = prove
 (`!s l ls.
   word_to_wordProof_code_rel s l /\
   sptree_domain s = sptree_domain l ==>
   word_to_wordProof_code_rel (sptree_union s (fromAList ls))
     (sptree_union l (fromAList (MAP (\p. word_to_word_compile_single t k a c
     (p,NONE)) ls)))`,
  CHEAT_TAC);;

(* [local] *)
let compile_single_correct = prove
 (`!prog (st:('a,'c,'ffi)wordSem_state) l coracle cc.
   word_to_wordProof_code_rel (wordSem_state_code st) l /\
   (sptree_domain (wordSem_state_code st) = sptree_domain l) /\
   (wordSem_state_compile st = (\conf progs.
     cc conf (MAP (\p. word_to_word_compile_single tt kk aa co (p,NONE))
       progs))) /\
   (coracle = (I ## MAP (\p. word_to_word_compile_single tt kk aa co
     (p,NONE))) o wordSem_state_compile_oracle st) /\
   gc_fun_const_ok (wordSem_state_gc_fun st) ==>
   (?perm'.
     let (res,rst) = wordSem_evaluate (prog,wordSem_state_permute_fupd (K
       perm') st) in
       if res = SOME wordSem_Error then T
       else let (res1,rst1) = wordSem_evaluate
         (prog,wordSem_state_compile_fupd (K cc)
         (wordSem_state_compile_oracle_fupd (K coracle)
         (wordSem_state_code_fupd (K l)
           st))) in
           res1 = res /\
           word_to_wordProof_code_rel (wordSem_state_code rst)
             (wordSem_state_code rst1) /\
           sptree_domain (wordSem_state_code rst) = sptree_domain
             (wordSem_state_code rst1) /\
           rst1 = wordSem_state_compile_fupd (K cc)
             (wordSem_state_compile_oracle_fupd (K ((I ## MAP (\p.
             word_to_word_compile_single tt kk aa co (p,NONE))) o
             wordSem_state_compile_oracle rst)) (wordSem_state_code_fupd (K
             (wordSem_state_code rst1)) rst)))
   // todo: rst1.perm?`,
  CHEAT_TAC);;

(* HOL4 word_to_wordProofScript.sml:294-296: a proof *)

(* HOL4 word_to_wordProofScript.sml:298-301: a proof *)

(* HOL4 word_to_wordProofScript.sml:303-306: a proof *)

(* HOL4 word_to_wordProofScript.sml:308-311: a proof *)

(* HOL4 word_to_wordProofScript.sml:313-316: a proof *)

(* HOL4 word_to_wordProofScript.sml:318-321: a proof *)

(* HOL4 word_to_wordProofScript.sml:323-326: a proof *)

(* HOL4 word_to_wordProofScript.sml:328-341: a proof *)

(* Call: dispatch with Tail-call branch closing inline (via
   every_case_tac >> gvs[bad_fun_return_def] for cake-while's
   Break/Continue handling), then suspend "non_tail_call" for
   the more involved non-tail-call branch. *)
(* HOL4 word_to_wordProofScript.sml:347-438: a proof *)
    (*Manual simulation for Result*)
(* HOL4 word_to_wordProofScript.sml:440-507: a proof *)
    (*Manual simulation for Exceptions*)
(* HOL4 word_to_wordProofScript.sml:509-589: a proof *)


(* HOL4 word_to_wordProofScript.sml:592-605: a proof *)
    (* NONE case (first w/o reverse) *)
(* HOL4 word_to_wordProofScript.sml:607-639: a proof *)
  (* SOME case *)
(* HOL4 word_to_wordProofScript.sml:641-642: a proof *)

(* HOL4 word_to_wordProofScript.sml:644-653: a proof *)

(* HOL4 word_to_wordProofScript.sml:655-659: a proof *)
    (* SOME case: cut_state succeeds *)
(* HOL4 word_to_wordProofScript.sml:661-745: a proof *)
  (* NONE case *)
(* HOL4 word_to_wordProofScript.sml:747-748: a proof *)

(* HOL4 word_to_wordProofScript.sml:750-765: a proof *)

(* HOL4 word_to_wordProofScript.sml:767-769: a proof *)

(* HOL4 word_to_wordProofScript.sml:771-773: a proof *)

(* HOL4 word_to_wordProofScript.sml:775-777: a proof *)

(* HOL4 word_to_wordProofScript.sml:779-782: a proof *)

(* HOL4 word_to_wordProofScript.sml:784-787: a proof *)

(* HOL4 word_to_wordProofScript.sml:789-791: a proof *)

(* HOL4 word_to_wordProofScript.sml:793-795: a proof *)

(* HOL4 word_to_wordProofScript.sml:797-799: a proof *)

(* HOL4 word_to_wordProofScript.sml:801-822: a proof *)

(* HOL4 word_to_wordProofScript.sml:824-826: a proof *)

(* HOL4 word_to_wordProofScript.sml:828-830: a proof *)

(* HOL4 word_to_wordProofScript.sml:832-834: a proof *)

(* HOL4 word_to_wordProofScript.sml:836-847: a proof *)

(* HOL4 word_to_wordProofScript.sml:849: a proof *)

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let compile_word_to_word_thm = prove
 (cake_as_vars (fun () ->
    `word_to_wordProof_code_rel (wordSem_state_code
  (st:('a,'c,'ffi)wordSem_state)) l /\
     (sptree_domain (wordSem_state_code st) = sptree_domain l) /\
     (wordSem_state_compile st = (\conf progs.
     cc conf (MAP (\p. full_compile_single tt kk aa co (p,NONE)) progs)))
       /\
     (coracle = (I ## MAP (\p. full_compile_single tt kk aa co (p,NONE)))
       o wordSem_state_compile_oracle st) /\
     gc_fun_const_ok (wordSem_state_gc_fun st) ==>
     (?perm' clk.
     let prog = word_Call NONE (SOME start) [0] NONE in
     let (res,rst) = wordSem_evaluate (prog,wordSem_state_permute_fupd (K
       perm') st) in
      if res = SOME wordSem_Error then T else let (res1,rst1) =
        wordSem_evaluate (prog,wordSem_state_compile_oracle_fupd (K coracle)
        (wordSem_state_compile_fupd (K cc) (wordSem_state_termdep_fupd (K 0)
        (wordSem_state_clock_fupd (K (wordSem_state_clock st + clk))
        (wordSem_state_code_fupd (K (sptree_map (I ## remove_must_terminate)
        l))
        st))))) in
        res1 = res /\ wordSem_state_clock
        rst1 = wordSem_state_clock rst /\ wordSem_state_ffi
        rst1 = wordSem_state_ffi rst /\ wordSem_state_stack_max
        rst1 = wordSem_state_stack_max rst)`),
  CHEAT_TAC);;

(* HOL4 word_to_wordProofScript.sml:902: ML code, not ported *)

(* HOL4 word_to_wordProofScript.sml:904: ML code, not ported *)

let cond16bit_inst_select_exp' = prove
 (`x = inst_select_exp c t1 t2 exp ==>
   (no_share_inst x \/ ~(asm_config_ISA c = Ag32))`,
  CHEAT_TAC);;

(* HOL4 word_to_wordProofScript.sml:917: ML code, not ported *)

let cond16bit_inst_select = prove
 (`x = inst_select c n p /\
   (no_share_inst p \/ ~(asm_config_ISA c = Ag32)) ==>
   (no_share_inst x \/ ~(asm_config_ISA c = Ag32))`,
  CHEAT_TAC);;

let remove_must_terminate_no_share_inst = prove
 (`no_share_inst p ==> no_share_inst (remove_must_terminate p)`,
  CHEAT_TAC);;

let full_compile_single_no_share_inst = prove
 (`no_share_inst (SND (SND (FST prog_info))) ==>
   no_share_inst
     (SND (SND (full_compile_single two_reg_arith reg_count alg c
       prog_info)))`,
  CHEAT_TAC);;

(* syntax going into stackLang *)
let compile_to_word_conventions = prove
 (`ALL (\(_,_,prg). no_share_inst prg \/ ~(asm_config_ISA ac = Ag32)) p ==>
   (let (_,progs) = word_to_word_compile wc ac p in
   MAP FST progs = MAP FST p /\
   ALL2 labels_rel (MAP (wordConvs_extract_labels o SND o SND) p)
                     (MAP (wordConvs_extract_labels o SND o SND) progs) /\
   ALL (\(n,m,prog).
     flat_exp_conventions prog /\
     post_alloc_conventions (asm_config_reg_count ac - (5 + LENGTH
       (asm_config_avoid_regs ac))) prog /\
     (ALL (\(n,m,prog). every_inst (inst_ok_less ac) prog) p /\
      asm_offset_ok 0 (asm_config_addr_offset ac) (n2w 0) /\ asm_offset_ok 0
        (asm_config_hw_offset ac) (n2w 0) /\ asm_offset_ok 0
        (asm_config_byte_offset ac) (n2w 0) ==>
       full_inst_ok_less ac prog) /\
     (asm_config_two_reg_arith ac ==> every_inst two_reg_inst prog) /\
     (no_share_inst prog \/ ~(asm_config_ISA ac = Ag32))) progs)`,
  CHEAT_TAC);;

(**** more on syntactic form restrictions ****)

let code_rel_not_created_subprogs = prove
 (`wordSem_find_code op args c1 sz = SOME v /\
   word_to_wordProof_code_rel c1 c2 /\
   not_created_subprogs P (FST (SND v)) /\
   wordSem_find_code op args c2 sz = SOME v' ==>
   not_created_subprogs P (FST (SND v'))`,
  CHEAT_TAC);;

(* [local] *)
let code_rel_P = CAKE_GEN `P` code_rel_not_created_subprogs;;

(* [local] *)
let code_rel_no_alloc =
  REWRITE_RULE [GSYM no_alloc_subprogs_def] (CAKE_SPEC `(\x y. ~(x = y))
  (word_Alloc 0 (LN,LN))` code_rel_P);;

(* [local] *)
let code_rel_no_install =
  REWRITE_RULE [GSYM no_install_subprogs_def] (CAKE_SPEC `(\x y. ~(x = y))
  (word_Install 0 0 0 0 (LN,LN))` code_rel_P);;


(***** compile_single correctness for no_alloc & no_install ******)
let no_install_no_alloc_compile_single_correct = prove
 (`!prog (st:('a,'c,'ffi)wordSem_state) l.
     word_to_wordProof_code_rel (wordSem_state_code st) l /\
     wordConvs_no_install prog /\ no_alloc prog /\
     no_install_code (wordSem_state_code st) /\ no_alloc_code
       (wordSem_state_code st) /\
     (sptree_domain (wordSem_state_code st) = sptree_domain l) /\
     gc_fun_const_ok (wordSem_state_gc_fun st) ==>
     (?perm'.
       let (res,rst) = wordSem_evaluate (prog,wordSem_state_permute_fupd (K
         perm') st) in
         if res = SOME wordSem_Error then T
         else let (res1,rst1) = wordSem_evaluate
           (prog,wordSem_state_code_fupd (K l) st) in
             res1 = res /\
             word_to_wordProof_code_rel (wordSem_state_code rst)
               (wordSem_state_code rst1) /\
             sptree_domain (wordSem_state_code rst) = sptree_domain
               (wordSem_state_code rst1) /\
             rst1 = wordSem_state_code_fupd (K (wordSem_state_code rst1))
               rst)`,
  CHEAT_TAC);;

(* HOL4 word_to_wordProofScript.sml:1145-1147: a proof *)

(* HOL4 word_to_wordProofScript.sml:1149-1152: a proof *)

(* HOL4 word_to_wordProofScript.sml:1154-1157: a proof *)

(* HOL4 word_to_wordProofScript.sml:1159-1162: a proof *)

(* HOL4 word_to_wordProofScript.sml:1164-1167: a proof *)

(* HOL4 word_to_wordProofScript.sml:1169-1172: a proof *)

(* HOL4 word_to_wordProofScript.sml:1174-1177: a proof *)

(* HOL4 word_to_wordProofScript.sml:1179-1189: a proof *)

(* HOL4 word_to_wordProofScript.sml:1191-1193: a proof *)

(* HOL4 word_to_wordProofScript.sml:1195-1197: a proof *)

(* HOL4 word_to_wordProofScript.sml:1199-1203: a proof *)

(* HOL4 word_to_wordProofScript.sml:1205-1209: a proof *)

(* HOL4 word_to_wordProofScript.sml:1211-1215: a proof *)

(* HOL4 word_to_wordProofScript.sml:1217-1221: a proof *)

(* HOL4 word_to_wordProofScript.sml:1223-1227: a proof *)

(* HOL4 word_to_wordProofScript.sml:1229-1233: a proof *)

(* HOL4 word_to_wordProofScript.sml:1235-1239: a proof *)

(* HOL4 word_to_wordProofScript.sml:1241-1243: a proof *)

(* HOL4 word_to_wordProofScript.sml:1245-1249: a proof *)

(* HOL4 word_to_wordProofScript.sml:1251-1255: a proof *)

(* HOL4 word_to_wordProofScript.sml:1257-1261: a proof *)

(* HOL4 word_to_wordProofScript.sml:1263-1274: a proof *)

(* HOL4 word_to_wordProofScript.sml:1276-1286: a proof *)

(* HOL4 word_to_wordProofScript.sml:1288-1345: a proof *)

(* HOL4 word_to_wordProofScript.sml:1347-1441: a proof *)

(* HOL4 word_to_wordProofScript.sml:1443-1562: a proof *)
   (* Manual simulation for Result *)
(* HOL4 word_to_wordProofScript.sml:1564-1615: a proof *)
   (* Manual simulation for Exceptions *)
(* HOL4 word_to_wordProofScript.sml:1617-1690: a proof *)

(* HOL4 word_to_wordProofScript.sml:1692: a proof *)

(* HOL4 word_to_wordProofScript.sml:1694-2098: code that the source has in a
   comment *)

(******** more on no_mt **********)

let no_mt_remove_must_terminate_const = prove
 (`no_mt prog ==> remove_must_terminate prog = prog`,
  CHEAT_TAC);;

let no_mt_full_compile_single = prove
 (`no_mt (SND (SND (FST x))) ==>
   full_compile_single tt kk aa c x =
   word_to_word_compile_single tt kk aa c x`,
  CHEAT_TAC);;

let no_mt_code_full_compile_single = prove
 (`no_mt_code (fromAList progs) /\
   ALL_DISTINCT (MAP FST progs) /\
   LENGTH x = LENGTH progs ==>
   MAP (full_compile_single tt kk aa co) (ZIP progs x) =
   MAP (word_to_word_compile_single tt kk aa co) (ZIP progs x)`,
  CHEAT_TAC);;

(*** code_rel_ext ***)

let code_rel_ext_def = new_definition
  `code_rel_ext code l <=>
   (!n p_1 p_2.
      SOME (p_1,p_2) = sptree_lookup n code ==>
      (?t' k' a' c' col.
        SOME
        (SND (full_compile_single t' k' a' c' ((n,p_1,p_2),col))) =
        sptree_lookup n l))`;;

(* HOL4 word_to_wordProofScript.sml:2154: ML code, not ported *)

let code_rel_ext_word_to_word = prove
 (`!code c1 col code'.
     word_to_word_compile c1 c2 code = (col,code') ==>
     code_rel_ext (fromAList code) (fromAList code')`,
  CHEAT_TAC);;

let no_mt_code_rel_ext = prove
 (`no_mt_code cd1 /\
   code_rel_ext cd1 cd2 ==>
   word_to_wordProof_code_rel cd1 cd2`,
  CHEAT_TAC);;

(**** more on no_share_inst ****)

let code_rel_no_share_inst = prove
 (`wordSem_find_code op args c1 sz = SOME v /\
   word_to_wordProof_code_rel c1 c2 /\
   no_share_inst (FST (SND v)) /\
   wordSem_find_code op args c2 sz = SOME v' ==>
   no_share_inst (FST (SND v'))`,
  CHEAT_TAC);;

(***** word_to_word semantics correctness for Pancake *****)

let panLang_compile_word_to_word_thm = prove
 (`word_to_wordProof_code_rel (wordSem_state_code
  (st:('a,'c,'ffi)wordSem_state)) l /\
   no_install_code (wordSem_state_code st) /\ no_alloc_code
     (wordSem_state_code st) /\ no_mt_code (wordSem_state_code st) /\
   (sptree_domain (wordSem_state_code st) = sptree_domain l) /\
   gc_fun_const_ok (wordSem_state_gc_fun st) ==>
   (?perm' clk.
     let prog = word_Call NONE (SOME start) [0] NONE in
       let (res,rst) = wordSem_evaluate (prog,wordSem_state_permute_fupd (K
         perm') st) in
         if res = SOME wordSem_Error then T else let (res1,rst1) =
           wordSem_evaluate (prog,wordSem_state_code_fupd (K l) st) in
             res1 = res /\ wordSem_state_clock
             rst1 = wordSem_state_clock rst /\ wordSem_state_ffi
             rst1 = wordSem_state_ffi rst /\ wordSem_state_stack_max
             rst1 = wordSem_state_stack_max rst)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_to_word_compile_semantics = prove
 (cake_as_vars (fun () ->
    `word_to_word_compile wconf acomf wprog0 = (col,wprog) /\
     gc_fun_const_ok (wordSem_state_gc_fun s) /\
     no_install_code (fromAList wprog0) /\
     no_alloc_code (fromAList wprog0) /\
     no_install_code (wordSem_state_code s) /\ no_alloc_code
       (wordSem_state_code s) /\
     no_mt_code (fromAList wprog0) /\
     ALL_DISTINCT (MAP FST wprog0) /\ wordSem_state_stack s = []
       /\ wordSem_state_code
     // start = lc + first_name ∧
     // EL lc wprog0 = (start, v) ∧
     t = fromAList wprog /\ sptree_lookup 0 (wordSem_state_locals t) =
       SOME (word_Loc 1 0) /\
     t = wordSem_state_code_fupd (K (wordSem_state_code t)) s
       /\ wordSem_state_code
     s = fromAList wprog0 /\ ~(wordSem_semantics
       (s:('a,'b,'ffi)wordSem_state) start = ffi_Fail) ==>
     wordSem_semantics s start =
     wordSem_semantics (t:('a,'b,'ffi)wordSem_state) start`),
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["conf";
   "first_name"];;

(* and the interface *)
let _ = unhide_overloads ();;
