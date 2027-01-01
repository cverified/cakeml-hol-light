(* ======================================================== *)
(*  word_elimProof: ported from HOL4's
    compiler/backend/proofs/word_elimProofScript.sml
    A proof theory about word_elim.ml, with 12 definitions and 54
    theorems.  Needed by word_to_wordProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for word_elim
*)

needs "basis/pure/mllist.ml";;
needs "compiler/backend/semantics/wordConvs.ml";;
needs "compiler/backend/semantics/wordProps.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_elim.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/spt_closure.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "word_elimProof"
  ["mllist"; "wordConvs"; "wordLang"; "wordProps"; "wordSem"; "word_elim"];;

let _ = do_list hide_constant ["addr"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;


let _ = do_list hide_constant ["mem"];;
(* HOL4 word_elimProofScript.sml:11-13: an overload that the source brings
   to the front: domain, written out as sptree_domain *)

(**************************** ANALYSIS LEMMAS *****************************)

let lookup_analyse_word_code = prove
 (`!code n arity prog.
   ALOOKUP code n = SOME (arity,prog) ==> sptree_lookup n
     (analyse_word_code code) = SOME (find_word_ref prog)`,
  CHEAT_TAC);;

let remove_word_code_thm = prove
 (`!n (reachable:1 spt) l.
   ALL_DISTINCT (MAP FST l) ==> (!v. (n IN sptree_domain reachable /\ MEM
     (n,v) l <=>
      MEM (n,v) (remove_word_code reachable l)))`,
  CHEAT_TAC);;


(**************************** DEFINITIONS *****************************)

let dest_word_loc_def = new_definition
  `dest_word_loc x1 =
     match x1 with
       // 'a word_loc = Word ('a word) | Loc num num
     word_Loc n _ -> SOME n
     | (_:'a word_loc) -> NONE`;;

let dest_result_loc_def = new_definition
  `dest_result_loc x1' =
     match x1' with
       SOME (wordSem_Result w ns) ->
       UNIONS (set_of_list (MAP (\x. match (dest_word_loc x) with NONE -> {}
         | SOME x -> {x}) ns))
     | SOME (wordSem_Exception w (word_Loc n n0)) -> {n}
     | _ -> {}`;;

(* TODO could do alt def using toAList -
    not necessary though, may not be cleaner *)
let get_locals_def,get_locals_ind = define_rec
  `// locals : ('a word_loc) num_map
   (get_locals (LN:('a word_loc) spt) = LN) /\
   (get_locals (LS a) = match (dest_word_loc a) with SOME n -> sptree_insert n
    one LN
            | NONE -> LN) /\
   (get_locals (BN t1 t2) = sptree_union (get_locals t1) (get_locals t2)) /\
   (get_locals (BS t1 a t2) =
            let t = (sptree_union (get_locals t1) (get_locals t2)) in
                match (dest_word_loc a) with SOME n -> sptree_insert n one
                    t
                    | NONE -> t)`;;

let domain_get_locals_lookup = prove
 (`!n t. n IN sptree_domain (get_locals t) <=> (?k n1. sptree_lookup k t =
  SOME (word_Loc n n1))`,
  CHEAT_TAC);;

let get_locals_insert_Loc = prove
 (`!k n1 n0 (locals:('a word_loc) spt).
      sptree_domain (get_locals (sptree_insert k (word_Loc n1 n0) locals))
        SUBSET
          sptree_domain (get_locals locals) UNION {n1}`,
  CHEAT_TAC);;

let get_locals_insert = prove
 (`!k v (locals:('a word_loc) spt).
      sptree_domain (get_locals (sptree_insert k v locals)) SUBSET
      sptree_domain (get_locals locals) UNION (match dest_word_loc v with
        NONE -> {} | SOME n -> {n})`,
  CHEAT_TAC);;

(*TODO fix conflict with get_store in WordSem*)
let word_elimProof_get_store_def = new_definition
  `// store : store_name |-> 'a word_loc
   word_elimProof_get_store (st:(store_name,'a word_loc)fmap) =
       let locSet = SET_TO_LIST (FRANGE st) in
       let locList = MAP THE (FILTER IS_SOME (MAP dest_word_loc locSet)) in
       FOLDL (\acc loc. sptree_insert loc one acc) LN locList`;;

let domain_get_store = prove
 (`!n store. n IN sptree_domain (word_elimProof_get_store store) <=>
      (?k n1. FLOOKUP store k = SOME (word_Loc n n1))`,
  CHEAT_TAC);;

let get_store_update = prove
 (`!store k v.
      sptree_domain (word_elimProof_get_store (store |+ (k,v))) SUBSET
          sptree_domain (word_elimProof_get_store store) UNION (match
            dest_word_loc v with NONE -> {} | SOME n -> {n})`,
  CHEAT_TAC);;

let get_num_wordloc_alist_def = new_definition
  `get_num_wordloc_alist (l:(num#'a word_loc) list) =
       let locs = MAP THE (FILTER IS_SOME (MAP (dest_word_loc o SND) l)) in
       FOLDL (\acc loc. sptree_insert loc one acc) LN locs`;;

let get_num_wordloc_alist_thm = prove
 (`!n e l. (?n0. MEM (word_Loc n n0) (MAP SND l)) <=>
      n IN sptree_domain (get_num_wordloc_alist l)`,
  CHEAT_TAC);;

let get_num_wordloc_alist_get_locals = prove
 (`!e.
      sptree_domain (get_locals (fromAList e)) SUBSET sptree_domain
        (get_num_wordloc_alist e)`,
  CHEAT_TAC);;

let get_locals_union_subset = prove
 (`!A B.
   sptree_domain (get_locals (sptree_union A B)) SUBSET (sptree_domain
     (sptree_union (get_locals A) (get_locals B)))`,
  CHEAT_TAC);;

make_size "stack_frame";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let word_elimProof_get_stack_def,word_elimProof_get_stack_ind = define_wf
  `MEASURE (\x0. list_size (stack_frame_size (\x. 0)) x0)`
  `// stack : ('a stack_frame) list
   (word_elimProof_get_stack [] = (LN:1 spt)) /\
   (word_elimProof_get_stack (CONS (StackFrame lsz e0 e _) xs) =
            ((sptree_union (sptree_union (get_num_wordloc_alist e0)
                (get_num_wordloc_alist e)) (word_elimProof_get_stack
                xs)):1 spt))`;;

(* HOL4 word_elimProofScript.sml:210: ML code, not ported *)

let get_stack_hd_thm = prove
 (`!stack' dr l0 l opt t.
      sptree_domain (word_elimProof_get_stack stack') SUBSET dr /\
      stack' = CONS (StackFrame lsz l l0 opt) t ==> sptree_domain
        (get_locals (sptree_union (fromAList l0) (fromAList l))) SUBSET dr /\
        sptree_domain (word_elimProof_get_stack t) SUBSET dr`,
  CHEAT_TAC);;

let get_stack_LASTN = prove
 (`!stack' n. sptree_domain (word_elimProof_get_stack (LASTN n stack'))
  SUBSET sptree_domain (word_elimProof_get_stack stack')`,
  CHEAT_TAC);;

let get_stack_CONS = prove
 (`!h t. sptree_domain (word_elimProof_get_stack [h]) SUBSET sptree_domain
  (word_elimProof_get_stack (CONS h t)) /\
      sptree_domain (word_elimProof_get_stack t) SUBSET sptree_domain
        (word_elimProof_get_stack (CONS h t))`,
  CHEAT_TAC);;

let get_stack_enc_stack = prove
 (`!stack' reachable.
   sptree_domain (word_elimProof_get_stack stack') SUBSET sptree_domain
     reachable ==> (!e.
   MEM e (wordSem_enc_stack stack') ==> (match dest_word_loc e with NONE ->
     {} | SOME n -> {n}) SUBSET
      sptree_domain reachable)`,
  CHEAT_TAC);;

let get_stack_dec_stack = prove
 (`!locs stack' reachable new_stack.
   (!n n0. MEM (word_Loc n n0) locs ==> n IN sptree_domain reachable) /\
   sptree_domain (word_elimProof_get_stack stack') SUBSET sptree_domain
     reachable /\
   wordSem_dec_stack locs stack' = SOME new_stack ==> sptree_domain
     (word_elimProof_get_stack new_stack) SUBSET sptree_domain reachable`,
  CHEAT_TAC);;

let get_memory_def = new_definition
  `// 'a word -> 'a word_loc
   get_memory (mem':'a word->'a word_loc) (mdom:'a word->bool) =
       let locSet = SET_TO_LIST (IMAGE mem' mdom) in
       let locList = MAP THE (FILTER IS_SOME (MAP dest_word_loc locSet)) in
       FOLDL (\acc loc. sptree_insert loc one acc) LN locList`;;

let FINITE_mdom_mem = prove
 (`!mdom. FINITE mdom ==> FINITE {mem x | x IN mdom}`,
  CHEAT_TAC);;

let domain_get_memory = prove
 (`!mem' (mdom:'a word->bool) n.
     n IN sptree_domain (get_memory mem' mdom) <=>
       (?k n1. k IN mdom /\ mem' k = word_Loc n n1)`,
  CHEAT_TAC);;

let get_memory_update = prove
 (`!k v (memory':'a word->'a word_loc) (mdomain:'a word->bool).
      (sptree_domain (get_memory ((k =+ v) memory') mdomain)) SUBSET
          (sptree_domain (get_memory memory' mdomain)) UNION (match
            (dest_word_loc v) with NONE -> {} | SOME n -> {n})`,
  CHEAT_TAC);;

let find_loc_state_def = new_definition
  `find_loc_state s =
       let loc = (get_locals (wordSem_state_locals s)) in
       let sto = (word_elimProof_get_store (wordSem_state_store s)) in
       let sta = (word_elimProof_get_stack (wordSem_state_stack s)) in
       let mem' = (get_memory (wordSem_state_memory s)
         (wordSem_state_mdomain s)) in
       sptree_union (sptree_union loc sto) (sptree_union sta mem')`;;

let domain_find_loc_state = prove
 (`!s. sptree_domain (find_loc_state s) =
      sptree_domain (get_locals (wordSem_state_locals s)) UNION
        sptree_domain (word_elimProof_get_store (wordSem_state_store s)) UNION
      sptree_domain (word_elimProof_get_stack (wordSem_state_stack s))
        UNION sptree_domain (get_memory (wordSem_state_memory s)
        (wordSem_state_mdomain s))`,
  CHEAT_TAC);;

let word_elimProof_code_rel_def = new_definition
  `word_elimProof_code_rel (reachable:1 spt) s_code (t_code:(num#'a word_prog)
  spt) =
       (!n. n IN sptree_domain reachable ==>
           sptree_lookup n s_code = sptree_lookup n t_code)`;;

let code_closed_def = new_definition
  `code_closed reachable c1 <=> (?code1. c1 = fromAList code1 /\
       (!n m. n IN sptree_domain reachable /\
       is_reachable (analyse_word_code code1) n m ==>
       m IN sptree_domain reachable))`;;

let gc_no_new_locs_def = new_definition
  `gc_no_new_locs (g:('a word_loc) list#('a word->'a word_loc)#('a
  word->bool)#(store_name,'a word_loc)fmap->(('a word_loc) list#('a word->'a
  word_loc)#(store_name,'a word_loc)fmap) option) <=> (!sta mem' mdom sto wl
  mem1 sto1 sta1.
       (g (wordSem_enc_stack sta,mem',mdom,sto) = SOME (wl,mem1,sto1)) /\
        wordSem_dec_stack wl sta = SOME sta1 ==>
       sptree_domain (word_elimProof_get_stack sta1) SUBSET sptree_domain
         (word_elimProof_get_stack sta) /\
       sptree_domain (get_memory mem1 mdom) SUBSET sptree_domain (get_memory
         mem' mdom) /\
       sptree_domain (word_elimProof_get_store sto1) SUBSET sptree_domain
         (word_elimProof_get_store sto))`;;

let word_state_rel_def = new_definition
  `word_state_rel (reachable:1 spt) t s <=> wordSem_state_locals
       s = wordSem_state_locals t /\ wordSem_state_fp_regs
       s = wordSem_state_fp_regs t /\ wordSem_state_store
       s = wordSem_state_store t /\ wordSem_state_stack
       s = wordSem_state_stack t /\ wordSem_state_memory
       s = wordSem_state_memory t /\ wordSem_state_mdomain
       s = wordSem_state_mdomain t /\ wordSem_state_sh_mdomain
       s = wordSem_state_sh_mdomain t /\ wordSem_state_permute
       s = wordSem_state_permute t /\ wordSem_state_compile
       s = wordSem_state_compile t /\ wordSem_state_compile_oracle
       s = wordSem_state_compile_oracle t /\ wordSem_state_code_buffer
       s = wordSem_state_code_buffer t /\ wordSem_state_data_buffer
       s = wordSem_state_data_buffer t /\ wordSem_state_gc_fun
       s = wordSem_state_gc_fun t /\ wordSem_state_handler
       s = wordSem_state_handler t /\ wordSem_state_clock
       s = wordSem_state_clock t /\ wordSem_state_termdep
       s = wordSem_state_termdep t /\ wordSem_state_be
       s = wordSem_state_be t /\ wordSem_state_ffi
       s = wordSem_state_ffi t /\ wordSem_state_locals_size
       s = wordSem_state_locals_size t /\ wordSem_state_stack_max
       s = wordSem_state_stack_max t /\ wordSem_state_stack_limit
       s = wordSem_state_stack_limit t /\ wordSem_state_stack_size
       s = wordSem_state_stack_size t /\
       word_elimProof_code_rel reachable (wordSem_state_code s)
         (wordSem_state_code t) /\
       sptree_domain (find_loc_state t) SUBSET sptree_domain (reachable)`;;


(**************************** OTHER LEMMAS *****************************)

let ALOOKUP_ZIP_SUCCESS = prove
 (`!x y k v.
   LENGTH x = LENGTH y ==> ALOOKUP (ZIP x y) k = SOME v ==> MEM v y`,
  CHEAT_TAC);;

let get_vars_locals = prove
 (`!args s x y.
   wordSem_get_vars args s = SOME x /\ MEM y x ==> (?n. sptree_lookup n
     (wordSem_state_locals s) = SOME y)`,
  CHEAT_TAC);;

let get_vars_get_locals = prove
 (`!args s x n n1.
   wordSem_get_vars args s = SOME x /\ MEM (word_Loc n n1) x ==> n IN
     sptree_domain (get_locals (wordSem_state_locals s))`,
  CHEAT_TAC);;

let get_locals_fromList2 = prove
 (`!args s x t.
   wordSem_get_vars args s = SOME x /\ ~(x = []) /\ t = fromList2 x ==>
     sptree_domain (get_locals t) SUBSET sptree_domain (get_locals
     (wordSem_state_locals s))`,
  CHEAT_TAC);;

let get_locals_fromList2_extension = prove
 (`!x y ys.
   x IN sptree_domain (get_locals (fromList2 ys)) ==> x IN sptree_domain
     (get_locals (fromList2 (APPEND ys [y])))`,
  CHEAT_TAC);;

let get_locals_fromList2_FRONT = prove
 (`!args s x xf t.
   wordSem_get_vars args s = SOME x /\ ~(x = []) /\ xf = BUTLAST x /\ t =
     fromList2 xf ==> sptree_domain (get_locals t) SUBSET sptree_domain
     (get_locals (wordSem_state_locals s))`,
  CHEAT_TAC);;

let get_memory_write_bytearray_lemma = prove
 (`!mem' mdom reachable c r be'.
      sptree_domain (get_memory mem' mdom) SUBSET sptree_domain reachable
        ==> sptree_domain (get_memory (write_bytearray c r mem' mdom be') mdom)
        SUBSET
      sptree_domain reachable`,
  CHEAT_TAC);;

let stack_list_rearrange_lemma = prove
 (`!s dr locs opt lsz.
      sptree_domain (get_locals (wordSem_state_locals s)) SUBSET dr /\
      sptree_domain (word_elimProof_get_stack (wordSem_state_stack s))
        SUBSET dr ==>
      sptree_domain (word_elimProof_get_stack (CONS (StackFrame lsz (toAList
        (inter (wordSem_state_locals s) n)) (list_rearrange
        (wordSem_state_permute s 0)
   (sort key_val_compare (toAList (inter (wordSem_state_locals s) locs))))
     opt) (wordSem_state_stack s))) SUBSET dr`,
  CHEAT_TAC);;

let remove_word_code_thm_FST = prove
 (`!n (reachable:1 spt) l.
   ALL_DISTINCT (MAP FST l) ==> (n IN sptree_domain reachable /\ MEM n (MAP
     FST l) <=>
   MEM n (MAP FST (remove_word_code reachable l)))`,
  CHEAT_TAC);;

let remove_word_code_MAP_FST_lemma = prove
 (`!(reachable:1 spt).
      MAP FST (FILTER (\x. IS_SOME (sptree_lookup (FST x) reachable)) l) =
          FILTER (\x. IS_SOME (sptree_lookup x reachable)) (MAP FST l)`,
  CHEAT_TAC);;

(**************************** WORD STATE REL ***************************)

let word_state_rel_get_var = prove
 (`word_state_rel reachable s t ==> wordSem_get_var v t = wordSem_get_var v s`,
  CHEAT_TAC);;

let word_state_rel_get_store = prove
 (`word_state_rel reachable s t ==> wordSem_get_store v t = wordSem_get_store
  v s`,
  CHEAT_TAC);;

let word_state_rel_get_vars = prove
 (`word_state_rel reachable s t ==> wordSem_get_vars vs t = wordSem_get_vars
  vs s`,
  CHEAT_TAC);;

let word_state_rel_set_var = prove
 (`word_state_rel reachable s t /\
   (match dest_word_loc v with NONE -> {} | SOME n -> {n}) SUBSET
        sptree_domain reachable ==>
   word_state_rel reachable (wordSem_set_var n v s)
          (wordSem_set_var n v t)`,
  CHEAT_TAC);;

(*TODO maybe depreciate?*)
let word_state_rel_set_var_word = prove
 (`word_state_rel reachable s t ==>
   word_state_rel reachable (wordSem_set_var n (word_Word w) s)
          (wordSem_set_var n (word_Word w) t)`,
  CHEAT_TAC);;

(*TODO add assum to prove it*)
let word_state_rel_set_vars = prove
 (`word_state_rel reachable s t /\
   UNIONS
           (set_of_list
              (MAP (\x'. match dest_word_loc x' with NONE -> {} | SOME x ->
                {x})
                 l)) SUBSET sptree_domain reachable /\
   LENGTH l0 = LENGTH l ==>
   word_state_rel reachable (wordSem_set_vars l0 l s)
          (wordSem_set_vars l0 l t)`,
  CHEAT_TAC);;

(*This can be strengthened to an equality*)
let word_state_rel_set_fp_var = prove
 (`word_state_rel reachable s t ==>
   word_state_rel reachable (wordSem_set_fp_var n v s)
          (wordSem_set_fp_var n v t)`,
  CHEAT_TAC);;

let word_state_rel_word_exp = prove
 (`!s1 exp s2 reachable.
      word_state_rel reachable s1 s2 ==> wordSem_word_exp s2 exp =
        wordSem_word_exp s1 exp`,
  CHEAT_TAC);;

let word_state_rel_mem_load = prove
 (`word_state_rel reachable s t ==> wordSem_mem_load addr t =
  wordSem_mem_load addr s`,
  CHEAT_TAC);;

let word_state_rel_mem_load_32 = prove
 (`word_state_rel reachable s t ==>
   mem_load_32 (wordSem_state_memory s) (wordSem_state_mdomain s)
     (wordSem_state_be s) c =
   mem_load_32 (wordSem_state_memory t) (wordSem_state_mdomain t)
     (wordSem_state_be t) c`,
  CHEAT_TAC);;

let word_state_rel_get_fp_var = prove
 (`word_state_rel reachable s t ==> wordSem_get_fp_var v s =
  wordSem_get_fp_var v t`,
  CHEAT_TAC);;

let word_state_rel_assign_NONE = prove
 (`!reg exp s reachable t.
   word_state_rel reachable s t ==> (wordSem_assign reg exp s = NONE <=>
     wordSem_assign reg exp t = NONE)`,
  CHEAT_TAC);;

let word_state_rel_inst_NONE = prove
 (`!reachable s t i.
   word_state_rel reachable s t ==> (wordSem_inst i s = NONE <=>
     wordSem_inst i t = NONE)`,
  CHEAT_TAC);;

let word_state_rel_assign_SOME = prove
 (`word_state_rel reachable s t ==>
   (
     wordSem_assign reg exp s = (SOME s1) /\ wordSem_assign reg exp t =
       SOME t1 ==> word_state_rel reachable s1 t1)`,
  CHEAT_TAC);;

let word_state_rel_inst_SOME = prove
 (`!reachable s t i s1 t1. word_state_rel reachable s t ==>
   (wordSem_inst i s = SOME s1 /\ wordSem_inst i t = SOME t1 ==>
     word_state_rel reachable s1 t1)`,
  CHEAT_TAC);;

let word_state_rel_pop_env_NONE = prove
 (`!reachable s t.
   word_state_rel reachable s t ==> (wordSem_pop_env s = NONE <=>
     wordSem_pop_env t = NONE)`,
  CHEAT_TAC);;

let word_state_rel_pop_env = prove
 (`!reachable s t s1 l1 l2.
   word_state_rel reachable s t ==>
   wordSem_pop_env s = SOME (s1) ==> (?t1. wordSem_pop_env t = SOME (t1)
     /\ word_state_rel reachable s1 t1)`,
  CHEAT_TAC);;

let word_state_rel_jump_exc = prove
 (`!reachable s t s1 l1 l2.
   word_state_rel reachable s t ==>
   wordSem_jump_exc s = SOME (s1,l1,l2) ==> (?t1. wordSem_jump_exc t =
     SOME (t1,l1,l2) /\ word_state_rel reachable s1 t1)`,
  CHEAT_TAC);;

let word_state_rel_gc = prove
 (`!reachable s t s1.
   word_state_rel reachable s t /\ gc_no_new_locs (wordSem_state_gc_fun s)
     ==>
   wordSem_gc s = SOME s1 ==> (?t1. wordSem_gc t = SOME t1
     /\ word_state_rel reachable s1 t1)`,
  CHEAT_TAC);;

let word_state_rel_alloc = prove
 (`!reachable s t res c n s1.
   word_state_rel reachable s t /\ ~(res = SOME wordSem_Error)
     /\ gc_no_new_locs (wordSem_state_gc_fun s) ==> wordSem_alloc c n s =
     (res,s1) ==>
      (?t1. wordSem_alloc c n t = (res,t1) /\ word_state_rel reachable s1 t1
        /\
    dest_result_loc res SUBSET sptree_domain reachable)`,
  CHEAT_TAC);;

let const_writes_eq_Loc = prove
 (`!words a c m k l1 l2.
     const_writes a c words m k = word_Loc l1 l2 ==> m k = word_Loc l1 l2`,
  CHEAT_TAC);;
(*TODO move*)
let push_env_def2 = prove
 (`wordSem_push_env env handler s =
       (let l0 = toAList (FST env) in
        let (l,permute) = env_to_list (SND env) (wordSem_state_permute s) in
        let handler = (match handler with NONE -> NONE | SOME (w,h,l1,l2) ->
          SOME (wordSem_state_handler s,l1,l2)) in
       let stack' = CONS (StackFrame (wordSem_state_locals_size s) l0 l
         handler) (wordSem_state_stack s) in wordSem_state_handler_fupd (K
         (match handler with NONE -> wordSem_state_handler s | SOME x -> LENGTH
         (wordSem_state_stack s))) (wordSem_state_permute_fupd (K permute)
         (wordSem_state_stack_max_fupd (K (OPTION_MAP2 MAX
         (wordSem_state_stack_max s) (stack_size stack')))
         (wordSem_state_stack_fupd (K stack')
        s))))`,
  CHEAT_TAC);;

(**************************** MAIN LEMMAS *****************************)
(* [local] *)
let get_locals_inter_subset = prove
 (`sptree_domain (get_locals (inter a b)) SUBSET sptree_domain (get_locals a)`,
  CHEAT_TAC);;

let word_removal_lemma = prove
 (`!program state result new_state reachable removed_state.
      wordSem_evaluate (program,state) = (result,new_state) /\ ~(result =
        SOME wordSem_Error) /\ word_state_rel reachable state removed_state /\
      gc_no_new_locs (wordSem_state_gc_fun state) /\
      wordConvs_no_install program /\ no_install_code (wordSem_state_code
        state) /\
      no_install_code (wordSem_state_code removed_state) /\
      sptree_domain (find_word_ref program) SUBSET sptree_domain (reachable)
        /\
      code_closed reachable (wordSem_state_code state) ==> (?s.
          wordSem_evaluate (program,removed_state) = (result,s) /\
          word_state_rel reachable new_state s /\
          (dest_result_loc result) SUBSET sptree_domain (reachable))`,
  CHEAT_TAC);;

(* HOL4 word_elimProofScript.sml:989-992: a proof *)

(* HOL4 word_elimProofScript.sml:994-996: a proof *)

(* HOL4 word_elimProofScript.sml:998-1006: a proof *)

(* HOL4 word_elimProofScript.sml:1008-1014: a proof *)

(* HOL4 word_elimProofScript.sml:1016-1023: a proof *)

(* HOL4 word_elimProofScript.sml:1025-1035: a proof *)

(* HOL4 word_elimProofScript.sml:1037-1044: a proof *)

(* HOL4 word_elimProofScript.sml:1046-1052: a proof *)

(* HOL4 word_elimProofScript.sml:1054-1065: a proof *)

(* HOL4 word_elimProofScript.sml:1067-1079: a proof *)

(* HOL4 word_elimProofScript.sml:1081-1093: a proof *)

(* HOL4 word_elimProofScript.sml:1095-1108: a proof *)

(* HOL4 word_elimProofScript.sml:1110-1132: a proof *)

(* HOL4 word_elimProofScript.sml:1134-1159: a proof *)

(* HOL4 word_elimProofScript.sml:1161-1176: a proof *)

(* HOL4 word_elimProofScript.sml:1178-1186: a proof *)

(* HOL4 word_elimProofScript.sml:1188-1203: a proof *)

(* HOL4 word_elimProofScript.sml:1205-1217: a proof *)

(* HOL4 word_elimProofScript.sml:1219-1232: a proof *)

(* HOL4 word_elimProofScript.sml:1234-1254: a proof *)

(* HOL4 word_elimProofScript.sml:1256-1274: a proof *)

(* HOL4 word_elimProofScript.sml:1276-1295: a proof *)

(* HOL4 word_elimProofScript.sml:1297-1542: a proof *)

(* HOL4 word_elimProofScript.sml:1544-1599: a proof *)

(* HOL4 word_elimProofScript.sml:1601: a proof *)

(**************************** WORD_REMOVAL_THM *****************************)

let word_removal_thm = prove
 (`!start' state result new_state r reachable code1.
      wordSem_evaluate (word_Call NONE (SOME start') [0] NONE,state) =
          (result,new_state) /\ ~(result = SOME wordSem_Error)
            /\ wordSem_state_code state = fromAList code1 /\
      sptree_domain (find_loc_state state) SUBSET sptree_domain reachable /\
      gc_no_new_locs (wordSem_state_gc_fun state) /\
      reachable = closure_spt (sptree_insert start' one LN)
        (analyse_word_code code1) /\
      ALL_DISTINCT (MAP FST code1) /\ no_install_code (wordSem_state_code
        state) ==> (?s.
          wordSem_evaluate (word_Call NONE (SOME start') [0]
            NONE,wordSem_state_code_fupd (K
                  (fromAList (remove_word_code reachable code1)))
              state) = (result,s))`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["addr";
   "mem"];;

(* and the interface *)
let _ = unhide_overloads ();;
