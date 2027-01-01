(* ======================================================== *)
(*  bvlSem: ported from HOL4's
    compiler/backend/semantics/bvlSemScript.sml
    A definition theory, with 23 definitions, 4 datatypes and 10
    theorems.  Needed by 18 files of the port.  *)
(* ======================================================== *)

(*
  The formal semantics of BVL
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvl.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_to_bvl.ml";;
(* for closure_tag and num_added_globals *)
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "lib/integer_word.ml";;
needs "lib/lprefix_lub.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "bvlSem"
  ["backendProps"; "bvl"; "closSem"; "clos_to_bvl"];;

let _ = do_list hide_constant ["str"];;

(* --- Semantics of BVL --- *)

let bvlSem_ref_INDUCT,bvlSem_ref_RECURSION = define_datatype
  "bvlSem_ref =
     bvlSem_ValueArray ('a list)
   | bvlSem_ByteArray bool (word8 list)
     // T = compare-by-contents, immutable
     // F = compare-by-pointer, mutable
     // in closLang all are ByteArray F,
     // ByteArray T introduced in BVL to implement ByteVector
   | bvlSem_Thunk thunk_mode ('a)
   | bvlSem_MutBlock num bool ('a list) ('a) ('a list)";;

(* these parts are shared by bytecode and, if bytecode is to be supported, need
   to move to a common ancestor *)

let bvlSem_v_INDUCT,bvlSem_v_RECURSION = define_datatype
  "bvlSem_v =
     bvlSem_Number int
     // integer
   | bvlSem_Word64 word64
     // 64-bit word
   | bvlSem_Block num (bvlSem_v list)
     // cons block: tag and payload
   | bvlSem_CodePtr num
     // code pointer
   | bvlSem_RefPtr bool num
     // pointer to ref cell, bool is T if Eq test is allows
  ";;

let bvlSem_Boolv_def = new_definition
  `bvlSem_Boolv b = bvlSem_Block (bool_to_tag b) []`;;

let bvlSem_Unit_def = new_definition
  `bvlSem_Unit = bvlSem_Block (tuple_tag) []`;;

(* -- *)

let bvlSem_state_FIELDS = define_record "bvlSem_state"
  ["globals","(bvlSem_v option) list";
   "refs","(num,bvlSem_v bvlSem_ref)fmap";
   "clock","num";
   "compile","'c->(num#num#bvl_exp) list->(word8 list#word64 list#'c) option";
   "compile_oracle","num->'c#(num#num#bvl_exp) list";
   "code","(num#bvl_exp) spt";
   "ffi","'ffi ffi_state"];;

make_size "bvlSem_v";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let bvlSem_v_to_list_def,bvlSem_v_to_list_ind = define_wf
  `MEASURE (\x0. bvlSem_v_size x0)`
  `bvlSem_v_to_list x1 =
     match x1 with
       bvlSem_Block tag [] ->
        if tag = nil_tag then SOME [] else NONE
     | bvlSem_Block tag [h; bt] ->
        if tag = cons_tag then
          (match bvlSem_v_to_list bt with SOME t -> SOME (CONS h t)
           | _ -> NONE)
        else NONE
     | _ -> NONE`;;

let bvlSem_list_to_v_def,bvlSem_list_to_v_ind = define_rec
  `(bvlSem_list_to_v [] = bvlSem_Block nil_tag []) /\
   (bvlSem_list_to_v (CONS v vs) = bvlSem_Block cons_tag [v;
    bvlSem_list_to_v vs])`;;

let isClos_def = new_definition
  `bvlSem_isClos t1 l1 = (((t1 = closure_tag) \/ (t1 = partial_app_tag))
  /\ ~(l1 = []))`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
(* the clauses of the source overlap -- a later one says
   Eq_type_error of a pair that an earlier one has already given a
   value -- and HOL4 takes the first that matches, so the port
   writes them as a match, which takes the first arm (see
   ml/lib/define.ml, "A definition whose clauses overlap").  As a
   list of clauses they would be inconsistent. *)
let bvlSem_do_eq_def,bvlSem_do_eq_ind = define_wf
  `MEASURE (sum_measure (\(x0,x1,x2). (\x. 0) x0 + bvlSem_v_size x1 +
  bvlSem_v_size x2) (\(x0,x1,x2). (\x. 0) x0 + bvlSem_v_size1 x1 +
  bvlSem_v_size1 x2))`
  `(bvlSem_do_eq refs x2 x3 =
      match (x2,x3) with
        (bvlSem_CodePtr _,_) -> Eq_type_error
      | (_,bvlSem_CodePtr _) -> Eq_type_error
      | (bvlSem_Number n1,bvlSem_Number n2) -> (Eq_val (n1 = n2))
      | (bvlSem_Number _,_) -> Eq_type_error
      | (_,bvlSem_Number _) -> Eq_type_error
      | (bvlSem_Word64 w1,bvlSem_Word64 w2) -> (Eq_val (w1 = w2))
      | (bvlSem_Word64 _,_) -> Eq_type_error
      | (_,bvlSem_Word64 _) -> Eq_type_error
      | (bvlSem_RefPtr b1 n1,bvlSem_RefPtr b2 n2) ->
        if b1 /\ b2 then
         (match (FLOOKUP refs n1,FLOOKUP refs n2) with
            (SOME (bvlSem_ByteArray T bs1),SOME (bvlSem_ByteArray T bs2))
                -> Eq_val (bs1 = bs2)
          | (SOME (bvlSem_ByteArray T bs1),_) -> Eq_type_error
          | (_,SOME (bvlSem_ByteArray T bs2)) -> Eq_type_error
          | _ -> Eq_val (n1 = n2))
        else Eq_type_error
      | (bvlSem_RefPtr _ _,_) -> Eq_type_error
      | (_,bvlSem_RefPtr _ _) -> Eq_type_error
      | (bvlSem_Block t1 l1,bvlSem_Block t2 l2) ->
       if bvlSem_isClos t1 l1 \/ bvlSem_isClos t2 l2 then if bvlSem_isClos
           t1 l1 /\ bvlSem_isClos t2 l2 then Eq_val T else Eq_type_error
       else if (t1 = t2) /\ (LENGTH l1 = LENGTH l2) then bvlSem_do_eq_list
           refs l1 l2
            else Eq_val F) /\
   (bvlSem_do_eq_list refs x2' x3' =
      match (x2',x3') with
        ([],[]) -> Eq_val T
      | (CONS v1 vs1,CONS v2 vs2) ->
       (match bvlSem_do_eq refs v1 v2 with Eq_val T -> bvlSem_do_eq_list
           refs vs1 vs2
       | Eq_val F -> Eq_val F
       | bad -> bad)
      | (_,_) -> Eq_val F)`;;
add_simp bvlSem_do_eq_def;;

(* HOL4 bvlSemScript.sml:116: the overload Error, which the port expands *)

let bvlSem_v_to_bytes_def = new_definition
  `bvlSem_v_to_bytes lv = some (\(ns:word8 list).
                     bvlSem_v_to_list lv = SOME (MAP (bvlSem_Number o (&)
                       o w2n) ns))`;;

let bvlSem_v_to_words_def = new_definition
  `bvlSem_v_to_words lv = some (\ns. bvlSem_v_to_list lv = SOME (MAP
  bvlSem_Word64 ns))`;;

(* HOL4 bvlSemScript.sml:127: the ML values that the definitions below
   antiquote *)

let bvlSem_do_install_def = new_definition
  `bvlSem_do_install vs (s:('c,'ffi)bvlSem_state) =
       (match vs with [v1; v2] ->
            (match (bvlSem_v_to_bytes v1,bvlSem_v_to_words v2) with (SOME
              bytes,SOME data) ->
                let (cfg,progs) = bvlSem_state_compile_oracle s 0 in
                let new_oracle = misc_shift_seq 1
                  (bvlSem_state_compile_oracle s) in
                 (if DISJOINT (sptree_domain (bvlSem_state_code s))
                   (set_of_list (MAP FST progs)) /\
                     ALL_DISTINCT (MAP FST progs) then
                  (match bvlSem_state_compile s cfg progs,progs with SOME
                    (bytes',data',cfg'),CONS (k,prog) _ ->
                       if bytes = bytes' /\ data = data' /\ FST (new_oracle
                         0) = cfg' then
                         let s' = bvlSem_state_compile_oracle_fupd (K
                           new_oracle) (bvlSem_state_code_fupd (K (sptree_union
                           (bvlSem_state_code s) (fromAList progs)))
                           s) in
                           Rval (bvlSem_CodePtr k,s')
                       else Rerr (Rabort Rtype_error)
                   | _ -> Rerr (Rabort Rtype_error))
                   else Rerr (Rabort Rtype_error))
             | _ -> Rerr (Rabort Rtype_error))
        | _ -> Rerr (Rabort Rtype_error))`;;

(* the clauses in two quotations: t is num and mlstring, which one quotation
   cannot typecheck *)
let do_part_def = define_cases_clauses
  [`(bvlSem_do_part m (clos_Int i) refs = (bvlSem_Number i,refs)) /\
    (bvlSem_do_part m (clos_W64 w) refs = (bvlSem_Word64 w,refs)) /\
    (bvlSem_do_part m (clos_Con t ns) refs = (bvlSem_Block t (MAP m
    ns),refs))`;
   `bvlSem_do_part m (clos_Str t) refs =
      let ptr = (minimal ptr. ~(ptr IN FDOM refs)) in
      let bytes = MAP (n2w o ORD) (explode t) in
        (bvlSem_RefPtr T ptr,refs |+ (ptr,((bvlSem_ByteArray T
            bytes):bvlSem_v bvlSem_ref)))`];;

let do_build_def,do_build_ind = define_rec
  `(bvlSem_do_build m i [] refs = (m (i - 1),refs)) /\
   (bvlSem_do_build m i (CONS p rest) refs =
      let (x,refs1) = bvlSem_do_part m p refs in
        bvlSem_do_build ((i =+ x) m) (i + 1) rest refs1)`;;

let do_build_const_def = new_definition
  `bvlSem_do_build_const xs refs = bvlSem_do_build (\x. bvlSem_Number (&0))
  0 xs refs`;;
(* same as closSem$do_int_app *)
let bvlSem_do_int_app_def = new_definition
  `bvlSem_do_int_app x1 x2 =
   match (x1,x2) with
     (clos_Const n,[]) -> SOME (bvlSem_Number n)
   | (clos_Add,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME (bvlSem_Number
     (n1 + n2))
   | (clos_Sub,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME (bvlSem_Number
     (n1 - n2))
   | (clos_Mult,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME (bvlSem_Number
     (n1 * n2))
   | (clos_Div,[bvlSem_Number n1; bvlSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (bvlSem_Number (n1 / n2)))
   | (clos_Mod,[bvlSem_Number n1; bvlSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (bvlSem_Number (n1 % n2)))
   | (clos_Less,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME (bvlSem_Boolv
     (n1 < n2))
   | (clos_LessEq,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME
     (bvlSem_Boolv (n1 <= n2))
   | (clos_Greater,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME
     (bvlSem_Boolv (n1 > n2))
   | (clos_GreaterEq,[bvlSem_Number n1; bvlSem_Number n2]) -> SOME
     (bvlSem_Boolv (n1 >= n2))
   | (clos_LessConstSmall n,[bvlSem_Number i]) ->
         (if (&0) <= i /\ i <= (&1000000) /\ n < 1000000 then
           SOME (bvlSem_Boolv (i < &n)) else NONE)
   | ((op:clos_int_op),(vs:bvlSem_v list)) -> NONE`;;

let do_int_app_eq_some = prove
 (`(!n. bvlSem_do_int_app (clos_Const n) vs = SOME res ==>
     vs = [] /\ res = bvlSem_Number n) /\
   (bvlSem_do_int_app (clos_Add) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Number (n1 + n2))) /\
   (bvlSem_do_int_app (clos_Sub) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Number (n1 - n2))) /\
   (bvlSem_do_int_app (clos_Mult) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Number (n1 * n2))) /\
   (bvlSem_do_int_app (clos_Div) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ ~(n2 = (&0))
       /\ res = bvlSem_Number (n1 / n2))) /\
   (bvlSem_do_int_app (clos_Mod) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ ~(n2 = (&0))
       /\ res = bvlSem_Number (n1 % n2))) /\
   (bvlSem_do_int_app (clos_Less) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Boolv (n1 < n2))) /\
   (bvlSem_do_int_app (clos_LessEq) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Boolv (n1 <= n2))) /\
   (bvlSem_do_int_app (clos_Greater) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Boolv (n1 > n2))) /\
   (bvlSem_do_int_app (clos_GreaterEq) vs = SOME res ==>
     (?n1 n2. vs = [bvlSem_Number n1; bvlSem_Number n2] /\ res =
       bvlSem_Boolv (n1 >= n2))) /\
   (!n. bvlSem_do_int_app (clos_LessConstSmall n) vs = SOME res ==>
     (?i. vs = [bvlSem_Number i] /\ (&0) <= i /\ i <= (&1000000) /\ n <
       1000000 /\ res = bvlSem_Boolv (i < &n)))`,
  CHEAT_TAC);;

(* same as closSem$do_word_app *)
let bvlSem_do_word_app_def = new_definition
  `bvlSem_do_word_app x1' ws =
     match (x1',ws) with
       (WordOpw ast_W8 opw,[bvlSem_Number n1; bvlSem_Number n2]) ->
          (match some (\((w1:word8),(w2:word8)). n1 = &(w2n w1) /\ n2 =
            &(w2n w2)) with NONE -> NONE
           | SOME (w1,w2) -> SOME (bvlSem_Number (&(w2n (opw_lookup opw w1
             w2)))))
     | (WordOpw ast_W64 opw,[bvlSem_Word64 w1; bvlSem_Word64 w2]) ->
           SOME (bvlSem_Word64 (opw_lookup opw w1 w2))
     | (WordTest ast_W8 test,[bvlSem_Number n1; bvlSem_Number n2]) ->
          (if (&0) <= n1 /\ n1 < (&256) /\ (&0) <= n2 /\ n2 < (&256) then
             (match test with ast_Equal -> SOME (bvlSem_Boolv (n1 = n2))
              | ast_Compare cmp -> SOME (bvlSem_Boolv
                (semanticPrimitives_int_cmp cmp n1 n2))
              | _ -> NONE)
           else NONE)
     | (WordShift ast_W8 sh n,[bvlSem_Number i]) ->
          (match some (\(w:word8). i = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (bvlSem_Number (&(w2n (shift_lookup sh w n)))))
     | (WordShift ast_W64 sh n,[bvlSem_Word64 w]) ->
          SOME (bvlSem_Word64 (shift_lookup sh w n))
     | (WordFromInt,[bvlSem_Number i]) ->
          SOME (bvlSem_Word64 (i2w i))
     | (WordToInt,[bvlSem_Word64 w]) ->
          SOME (bvlSem_Number (&(w2n w)))
     | (WordFromWord T,[bvlSem_Word64 w]) ->
          SOME (bvlSem_Number (&(w2n ((w2w:word64->word8) w))))
     | (WordFromWord F,[bvlSem_Number n]) ->
          (match some (\(w:word8). n = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (bvlSem_Word64 (w2w w)))
     | (FP_top t_op,ws) ->
           (match ws with [bvlSem_Word64 w1; bvlSem_Word64 w2; bvlSem_Word64
             w3] ->
                (SOME (bvlSem_Word64 (fp_top_comp t_op w1 w2 w3)))
            | _ -> NONE)
     | (FP_bop bop,ws) ->
           (match ws with [bvlSem_Word64 w1; bvlSem_Word64 w2] -> (SOME
             (bvlSem_Word64 (fp_bop_comp bop w1 w2)))
            | _ -> NONE)
     | (FP_uop uop,ws) ->
           (match ws with [bvlSem_Word64 w] -> (SOME (bvlSem_Word64
             (fp_uop_comp uop w)))
            | _ -> NONE)
     | (FP_cmp cmp,ws) ->
           (match ws with [bvlSem_Word64 w1; bvlSem_Word64 w2] -> (SOME
             (bvlSem_Boolv (fp_cmp_comp cmp w1 w2)))
            | _ -> NONE)
     | ((op:clos_word_op),(vs:bvlSem_v list)) -> NONE`;;

let bvlSem_dest_thunk_ret_INDUCT,bvlSem_dest_thunk_ret_RECURSION =
  define_datatype
  "bvlSem_dest_thunk_ret =
     bvlSem_BadRef
   | bvlSem_NotThunk
   | bvlSem_IsThunk thunk_mode bvlSem_v";;

let bvlSem_dest_thunk_def = new_definition
  `bvlSem_dest_thunk x1'' refs =
   match x1'' with
     bvlSem_RefPtr b ptr ->
     (match FLOOKUP refs ptr with NONE -> bvlSem_BadRef
      | SOME (bvlSem_Thunk Evaluated v) ->
          if b then bvlSem_BadRef else bvlSem_IsThunk Evaluated v
      | SOME (bvlSem_Thunk NotEvaluated v) ->
          if b then bvlSem_BadRef else bvlSem_IsThunk NotEvaluated v
      | SOME _ -> bvlSem_NotThunk)
   | _ -> bvlSem_NotThunk`;;

let bvlSem_bad_thunk_update_def = new_definition
  `bvlSem_bad_thunk_update m v refs <=>
     m = Evaluated /\ ~(bvlSem_dest_thunk v refs = bvlSem_NotThunk)`;;

(* same as closSem$do_app, except:
    - LengthByteVec and DerefByteVec are removed
    - FromListByte, ToListByte, String, ConcatByteVec, and
      CopyByte work on ByteArrays rather than ByteVectors
    - Build now has full semantics, i.e. can handle all cases
    - Label is added *)

let bvlSem_do_app_def = new_definition
  `bvlSem_do_app op vs (s:('c,'ffi)bvlSem_state) =
     match (op,vs) with (clos_GlobOp (clos_Global n),[]) ->
         (match get_global n (bvlSem_state_globals s) with SOME (SOME v) ->
           Rval (v,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_Global _),[bvlSem_Number i]) ->
         (if i < (&0) then ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result) else match get_global
           (num_of_int i + num_added_globals) (bvlSem_state_globals s) with
           SOME (SOME v) -> Rval (v,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_SetGlobal n),[v]) ->
         (match get_global n (bvlSem_state_globals s) with SOME _ -> Rval
           (bvlSem_Unit,bvlSem_state_globals_fupd (K (LUPDATE (SOME v) n
           (bvlSem_state_globals s)))
              s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_GlobOp clos_AllocGlobal,[bvlSem_Number i]) ->
         (if i < (&0) then ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result)
          else Rval (bvlSem_Unit,bvlSem_state_globals_fupd (K (APPEND
            (bvlSem_state_globals s) (REPLICATE (num_of_int i) NONE))) s))
     | (clos_Install,vs) -> bvlSem_do_install vs s
     | (clos_BlockOp (clos_Cons tag),xs) -> Rval (bvlSem_Block tag xs,s)
     | (clos_BlockOp (clos_BoolTest test),[v1; v2]) ->
         (if (~(v1 = bvlSem_Boolv T) /\ ~(v1 = bvlSem_Boolv F)) then ((Rerr
           (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result) else if (~(v2 = bvlSem_Boolv T)
           /\ ~(v2 = bvlSem_Boolv F)) then ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result) else Rval (bvlSem_Boolv (v1 =
           v2),s))
     | (clos_BlockOp clos_BoolNot,[v1]) ->
         (if v1 = bvlSem_Boolv T then Rval (bvlSem_Boolv F,s) else if v1 =
           bvlSem_Boolv F then Rval (bvlSem_Boolv T,s) else ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_Build parts'),[]) ->
         (let (v,rs) = bvlSem_do_build_const parts' (bvlSem_state_refs s) in
           Rval (v,bvlSem_state_refs_fupd (K rs) s))
     | (clos_BlockOp (clos_ConsExtend tag),CONS (bvlSem_Block _ xs') (CONS
       (bvlSem_Number lower) (CONS (bvlSem_Number len) (CONS (bvlSem_Number
       tot) xs)))) ->
         if lower < (&0) \/ len < (&0) \/ lower + len > &(LENGTH xs') \/
            tot = (&0) \/ ~(tot = &(LENGTH xs) + len) then
           ((Rerr (Rabort
             Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
             ,bvlSem_v)semanticPrimitives_result)
         else Rval (bvlSem_Block tag (APPEND xs (TAKE (num_of_int len) (DROP
           (num_of_int lower) xs'))),s)
     | (clos_BlockOp (clos_ConsExtend tag),_) -> ((Rerr (Rabort
       Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
       ,bvlSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[bvlSem_Block tag xs; bvlSem_Number i]) ->
         if (&0) <= i /\ num_of_int i < LENGTH xs then Rval (EL (num_of_int
           i) xs,s) else ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[bvlSem_RefPtr _ ptr; bvlSem_Number i]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval (EL (num_of_int i)
               xs,s)
              else ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_ElemAt n),[bvlSem_Block tag xs]) ->
         if n < LENGTH xs then Rval (EL n xs,s) else ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result)
     | (clos_BlockOp (clos_ElemAt n),[bvlSem_RefPtr _ ptr]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ValueArray xs) ->
             (if n < LENGTH xs then Rval (EL n xs,s)
              else ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_ListAppend,[x1; x2]) ->
         (match (bvlSem_v_to_list x1,bvlSem_v_to_list x2) with (SOME xs,SOME
           ys) -> Rval (bvlSem_list_to_v (APPEND xs ys),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_LengthBlock,[bvlSem_Block tag xs]) ->
         Rval (bvlSem_Number (&(LENGTH xs)),s)
     | (clos_MemOp clos_Length,[bvlSem_RefPtr _ ptr]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ValueArray xs) ->
               Rval (bvlSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
             ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_LengthByte,[bvlSem_RefPtr _ ptr]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ByteArray _ xs) ->
               Rval (bvlSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
             ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_RefByte F),[bvlSem_Number i; bvlSem_Number b]) ->
          if (&0) <= i /\ (?(w:word8). b = &(w2n w)) then
            let ptr = (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs s))) in
              Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd (K
                (bvlSem_state_refs s |+
                (ptr,bvlSem_ByteArray F (REPLICATE (num_of_int i) (i2w
                  b))))) s)
          else ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_RefArray,[bvlSem_Number i; v]) ->
         if (&0) <= i then
           let ptr = (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs s))) in
             Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd (K
               (bvlSem_state_refs s |+
               (ptr,bvlSem_ValueArray (REPLICATE (num_of_int i) v)))) s)
          else ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_DerefByte,[bvlSem_RefPtr _ ptr; bvlSem_Number i]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ByteArray _ ws) ->
             (if (&0) <= i /\ i < &(LENGTH ws) then Rval (bvlSem_Number
               (&(w2n (EL (num_of_int i) ws))),s)
              else ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_UpdateByte,[bvlSem_RefPtr _ ptr; bvlSem_Number i;
       bvlSem_Number b]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ByteArray f bs) ->
             (if (&0) <= i /\ i < &(LENGTH bs) /\ (?(w:word8). b = &(w2n w))
               then
                Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
                  (bvlSem_state_refs s |+
                  (ptr,bvlSem_ByteArray f (LUPDATE (i2w b) (num_of_int i)
                    bs)))) s)
              else ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ConcatByteVec,[lv]) ->
          (match
             (some (\wss. ?ps.
               bvlSem_v_to_list lv = SOME (MAP (bvlSem_RefPtr T) ps) /\
               MAP (FLOOKUP (bvlSem_state_refs s)) ps = MAP (SOME o
                 bvlSem_ByteArray T) wss)) with SOME wss ->
             let ptr = (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs s)))
               in
               Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd (K
                 (bvlSem_state_refs s |+
                        (ptr,bvlSem_ByteArray T (FLAT wss)))) s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
             ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_FromList n),[lv]) ->
         (match bvlSem_v_to_list lv with SOME vs -> Rval (bvlSem_Block n
           vs,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_FromListByte,[lv]) ->
         (match some (\ns. bvlSem_v_to_list lv = SOME (MAP (bvlSem_Number o
           (&)) ns) /\ ALL (\n. n < 256) ns) with SOME ns -> let ptr = (minimal
           ptr. ~(ptr IN FDOM (bvlSem_state_refs s))) in
                          Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd
                            (K (bvlSem_state_refs s |+
                            (ptr,bvlSem_ByteArray T (MAP n2w ns)))) s)
           | NONE -> ((Rerr (Rabort
             Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
             ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ToListByte,[bvlSem_RefPtr _ ptr]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ByteArray f bs) ->
             (Rval (bvlSem_list_to_v (MAP (\b. bvlSem_Number (&(w2n b)))
               bs),s))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte F),[bvlSem_RefPtr _ src; bvlSem_Number
       srcoff; bvlSem_Number len; bvlSem_RefPtr _ dst; bvlSem_Number dstoff])
       ->
         (match (FLOOKUP (bvlSem_state_refs s) src,FLOOKUP
           (bvlSem_state_refs s) dst) with (SOME (bvlSem_ByteArray _ ws),SOME
           (bvlSem_ByteArray fl ds)) ->
            (match copy_array (ws,srcoff) len (SOME (ds,dstoff)) with SOME
              ds -> Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
              (bvlSem_state_refs s |+ (dst,bvlSem_ByteArray fl ds))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
               ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte T),[bvlSem_RefPtr _ src; bvlSem_Number
       srcoff; bvlSem_Number len]) ->
        (match (FLOOKUP (bvlSem_state_refs s) src) with SOME
          (bvlSem_ByteArray _ ws) ->
            (match copy_array (ws,srcoff) len NONE with SOME ds ->
               let ptr = (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs s)))
                 in
               Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd (K
                 (bvlSem_state_refs s |+ (ptr,bvlSem_ByteArray T ds))) s)
             | _ -> ((Rerr (Rabort
               Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
               ,bvlSem_v)semanticPrimitives_result))
         | _ -> ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_XorByte,[bvlSem_RefPtr _ dst; bvlSem_RefPtr _ src])
       ->
         (match (FLOOKUP (bvlSem_state_refs s) src,FLOOKUP
           (bvlSem_state_refs s) dst) with (SOME (bvlSem_ByteArray _ ws),SOME
           (bvlSem_ByteArray fl ds)) ->
            (match xor_bytes ws ds with SOME ds1 -> Rval
              (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
              (dst,bvlSem_ByteArray fl ds1))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
               ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_StringCmp b cmp),[bvlSem_RefPtr _ s1; bvlSem_RefPtr
       _ s2]) ->
         (match (FLOOKUP (bvlSem_state_refs s) s1,FLOOKUP (bvlSem_state_refs
           s) s2) with (SOME (bvlSem_ByteArray _ ws1),SOME (bvlSem_ByteArray _
           ws2)) ->
              (let s1 = implode (MAP (CHR o w2n) ws1) in
               let s2 = implode (MAP (CHR o w2n) ws2) in
                 Rval (bvlSem_Boolv (str_cmp b cmp s1 s2),s))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_TagEq n),[bvlSem_Block tag xs]) ->
         Rval (bvlSem_Boolv (tag = n),s)
     | (clos_BlockOp (clos_LenEq l),[bvlSem_Block tag xs]) ->
         Rval (bvlSem_Boolv (LENGTH xs = l),s)
     | (clos_BlockOp (clos_TagLenEq n l),[bvlSem_Block tag xs]) ->
         Rval (bvlSem_Boolv (tag = n /\ LENGTH xs = l),s)
     | (clos_BlockOp (clos_EqualConst p),[x1]) ->
         (match p with clos_Int i -> (match x1 with bvlSem_Number j -> Rval
           (bvlSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result))
          | clos_W64 i -> (match x1 with bvlSem_Word64 j -> Rval
            (bvlSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
          | clos_Str i -> (match x1 with bvlSem_RefPtr _ p ->
                        (match FLOOKUP (bvlSem_state_refs s) p with SOME
                          (bvlSem_ByteArray T j) ->
                           Rval (bvlSem_Boolv (j = MAP (n2w o ORD) (explode
                             i)),s)
                         | _ -> ((Rerr (Rabort
                           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                           ,bvlSem_v)semanticPrimitives_result))
                      | _ -> ((Rerr (Rabort
                        Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                        ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_Equal,[x1; x2]) ->
         (match bvlSem_do_eq (bvlSem_state_refs s) x1 x2 with Eq_val b ->
           Rval (bvlSem_Boolv b,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_Ref,xs) ->
         let ptr = (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs s))) in
           Rval (bvlSem_RefPtr T ptr,bvlSem_state_refs_fupd (K
             (bvlSem_state_refs s |+ (ptr,bvlSem_ValueArray xs))) s)
     | (clos_MemOp clos_Update,[bvlSem_RefPtr _ ptr; bvlSem_Number i; x]) ->
         (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
           (bvlSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval
               (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
                              (ptr,bvlSem_ValueArray (LUPDATE x (num_of_int
                                i) xs)))) s)
              else ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_Label n,[]) ->
         if n IN sptree_domain (bvlSem_state_code s) then Rval
           (bvlSem_CodePtr n,s) else ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result)
     | (clos_IntOp intop,vs) ->
         (match bvlSem_do_int_app intop vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result))
     | (clos_WordOp wordop,vs) ->
         (match bvlSem_do_word_app wordop vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
           ,bvlSem_v)semanticPrimitives_result))
     | (clos_FFI n,[bvlSem_RefPtr _ cptr; bvlSem_RefPtr _ ptr]) ->
         (match (FLOOKUP (bvlSem_state_refs s) cptr,FLOOKUP
           (bvlSem_state_refs s) ptr) with SOME (bvlSem_ByteArray T cws),SOME
           (bvlSem_ByteArray F ws) ->
            (match call_FFI (bvlSem_state_ffi s) (ffi_ExtCall n) cws ws with
              FFI_return ffi' ws' ->
                 Rval (bvlSem_Unit,bvlSem_state_ffi_fupd (K ffi')
                   (bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
                   (ptr,bvlSem_ByteArray F ws')))
                       s))
             | FFI_final outcome ->
                 Rerr (Rabort (Rffi_error outcome)))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_BoundsCheckBlock,xs) ->
         (match xs with [bvlSem_Block tag ys; bvlSem_Number i] ->
                Rval (bvlSem_Boolv ((&0) <= i /\ i < &(LENGTH ys)),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_BoundsCheckByte loose),xs) ->
         (match xs with [bvlSem_RefPtr _ ptr; bvlSem_Number i] ->
           (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
             (bvlSem_ByteArray _ ws) ->
                Rval (bvlSem_Boolv ((&0) <= i /\ (if loose then (<=) else
                  (<)) i (&(LENGTH ws))),s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
              ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_BoundsCheckArray,xs) ->
         (match xs with [bvlSem_RefPtr _ ptr; bvlSem_Number i] ->
           (match FLOOKUP (bvlSem_state_refs s) ptr with SOME
             (bvlSem_ValueArray ws) ->
                Rval (bvlSem_Boolv ((&0) <= i /\ i < &(LENGTH ws)),s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
              ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ConfigGC,[bvlSem_Number _; bvlSem_Number _]) ->
       (Rval (bvlSem_Unit,s))
     | (clos_ThunkOp th_op,vs) ->
         (match (th_op,vs) with (AllocThunk m,[v]) ->
              (if bvlSem_bad_thunk_update m v (bvlSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result) else let ptr = (minimal
                ptr. ~(ptr IN FDOM (bvlSem_state_refs s))) in
                 Rval (bvlSem_RefPtr F ptr,bvlSem_state_refs_fupd (K
                   (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m v))) s))
          | (UpdateThunk m,[bvlSem_RefPtr F ptr; v]) ->
              (if bvlSem_bad_thunk_update m v (bvlSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                ,bvlSem_v)semanticPrimitives_result) else match FLOOKUP
                (bvlSem_state_refs s) ptr with SOME (bvlSem_Thunk NotEvaluated
                _) ->
                  Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
                    (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m v))) s)
               | _ -> ((Rerr (Rabort
                 Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
                 ,bvlSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
            ,bvlSem_v)semanticPrimitives_result))
     | _ -> ((Rerr (Rabort
       Rtype_error)):(bvlSem_v#('c,'ffi)bvlSem_state
       ,bvlSem_v)semanticPrimitives_result)`;;

let bvlSem_dec_clock_def = new_definition
  `bvlSem_dec_clock n s = bvlSem_state_clock_fupd (K (bvlSem_state_clock s -
  n)) s`;;

(* Functions for looking up function definitions *)

let bvlSem_find_code_def = define_cases
  `(bvlSem_find_code (SOME p) args code =
         match sptree_lookup p code with NONE -> NONE
         | SOME (arity,exp) -> if LENGTH args = arity then SOME (args,exp)
                              else NONE) /\
   (bvlSem_find_code NONE args code =
         if args = [] then NONE else match LAST args with bvlSem_CodePtr
             loc ->
               (match sptree_lookup loc code with NONE -> NONE
                | SOME (arity,exp) -> if LENGTH args = arity + 1 then SOME
                    (BUTLAST args,exp)
                              else NONE)
           | other -> NONE)`;;

(* The evaluation is defined as a clocked functional version of
   a conventional big-step operational semantics. *)

(* Proving termination of the evaluator directly is tricky. We make
   our life simpler by forcing the clock to stay good using
   fix_clock. At the bottom of this file, we remove all occurrences
   of fix_clock. *)

let bvlSem_fix_clock_def = new_definition
  `bvlSem_fix_clock s (res,s1) = (res,bvlSem_state_clock_fupd (K (MIN
  (bvlSem_state_clock s) (bvlSem_state_clock s1))) s1)`;;

(* fix_clock_IMP[local] *)
let bvlSem_fix_clock_IMP = prove
 (`bvlSem_fix_clock s x = (res,s1) ==> bvlSem_state_clock s1 <=
  bvlSem_state_clock s`,
  CHEAT_TAC);;

(* The semantics of expression evaluation is defined next. For
   convenience of subsequent proofs, the evaluation function is
   defined to evaluate a list of exp expressions. *)

let bvlSem_fix_clock_IMP =
  try prove
   (`!s x res s1. bvlSem_fix_clock s x = (res,s1)
                  ==> bvlSem_state_clock s1 <= bvlSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; bvlSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "bvlSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "bvlSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nbvlSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl bvlSem_fix_clock_IMP <> `T` then
  cake_term_facts := bvlSem_fix_clock_IMP :: (!cake_term_facts);;

let bvlSem_evaluate_def,bvlSem_evaluate_ind = assume_definition_rec
  "termination (CHEAT_TAC)"
  `(bvlSem_evaluate ([],env,(s:('c,'ffi)bvlSem_state)) = (Rval [],s)) /\
   (bvlSem_evaluate (CONS x (CONS y xs),env,s) =
      (match bvlSem_fix_clock s (bvlSem_evaluate ([x],env,s)) with (Rval
        v1,s1) ->
          (match bvlSem_evaluate (CONS y xs,env,s1) with (Rval vs,s2) ->
            (Rval (CONS (HD v1) vs),s2)
           | res -> res)
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Var n],env,s) =
      (if n < LENGTH env then (Rval [EL n env],s) else (Rerr (Rabort
        Rtype_error),s))) /\
   (bvlSem_evaluate ([bvl_If x1 x2 x3],env,s) =
      (match bvlSem_fix_clock s (bvlSem_evaluate ([x1],env,s)) with (Rval
        vs,s1) ->
           if bvlSem_Boolv T = HD vs then bvlSem_evaluate ([x2],env,s1) else
             if bvlSem_Boolv F = HD vs then bvlSem_evaluate ([x3],env,s1) else
             (Rerr (Rabort Rtype_error),s1)
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Let xs x2],env,s) =
      (match bvlSem_fix_clock s (bvlSem_evaluate (xs,env,s)) with (Rval
        vs,s1) -> bvlSem_evaluate ([x2],APPEND vs env,s1)
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Raise x1],env,s) =
      (match bvlSem_evaluate ([x1],env,s) with (Rval vs,s) -> (Rerr (Rraise
        (HD vs)),s)
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Handle x1 x2],env,s1) =
      (match bvlSem_fix_clock s1 (bvlSem_evaluate ([x1],env,s1)) with (Rerr
        (Rraise v),s) -> bvlSem_evaluate ([x2],CONS v env,s)
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Op op xs],env,s) =
      (match bvlSem_fix_clock s (bvlSem_evaluate (xs,env,s)) with (Rval
        vs,s) ->
          (match bvlSem_do_app op (REVERSE vs) s with Rerr err -> (Rerr
            err,s)
           | Rval (v,s) -> (Rval [v],s))
      | res -> res)) /\
   (bvlSem_evaluate ([bvl_Tick x],env,s) =
      (if bvlSem_state_clock s = 0 then (Rerr (Rabort Rtimeout_error),s)
      else bvlSem_evaluate ([x],env,bvlSem_dec_clock 1 s))) /\
   (bvlSem_evaluate ([bvl_Force force_loc n],env,s) =
      (if ~(n < LENGTH env) then (Rerr (Rabort Rtype_error),s) else let
        thunk_v = EL n env in
          match bvlSem_dest_thunk thunk_v (bvlSem_state_refs s) with
            bvlSem_BadRef -> (Rerr (Rabort Rtype_error),s)
          | bvlSem_NotThunk -> (Rerr (Rabort Rtype_error),s)
          | bvlSem_IsThunk Evaluated v -> (Rval [v],s)
          | bvlSem_IsThunk NotEvaluated f ->
              (match bvlSem_find_code (SOME force_loc) [thunk_v; f]
                (bvlSem_state_code s) with NONE -> (Rerr (Rabort
                Rtype_error),s)
               | SOME (args,exp) ->
                   if bvlSem_state_clock s = 0 then
                     (Rerr (Rabort Rtimeout_error),bvlSem_state_clock_fupd
                       (K 0) s)
                   else bvlSem_evaluate ([exp],args,bvlSem_dec_clock 1 s))))
                     /\
   (bvlSem_evaluate ([bvl_Call ticks dest xs],env,s1) =
      (match bvlSem_fix_clock s1 (bvlSem_evaluate (xs,env,s1)) with (Rval
        vs,s) ->
          (match bvlSem_find_code dest vs (bvlSem_state_code s) with NONE ->
            (Rerr (Rabort Rtype_error),s)
           | SOME (args,exp) ->
               if bvlSem_state_clock s < ticks + 1 then (Rerr (Rabort
                 Rtimeout_error),bvlSem_state_clock_fupd (K 0) s) else
                 bvlSem_evaluate ([exp],args,bvlSem_dec_clock (ticks + 1) s))
      | res -> res))`;;

(* HOL4 bvlSemScript.sml:670: ML code, not ported *)

(* We prove that the clock never increases. *)

(* HOL4 bvlSemScript.sml:674-681: HOL4 computes this statement *)
(* case_eq_thms *)
let bvlSem_case_eq_thms = prove
 (`((match (p:'b#'c) with (y1,y2) -> (f27:'b->'c->'a) y1 y2) = (v:'a) <=>
  (?(x13:'b) (y:'c). p = (x13,y) /\ f27 x13 y = v)) /\ ((if (x12:bool) then
  (t1:'a) else (t2:'a)) = v <=> (x12 <=> T) /\ t1 = v \/ (x12 <=> F) /\ t2 =
  v) /\ ((match (x11:'a list) with [] -> (v18:'b) | (CONS y1 y2) ->
  (f26:'a->'a list->'b) y1 y2) = (v19:'b) <=> x11 = [] /\ v18 = v19 \/
  (?(a:'a) (l2:'a list). x11 = CONS a l2 /\ f26 a l2 = v19)) /\ ((match
  (x10:'a option) with NONE -> v18 | SOME y1 -> (f25:'a->'b) y1) = v19 <=>
  x10 = NONE /\ v18 = v19 \/ (?(a:'a). x10 = SOME a /\ f25 a = v19))
  /\ ((match (x9:clos_op) with clos_Label y1 -> (f21:num->'a) y1 | clos_FFI
  y1 -> (f111:mlstring->'a) y1 | clos_IntOp y1 -> (f212:clos_int_op->'a) y1 |
  clos_WordOp y1 -> (f33:clos_word_op->'a) y1 | clos_BlockOp y1 ->
  (f44:block_op->'a) y1 | clos_GlobOp y1 -> (f52:glob_op->'a) y1 | clos_MemOp
  y1 -> (f62:clos_mem_op->'a) y1 | clos_Install -> v | clos_ThunkOp y1 ->
  (f72:ast_thunk_op->'a) y1) = (v':'a) <=> (?(n:num). x9 = clos_Label n
  /\ f21 n = v') \/ (?(m1:mlstring). x9 = clos_FFI m1 /\ f111 m1 = v') \/
  (?(i1:clos_int_op). x9 = clos_IntOp i1 /\ f212 i1 = v') \/
  (?(w1:clos_word_op). x9 = clos_WordOp w1 /\ f33 w1 = v') \/
  (?(b1:block_op). x9 = clos_BlockOp b1 /\ f44 b1 = v') \/ (?(g:glob_op). x9
  = clos_GlobOp g /\ f52 g = v') \/ (?(m:clos_mem_op). x9 = clos_MemOp m
  /\ f62 m = v') \/ x9 = clos_Install /\ v = v' \/ (?(t4:ast_thunk_op). x9 =
  clos_ThunkOp t4 /\ f72 t4 = v')) /\ ((match (x8:bvlSem_v) with
  bvlSem_Number y1 -> (f24:int->'a) y1 | bvlSem_Word64 y1 -> (f110:64
  word->'a) y1 | bvlSem_Block y1 y2 -> (f211:num->bvlSem_v list->'a) y1 y2 |
  bvlSem_CodePtr y1 -> (f31:num->'a) y1 | bvlSem_RefPtr y1 y2 ->
  (f43:bool->num->'a) y1 y2) = v <=> (?(i:int). x8 = bvlSem_Number i /\ f24 i
  = v) \/ (?(c2:64 word). x8 = bvlSem_Word64 c2 /\ f110 c2 = v) \/ (?(n:num)
  (l3:bvlSem_v list). x8 = bvlSem_Block n l3 /\ f211 n l3 = v) \/ (?(n:num).
  x8 = bvlSem_CodePtr n /\ f31 n = v) \/ (?(b:bool) (n:num). x8 =
  bvlSem_RefPtr b n /\ f43 b n = v)) /\ ((match (x7:'a bvlSem_ref) with
  bvlSem_ValueArray y1 -> (f23:'a list->'b) y1 | bvlSem_ByteArray y1 y2 ->
  (f19:bool->(8 word) list->'b) y1 y2 | bvlSem_Thunk y1 y2 ->
  (f210:thunk_mode->'a->'b) y1 y2 | bvlSem_MutBlock y1 y2 y3 y4 y5 ->
  (f32:num->bool->'a list->'a->'a list->'b) y1 y2 y3 y4 y5) = v18 <=>
  (?(l2:'a list). x7 = bvlSem_ValueArray l2 /\ f23 l2 = v18) \/ (?(b:bool)
  (l:(8 word) list). x7 = bvlSem_ByteArray b l /\ f19 b l = v18) \/
  (?(t3:thunk_mode) (a:'a). x7 = bvlSem_Thunk t3 a /\ f210 t3 a = v18) \/
  (?(n:num) (b:bool) (l2:'a list) (a:'a) (l0:'a list). x7 = bvlSem_MutBlock n
  b l2 a l0 /\ f32 n b l2 a l0 = v18)) /\ ((match (x6:clos_word_op) with
  WordOpw y1 y2 -> (f22:word_size->opw->'a) y1 y2 | WordShift y1 y2 y3 ->
  (f18:word_size->ast_shift->num->'a) y1 y2 y3 | WordTest y1 y2 ->
  (f29:word_size->ast_test->'a) y1 y2 | WordFromInt -> v | WordToInt ->
  (v1:'a) | WordFromWord y1 -> (f3:bool->'a) y1 | FP_cmp y1 ->
  (f42:fp_cmp->'a) y1 | FP_uop y1 -> (f51:fp_uop->'a) y1 | FP_bop y1 ->
  (f61:fp_bop->'a) y1 | FP_top y1 -> (f71:fp_top->'a) y1) = v' <=>
  (?(w:word_size) (o1:opw). x6 = WordOpw w o1 /\ f22 w o1 = v') \/
  (?(w:word_size) (s:ast_shift) (n:num). x6 = WordShift w s n /\ f18 w s n =
  v') \/ (?(w:word_size) (t:ast_test). x6 = WordTest w t /\ f29 w t = v') \/
  x6 = WordFromInt /\ v = v' \/ x6 = WordToInt /\ v1 = v' \/ (?(b:bool). x6 =
  WordFromWord b /\ f3 b = v') \/ (?(f15:fp_cmp). x6 = FP_cmp f15 /\ f42 f15
  = v') \/ (?(f14:fp_uop). x6 = FP_uop f14 /\ f51 f14 = v') \/
  (?(f13:fp_bop). x6 = FP_bop f13 /\ f61 f13 = v') \/ (?(f12:fp_top). x6 =
  FP_top f12 /\ f71 f12 = v')) /\ ((match (x5:block_op) with clos_Cons y1 ->
  f21 y1 | clos_ElemAt y1 -> (f17:num->'a) y1 | clos_TagLenEq y1 y2 ->
  (f28:num->num->'a) y1 y2 | clos_LenEq y1 -> f31 y1 | clos_TagEq y1 ->
  (f41:num->'a) y1 | clos_LengthBlock -> v | clos_BoolTest y1 ->
  (f5:ast_test->'a) y1 | clos_BoolNot -> v1 | clos_BoundsCheckBlock ->
  (v2:'a) | clos_ConsExtend y1 -> (f6:num->'a) y1 | clos_FromList y1 ->
  (f7:num->'a) y1 | clos_ListAppend -> (v3:'a) | clos_Constant y1 ->
  (f8:const->'a) y1 | clos_Equal -> (v4:'a) | clos_EqualConst y1 ->
  (f9:const_part->'a) y1 | clos_Build y1 -> (f10:const_part list->'a) y1) =
  v' <=> (?(n:num). x5 = clos_Cons n /\ f21 n = v') \/ (?(n:num). x5 =
  clos_ElemAt n /\ f17 n = v') \/ (?(n:num) (n0:num). x5 = clos_TagLenEq n n0
  /\ f28 n n0 = v') \/ (?(n:num). x5 = clos_LenEq n /\ f31 n = v') \/
  (?(n:num). x5 = clos_TagEq n /\ f41 n = v') \/ x5 = clos_LengthBlock /\ v =
  v' \/ (?(t:ast_test). x5 = clos_BoolTest t /\ f5 t = v') \/ x5 =
  clos_BoolNot /\ v1 = v' \/ x5 = clos_BoundsCheckBlock /\ v2 = v' \/
  (?(n:num). x5 = clos_ConsExtend n /\ f6 n = v') \/ (?(n:num). x5 =
  clos_FromList n /\ f7 n = v') \/ x5 = clos_ListAppend /\ v3 = v' \/
  (?(c1:const). x5 = clos_Constant c1 /\ f8 c1 = v') \/ x5 = clos_Equal /\ v4
  = v' \/ (?(c:const_part). x5 = clos_EqualConst c /\ f9 c = v') \/
  (?(l1:const_part list). x5 = clos_Build l1 /\ f10 l1 = v')) /\ ((match
  (x4:glob_op) with clos_Global y1 -> f21 y1 | clos_SetGlobal y1 -> f17 y1 |
  clos_AllocGlobal -> v | clos_GlobalsPtr -> v1 | clos_SetGlobalsPtr -> v2) =
  v' <=> (?(n:num). x4 = clos_Global n /\ f21 n = v') \/ (?(n:num). x4 =
  clos_SetGlobal n /\ f17 n = v') \/ x4 = clos_AllocGlobal /\ v = v' \/ x4 =
  clos_GlobalsPtr /\ v1 = v' \/ x4 = clos_SetGlobalsPtr /\ v2 = v')
  /\ ((match (x3:clos_mem_op) with clos_Ref -> v | clos_Update -> v1 |
  clos_El -> v2 | clos_Length -> v3 | clos_LengthByte -> v4 | clos_RefByte y1
  -> (f20:bool->'a) y1 | clos_RefArray -> (v5:'a) | clos_DerefByte -> (v6:'a)
  | clos_UpdateByte -> (v7:'a) | clos_ConcatByteVec -> (v8:'a) |
  clos_CopyByte y1 -> (f16:bool->'a) y1 | clos_FromListByte -> (v9:'a) |
  clos_ToListByte -> (v10:'a) | clos_LengthByteVec -> (v11:'a) |
  clos_DerefByteVec -> (v12:'a) | clos_StringCmp y1 y2 -> (f2:bool->opb->'a)
  y1 y2 | clos_XorByte -> (v13:'a) | clos_BoundsCheckArray -> (v14:'a) |
  clos_BoundsCheckByte y1 -> f3 y1 | clos_MutCons y1 y2 -> (f4:num->num->'a)
  y1 y2 | clos_UpdateCons -> (v15:'a) | clos_FinaliseCons -> (v16:'a) |
  clos_ConfigGC -> (v17:'a)) = v' <=> x3 = clos_Ref /\ v = v' \/ x3 =
  clos_Update /\ v1 = v' \/ x3 = clos_El /\ v2 = v' \/ x3 = clos_Length /\ v3
  = v' \/ x3 = clos_LengthByte /\ v4 = v' \/ (?(b:bool). x3 = clos_RefByte b
  /\ f20 b = v') \/ x3 = clos_RefArray /\ v5 = v' \/ x3 = clos_DerefByte
  /\ v6 = v' \/ x3 = clos_UpdateByte /\ v7 = v' \/ x3 = clos_ConcatByteVec
  /\ v8 = v' \/ (?(b:bool). x3 = clos_CopyByte b /\ f16 b = v') \/ x3 =
  clos_FromListByte /\ v9 = v' \/ x3 = clos_ToListByte /\ v10 = v' \/ x3 =
  clos_LengthByteVec /\ v11 = v' \/ x3 = clos_DerefByteVec /\ v12 = v' \/
  (?(b:bool) (o':opb). x3 = clos_StringCmp b o' /\ f2 b o' = v') \/ x3 =
  clos_XorByte /\ v13 = v' \/ x3 = clos_BoundsCheckArray /\ v14 = v' \/
  (?(b:bool). x3 = clos_BoundsCheckByte b /\ f3 b = v') \/ (?(n:num)
  (n0:num). x3 = clos_MutCons n n0 /\ f4 n n0 = v') \/ x3 = clos_UpdateCons
  /\ v15 = v' \/ x3 = clos_FinaliseCons /\ v16 = v' \/ x3 = clos_ConfigGC
  /\ v17 = v') /\ ((match (x2:word_size) with ast_W8 -> (v0:'a) | ast_W64 ->
  v1) = v <=> x2 = ast_W8 /\ v0 = v \/ x2 = ast_W64 /\ v1 = v) /\ ((match
  (x1:eq_result) with Eq_val y1 -> f20 y1 | Eq_type_error -> v) = v' <=>
  (?(b:bool). x1 = Eq_val b /\ f20 b = v') \/ x1 = Eq_type_error /\ v = v')
  /\ ((match (x:'ffi ffi_ffi_result) with FFI_return y1 y2 -> (f:'ffi
  ffi_state->(8 word) list->'a) y1 y2 | FFI_final y1 -> (f1:final_event->'a)
  y1) = v <=> (?(f11:'ffi ffi_state) (l:(8 word) list). x = FFI_return f11 l
  /\ f f11 l = v) \/ (?(f':final_event). x = FFI_final f' /\ f1 f' = v))`,
  CHEAT_TAC);;

(* do_app_const *)
let bvlSem_do_app_const = prove
 (`(bvlSem_do_app op args s1 = Rval (res,s2)) ==>
    (bvlSem_state_clock s2 = bvlSem_state_clock s1) /\
    (~(op = clos_Install) ==> bvlSem_state_code s2 = bvlSem_state_code s1
      /\ bvlSem_state_compile
                       s2 = bvlSem_state_compile s1
                         /\ bvlSem_state_compile_oracle
                       s2 = bvlSem_state_compile_oracle s1)`,
  CHEAT_TAC);;

let bvl_do_app_Ref = prove
 (`bvlSem_do_app (clos_MemOp clos_Ref) vs s = Rval
     (bvlSem_RefPtr T (minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs
       s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs
        s |+ ((minimal ptr. ~(ptr IN FDOM (bvlSem_state_refs
          s))),bvlSem_ValueArray vs)))
      s)`,
  CHEAT_TAC);;
add_simp bvl_do_app_Ref;;

let bvl_do_app_Cons = prove
 (`bvlSem_do_app (clos_BlockOp (clos_Cons tag)) vs s = Rval (bvlSem_Block tag
  vs,s)`,
  CHEAT_TAC);;
add_simp bvl_do_app_Cons;;

(* evaluate_clock *)
let bvlSem_evaluate_clock = prove
 (`!xs env s1 vs s2.
     (bvlSem_evaluate (xs,env,s1) = (vs,s2)) ==> bvlSem_state_clock s2 <=
       bvlSem_state_clock s1`,
  CHEAT_TAC);;

(* fix_clock_evaluate *)
let bvlSem_fix_clock_evaluate = prove
 (`bvlSem_fix_clock s (bvlSem_evaluate (xs,env,s)) = bvlSem_evaluate
  (xs,env,s)`,
  CHEAT_TAC);;

(* Finally, we remove fix_clock from the induction and definition theorems. *)

(* [compute,allow_rebind] *)
let bvlSem_evaluate_def =
  REWRITE_RULE [bvlSem_fix_clock_evaluate] bvlSem_evaluate_def;;

(* [allow_rebind] *)
let bvlSem_evaluate_ind =
  REWRITE_RULE [bvlSem_fix_clock_evaluate] bvlSem_evaluate_ind;;

(* observational semantics *)

let bvlSem_initial_state_def = new_definition
  `bvlSem_initial_state ffi code co cc k = mk_bvlSem_state [] FEMPTY k cc co
  code ffi`;;

let bvlSem_semantics_def = new_definition
  `bvlSem_semantics init_ffi code co cc start' =
   let es = [bvl_Call 0 (SOME start') []] in
   let init = bvlSem_initial_state init_ffi code co cc in
     if ?k. FST (bvlSem_evaluate (es,[],init k)) = Rerr (Rabort Rtype_error)
       then ffi_Fail
     else match some (\res.
       ?k s r outcome.
         bvlSem_evaluate (es,[],init k) = (r,s) /\
         (match r with Rerr (Rabort Rtimeout_error) -> F
          | Rerr (Rabort (Rffi_error e)) -> outcome = ffi_FFI_outcome e
          | _ -> outcome = ffi_Success) /\
         res = ffi_Terminate outcome (ffi_state_io_events (bvlSem_state_ffi
           s))) with SOME res -> res
      | NONE ->
        ffi_Diverge
          (build_lprefix_lub
            (IMAGE (\k. fromList (ffi_state_io_events (bvlSem_state_ffi
               (SND (bvlSem_evaluate (es,[],init k)))))) UNIV))`;;

(* clean up *)

(* HOL4 bvlSemScript.sml:774: ML code, not ported *)

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["str"];;

(* and the interface *)
let _ = unhide_overloads ();;
