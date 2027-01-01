(* ======================================================== *)
(*  closSem: ported from HOL4's
    compiler/backend/semantics/closSemScript.sml
    A definition theory, with 30 definitions, 5 datatypes and 14
    theorems.  Needed by 19 files of the port.  *)
(* ======================================================== *)

(*
  The formal semantics of closLang
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/flatLang.ml";;
needs "lib/integer_word.ml";;
needs "lib/lprefix_lub.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
(* for opw_lookup_def and others *)
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "closSem"
  ["backend_common"; "closLang"; "flatLang"; "semanticPrimitivesProps"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["compile","backend_compile";
   "compile","bvi_let_compile";
   "compile","bvi_to_data_compile";
   "compile","bvl_const_compile";
   "compile","bvl_handle_compile";
   "compile","bvl_to_bvi_compile";
   "compile","clos_annotate_compile";
   "compile","clos_call_compile";
   "compile","clos_fvs_compile";
   "compile","clos_known_compile";
   "compile","clos_mti_compile";
   "compile","clos_to_bvl_compile";
   "compile","data_live_compile";
   "compile","data_space_compile";
   "compile","data_to_word_compile";
   "compile","flat_to_clos_compile";
   "compile","lab_to_target_compile";
   "compile","source_to_flat_compile";
   "compile","source_to_source_compile";
   "compile","stack_alloc_compile";
   "compile","stack_names_compile";
   "compile","stack_rawcall_compile";
   "compile","stack_remove_compile";
   "compile","stack_to_lab_compile";
   "compile","word_bignum_compile";
   "compile","word_to_stack_compile";
   "compile","word_to_word_compile"];;

(* differs from store_v by removing the single value Refv,
   also, adds flag to ByteArray for equality semantics *)
let closSem_ref_INDUCT,closSem_ref_RECURSION = define_datatype
  "closSem_ref =
     closSem_ValueArray ('a list)
   | closSem_ByteArray (word8 list)
   | closSem_Thunk thunk_mode ('a)";;

(* --- Semantics of ClosLang --- *)

let closSem_v_INDUCT,closSem_v_RECURSION = define_datatype
  "closSem_v =
     closSem_Number int
   | closSem_Word64 word64
   | closSem_Block num (closSem_v list)
   | closSem_ByteVector (word8 list)
   | closSem_RefPtr bool num
   | closSem_Closure (num option) (closSem_v list) (closSem_v list) num
       clos_exp
   | closSem_Recclosure (num option) (closSem_v list) (closSem_v list)
       ((num#clos_exp) list) num";;

(* HOL4 closSemScript.sml:32: the type abbreviation clos_co, which the port
   expands *)

let closSem_state_FIELDS = define_record "closSem_state"
  ["globals","(closSem_v option) list";
   "refs","(num,closSem_v closSem_ref)fmap";
   "ffi","'ffi ffi_state";
   "clock","num";
   "compile","'c->clos_exp list#(num#num#clos_exp) list->(word8 list#word64 \
   list#'c) option";
   "compile_oracle","num->'c#clos_exp list#(num#num#clos_exp) list";
   "code","(num,num#clos_exp)fmap";
   "max_app","num"];;

(* helper functions *)

let get_global_def = new_definition
  `get_global n globals =
     if n < LENGTH globals then SOME (EL n globals) else NONE`;;

let closSem_Boolv_def = new_definition
  `(closSem_Boolv b = closSem_Block (if b then true_tag else false_tag) [])`;;

make_size "closSem_v";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
(* the clauses of do_eq_list overlap -- the last one says Eq_val F
   of the two lists that the first two have already given a value
   -- and HOL4 takes the first that matches, so the port writes
   them as a match, which takes the first arm (see ml/lib/define.ml,
   "A definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
let closSem_do_eq_def,closSem_do_eq_ind = define_wf
  `MEASURE (sum_measure (\(x0,x1). closSem_v_size x0 + closSem_v_size x1)
  (\(x0,x1). closSem_v_size1 x0 + closSem_v_size1 x1))`
  `(closSem_do_eq x y =
         match x with closSem_Number i ->
             (match y with closSem_Number j -> Eq_val (i = j)
              | _ -> Eq_type_error)
         | closSem_Word64 v ->
             (match y with closSem_Word64 w -> Eq_val (v = w)
              | _ -> Eq_type_error)
         | closSem_Block t1 xs ->
             (match y with closSem_Block t2 ys -> if (t1 = t2) /\ (LENGTH
                 xs = LENGTH ys) then
                              closSem_do_eq_list xs ys
                              else Eq_val F
              | _ -> Eq_type_error)
         | closSem_ByteVector cs ->
             (match y with closSem_ByteVector ds -> Eq_val (cs = ds)
              | _ -> Eq_type_error)
         | closSem_RefPtr bi i ->
             (match y with closSem_RefPtr bj j -> (if bi /\ bj then Eq_val
                 (i = j) else Eq_type_error)
              | _ -> Eq_type_error)
         | _ ->
             (match y with closSem_Number _ -> Eq_type_error
              | closSem_Word64 _ -> Eq_type_error
              | closSem_Block _ _ -> Eq_type_error
              | closSem_ByteVector _ -> Eq_type_error
              | closSem_RefPtr _ _ -> Eq_type_error
              | _ -> Eq_val T)) /\
   (closSem_do_eq_list x1 x2 =
      match (x1,x2) with
        ([],[]) -> Eq_val T
      | (CONS x xs,CONS y ys) ->
         (match closSem_do_eq x y with Eq_val T -> closSem_do_eq_list xs ys
         | res -> res)
      | (_,_) -> Eq_val F)`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let closSem_v_to_list_def,closSem_v_to_list_ind = define_wf
  `MEASURE (\x0. closSem_v_size x0)`
  `closSem_v_to_list x1' =
     match x1' with
       closSem_Block tag [] ->
        if tag = nil_tag then SOME [] else NONE
     | closSem_Block tag [h; bt] ->
        if tag = cons_tag then
          (match closSem_v_to_list bt with SOME t -> SOME (CONS h t)
           | _ -> NONE)
        else NONE
     | _ -> NONE`;;

let closSem_list_to_v_def,closSem_list_to_v_ind = define_rec
  `(closSem_list_to_v [] = closSem_Block nil_tag []) /\
   (closSem_list_to_v (CONS x xs) = closSem_Block cons_tag [x;
    closSem_list_to_v xs])`;;

let closSem_Unit_def = new_definition
  `closSem_Unit = closSem_Block tuple_tag []`;;

(* HOL4 closSemScript.sml:120-121: the overload Error, which the port
   expands *)

let v_to_bytes_def = new_definition
  `closSem_v_to_bytes lv = some (\(ns:word8 list).
                     closSem_v_to_list lv = SOME (MAP (closSem_Number o
                       (&) o w2n) ns))`;;

let v_to_words_def = new_definition
  `closSem_v_to_words lv = some (\ns. closSem_v_to_list lv = SOME (MAP
  closSem_Word64 ns))`;;

(* HOL4 closSemScript.sml:132: the ML values that the definitions below
   antiquote *)

let do_install_def = new_definition
  `closSem_do_install vs (s:('c,'ffi)closSem_state) =
       (match vs with [v1; v2] ->
            (match (closSem_v_to_bytes v1,closSem_v_to_words v2) with (SOME
              bytes,SOME data) ->
                let (cfg,progs) = closSem_state_compile_oracle s 0 in
                let new_oracle = misc_shift_seq 1
                  (closSem_state_compile_oracle s) in
                 (if DISJOINT (FDOM (closSem_state_code s)) (set_of_list
                   (MAP FST (SND progs))) /\
                     ALL_DISTINCT (MAP FST (SND progs)) then
                  (match closSem_state_compile s cfg progs,progs with SOME
                    (bytes',data',cfg'),(exps,aux) ->
                       if bytes = bytes' /\ data = data' /\
                          FST (new_oracle 0) = cfg' /\ ~(exps = []) then
                        (let s' = closSem_state_clock_fupd (K
                          (closSem_state_clock s - 1))
                          (closSem_state_compile_oracle_fupd (K new_oracle)
                          (closSem_state_code_fupd (K (closSem_state_code s |++
                          aux))
                           s)) in
                           if closSem_state_clock s = 0 then (Rerr (Rabort
                             Rtimeout_error),s')
                           else (Rval exps,s'))
                       else ((Rerr (Rabort Rtype_error):(clos_exp
                         list,closSem_v)semanticPrimitives_result),s)
                   | _ -> (Rerr (Rabort Rtype_error),s))
                   else (Rerr (Rabort Rtype_error),s))
             | _ -> (Rerr (Rabort Rtype_error),s))
        | _ -> (Rerr (Rabort Rtype_error),s))`;;

(* the termination relation that HOL4 gives is
     MEASURE const_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 closSemScript.sml:170-175: the tactic that proves the termination *)
let make_const_def,make_const_ind = define_shaped_rec
  "nested"
  `(make_const (ConstInt i) = closSem_Number i) /\
   (make_const (ConstStr s) = closSem_ByteVector (MAP (n2w o ORD) (explode
    s))) /\
   (make_const (ConstWord64 w) = closSem_Word64 w) /\
   (make_const (ConstCons t cs) = closSem_Block t (MAP make_const cs))`;;

let do_int_app_def = new_definition
  `closSem_do_int_app x1 x2 =
   match (x1,x2) with
     (clos_Const n,[]) -> SOME (closSem_Number n)
   | (clos_Add,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Number (n1 + n2))
   | (clos_Sub,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Number (n1 - n2))
   | (clos_Mult,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Number (n1 * n2))
   | (clos_Div,[closSem_Number n1; closSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (closSem_Number (n1 / n2)))
   | (clos_Mod,[closSem_Number n1; closSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (closSem_Number (n1 % n2)))
   | (clos_Less,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Boolv (n1 < n2))
   | (clos_LessEq,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Boolv (n1 <= n2))
   | (clos_Greater,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Boolv (n1 > n2))
   | (clos_GreaterEq,[closSem_Number n1; closSem_Number n2]) -> SOME
     (closSem_Boolv (n1 >= n2))
   | (clos_LessConstSmall n,[closSem_Number i]) ->
         (if (&0) <= i /\ i <= (&1000000) /\ n < 1000000 then
           SOME (closSem_Boolv (i < &n)) else NONE)
   | ((op:clos_int_op),(vs:closSem_v list)) -> NONE`;;

let opw_lookup_def = define_general
  `(opw_lookup backend_common_Andw = word_and) /\
   (opw_lookup backend_common_Orw = word_or) /\
   (opw_lookup backend_common_Xor = word_xor) /\
   (opw_lookup backend_common_Add = word_add) /\
   (opw_lookup backend_common_Sub = word_sub)`;;
add_simp opw_lookup_def;;

let do_word_app_def = new_definition
  `closSem_do_word_app x1 ws =
     match (x1,ws) with
       (WordOpw ast_W8 opw,[closSem_Number n1; closSem_Number n2]) ->
          (match some (\((w1:word8),(w2:word8)). n1 = &(w2n w1) /\ n2 =
            &(w2n w2)) with NONE -> NONE
           | SOME (w1,w2) -> SOME (closSem_Number (&(w2n (opw_lookup opw w1
             w2)))))
     | (WordOpw ast_W64 opw,[closSem_Word64 w1; closSem_Word64 w2]) ->
           SOME (closSem_Word64 (opw_lookup opw w1 w2))
     | (WordTest ast_W8 test,[closSem_Number n1; closSem_Number n2]) ->
          (if (&0) <= n1 /\ n1 < (&256) /\ (&0) <= n2 /\ n2 < (&256) then
             (match test with ast_Equal -> SOME (closSem_Boolv (n1 = n2))
              | ast_Compare cmp -> SOME (closSem_Boolv
                (semanticPrimitives_int_cmp cmp n1 n2))
              | _ -> NONE)
           else NONE)
     | (WordShift ast_W8 sh n,[closSem_Number i]) ->
          (match some (\(w:word8). i = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (closSem_Number (&(w2n (shift_lookup sh w n)))))
     | (WordShift ast_W64 sh n,[closSem_Word64 w]) ->
          SOME (closSem_Word64 (shift_lookup sh w n))
     | (WordFromInt,[closSem_Number i]) ->
          SOME (closSem_Word64 (i2w i))
     | (WordToInt,[closSem_Word64 w]) ->
          SOME (closSem_Number (&(w2n w)))
     | (WordFromWord T,[closSem_Word64 w]) ->
          SOME (closSem_Number (&(w2n ((w2w:word64->word8) w))))
     | (WordFromWord F,[closSem_Number n]) ->
          (match some (\(w:word8). n = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (closSem_Word64 (w2w w)))
     | (FP_top t_op,ws) ->
           (match ws with [closSem_Word64 w1; closSem_Word64 w2;
             closSem_Word64 w3] ->
                (SOME (closSem_Word64 (fp_top_comp t_op w1 w2 w3)))
            | _ -> NONE)
     | (FP_bop bop,ws) ->
           (match ws with [closSem_Word64 w1; closSem_Word64 w2] -> (SOME
             (closSem_Word64 (fp_bop_comp bop w1 w2)))
            | _ -> NONE)
     | (FP_uop uop,ws) ->
           (match ws with [closSem_Word64 w] -> (SOME (closSem_Word64
             (fp_uop_comp uop w)))
            | _ -> NONE)
     | (FP_cmp cmp,ws) ->
           (match ws with [closSem_Word64 w1; closSem_Word64 w2] -> (SOME
             (closSem_Boolv (fp_cmp_comp cmp w1 w2)))
            | _ -> NONE)
     | ((op:clos_word_op),(vs:closSem_v list)) -> NONE`;;

let closSem_dest_thunk_ret_INDUCT,closSem_dest_thunk_ret_RECURSION =
  define_datatype
  "closSem_dest_thunk_ret =
     closSem_BadRef
   | closSem_NotThunk
   | closSem_IsThunk thunk_mode closSem_v";;

let closSem_dest_thunk_def = new_definition
  `closSem_dest_thunk vs refs =
   match vs with
     [closSem_RefPtr b ptr] ->
     (match FLOOKUP refs ptr with NONE -> closSem_BadRef
      | SOME (closSem_Thunk Evaluated v) ->
          if b then closSem_BadRef else closSem_IsThunk Evaluated v
      | SOME (closSem_Thunk NotEvaluated v) ->
          if b then closSem_BadRef else closSem_IsThunk NotEvaluated v
      | SOME _ -> closSem_NotThunk)
   | vs -> closSem_NotThunk`;;

let store_thunk_def = new_definition
  `store_thunk ptr v refs =
     match FLOOKUP refs ptr with SOME (closSem_Thunk NotEvaluated _) -> SOME
       (refs |+ (ptr,v))
     | _ -> NONE`;;

let closSem_update_thunk_def = new_definition
  `closSem_update_thunk x1' refs x3 =
   match (x1',x3) with
     ([closSem_RefPtr F ptr],[v]) ->
     (match closSem_dest_thunk [v] refs with closSem_NotThunk -> store_thunk
       ptr (closSem_Thunk Evaluated v) refs
      | _ -> NONE)
   | (_,_) -> NONE`;;

let closSem_bad_thunk_update_def = new_definition
  `closSem_bad_thunk_update m v refs <=>
     m = Evaluated /\ ~(closSem_dest_thunk [v] refs = closSem_NotThunk)`;;

let closSem_do_app_def = new_definition
  `closSem_do_app (op:clos_op) (vs:closSem_v list) (s:('c,'ffi)closSem_state) =
     match (op,vs) with (clos_GlobOp (clos_Global n),([]:closSem_v list)) ->
         (match get_global n (closSem_state_globals s) with SOME (SOME v) ->
           (Rval (v,s))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_Global _),[closSem_Number i]) ->
         (if i < (&0) then ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result) else match get_global
           (num_of_int i) (closSem_state_globals s) with SOME (SOME v) -> (Rval
           (v,s))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_SetGlobal n),[v]) ->
         (match get_global n (closSem_state_globals s) with SOME NONE ->
           Rval (closSem_Unit,closSem_state_globals_fupd (K (LUPDATE (SOME v) n
           (closSem_state_globals s)))
              s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_GlobOp clos_AllocGlobal,[closSem_Number i]) ->
         (if i < (&0) then ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result)
          else Rval (closSem_Unit,closSem_state_globals_fupd (K (APPEND
            (closSem_state_globals s) (REPLICATE (num_of_int i) NONE))) s))
     | (clos_BlockOp (clos_Constant c),[]) -> Rval (make_const c,s)
     | (clos_BlockOp (clos_Cons tag),xs) -> Rval (closSem_Block tag xs,s)
     | (clos_BlockOp (clos_ConsExtend tag),CONS (closSem_Block _ xs') (CONS
       (closSem_Number lower) (CONS (closSem_Number len) (CONS (closSem_Number
       tot) xs)))) ->
         if lower < (&0) \/ len < (&0) \/ &(LENGTH xs') < lower + len \/
            tot = (&0) \/ ~(tot = &(LENGTH xs) + len) then
           ((Rerr (Rabort
             Rtype_error)):(closSem_v#('c,'ffi)closSem_state
             ,closSem_v)semanticPrimitives_result)
         else Rval (closSem_Block tag (APPEND xs (TAKE (num_of_int len)
           (DROP (num_of_int lower) xs'))),s)
     | (clos_BlockOp (clos_ConsExtend tag),_) -> ((Rerr (Rabort
       Rtype_error)):(closSem_v#('c,'ffi)closSem_state
       ,closSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[closSem_Block tag xs; closSem_Number i]) ->
         if (&0) <= i /\ num_of_int i < LENGTH xs then Rval (EL (num_of_int
           i) xs,s) else ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[closSem_RefPtr _ ptr; closSem_Number i]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval (EL (num_of_int i)
               xs,s)
              else ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_BoolTest test),[v1; v2]) ->
         (if (~(v1 = closSem_Boolv T) /\ ~(v1 = closSem_Boolv F)) then
           ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result) else if (~(v2 = closSem_Boolv
           T) /\ ~(v2 = closSem_Boolv F)) then ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result) else Rval (closSem_Boolv (v1 =
           v2),s))
     | (clos_BlockOp clos_BoolNot,[v1]) ->
         (if v1 = closSem_Boolv T then Rval (closSem_Boolv F,s) else if v1 =
           closSem_Boolv F then Rval (closSem_Boolv T,s) else ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_ElemAt n),[closSem_Block tag xs]) ->
         if n < LENGTH xs then Rval (EL n xs,s) else ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result)
     | (clos_BlockOp clos_ListAppend,[x1; x2]) ->
         (match (closSem_v_to_list x1,closSem_v_to_list x2) with (SOME
           xs,SOME ys) -> Rval (closSem_list_to_v (APPEND xs ys),s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_LengthBlock,[closSem_Block tag xs]) ->
         Rval (closSem_Number (&(LENGTH xs)),s)
     | (clos_MemOp clos_Length,[closSem_RefPtr _ ptr]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ValueArray xs) ->
               Rval (closSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(closSem_v#('c,'ffi)closSem_state
             ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_LengthByte,[closSem_RefPtr _ ptr]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ByteArray xs) ->
               Rval (closSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(closSem_v#('c,'ffi)closSem_state
             ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_RefByte F),[closSem_Number i; closSem_Number b]) ->
          if (&0) <= i /\ (?(w:word8). b = &(w2n w)) then
            let ptr = (minimal ptr. ~(ptr IN FDOM (closSem_state_refs s)))
              in
              Rval (closSem_RefPtr T ptr,closSem_state_refs_fupd (K
                (closSem_state_refs s |+
                (ptr,closSem_ByteArray (REPLICATE (num_of_int i) (i2w b)))))
                  s)
          else ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_RefArray,[closSem_Number i; v]) ->
         if (&0) <= i then
           let ptr = (minimal ptr. ~(ptr IN FDOM (closSem_state_refs s))) in
             Rval (closSem_RefPtr T ptr,closSem_state_refs_fupd (K
               (closSem_state_refs s |+
               (ptr,closSem_ValueArray (REPLICATE (num_of_int i) v)))) s)
          else ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_DerefByte,[closSem_RefPtr _ ptr; closSem_Number i])
       ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ByteArray ws) ->
             (if (&0) <= i /\ i < &(LENGTH ws) then Rval (closSem_Number
               (&(w2n (EL (num_of_int i) ws))),s)
              else ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_UpdateByte,[closSem_RefPtr _ ptr; closSem_Number i;
       closSem_Number b]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ByteArray bs) ->
             (if (&0) <= i /\ i < &(LENGTH bs) /\ (?(w:word8). b = &(w2n w))
               then
                Rval (closSem_Unit,closSem_state_refs_fupd (K
                  (closSem_state_refs s |+
                  (ptr,closSem_ByteArray (LUPDATE (i2w b) (num_of_int i)
                    bs)))) s)
              else ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ConcatByteVec,[lv]) ->
         (match (some (\wss. closSem_v_to_list lv = SOME (MAP
           closSem_ByteVector wss))) with SOME wss -> Rval (closSem_ByteVector
           (FLAT wss),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_FromList n),[lv]) ->
         (match closSem_v_to_list lv with SOME vs -> Rval (closSem_Block n
           vs,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_FromListByte,[lv]) ->
         (match some (\ns. closSem_v_to_list lv = SOME (MAP (closSem_Number
           o (&)) ns) /\ ALL (\n. n < 256) ns) with SOME ns -> Rval
           (closSem_ByteVector (MAP n2w ns),s)
          | NONE -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ToListByte,[closSem_ByteVector bs]) ->
         (Rval (closSem_list_to_v (MAP (\b. closSem_Number (&(w2n b)))
           bs),s))
     | (clos_MemOp clos_LengthByteVec,[closSem_ByteVector bs]) ->
         (Rval (closSem_Number (&(LENGTH bs)),s))
     | (clos_MemOp clos_DerefByteVec,[closSem_ByteVector bs; closSem_Number
       i]) ->
         (if (&0) <= i /\ i < &(LENGTH bs) then
            Rval (closSem_Number (&(w2n (EL (num_of_int i) bs))),s)
          else ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte F),[closSem_ByteVector ws; closSem_Number
       srcoff; closSem_Number len; closSem_RefPtr _ dst; closSem_Number
       dstoff]) ->
         (match FLOOKUP (closSem_state_refs s) dst with SOME
           (closSem_ByteArray ds) ->
            (match copy_array (ws,srcoff) len (SOME (ds,dstoff)) with SOME
              ds -> Rval (closSem_Unit,closSem_state_refs_fupd (K
              (closSem_state_refs s |+ (dst,closSem_ByteArray ds))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(closSem_v#('c,'ffi)closSem_state
               ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte F),[closSem_RefPtr _ src; closSem_Number
       srcoff; closSem_Number len; closSem_RefPtr _ dst; closSem_Number
       dstoff]) ->
         (match (FLOOKUP (closSem_state_refs s) src,FLOOKUP
           (closSem_state_refs s) dst) with (SOME (closSem_ByteArray ws),SOME
           (closSem_ByteArray ds)) ->
            (match copy_array (ws,srcoff) len (SOME (ds,dstoff)) with SOME
              ds -> Rval (closSem_Unit,closSem_state_refs_fupd (K
              (closSem_state_refs s |+ (dst,closSem_ByteArray ds))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(closSem_v#('c,'ffi)closSem_state
               ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte T),[closSem_ByteVector ws; closSem_Number
       srcoff; closSem_Number len]) ->
        (match copy_array (ws,srcoff) len NONE with SOME ds -> Rval
          (closSem_ByteVector ds,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte T),[closSem_RefPtr _ src; closSem_Number
       srcoff; closSem_Number len]) ->
        (match FLOOKUP (closSem_state_refs s) src with SOME
          (closSem_ByteArray ws) ->
           (match copy_array (ws,srcoff) len NONE with SOME ds -> Rval
             (closSem_ByteVector ds,s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(closSem_v#('c,'ffi)closSem_state
              ,closSem_v)semanticPrimitives_result))
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_XorByte,[closSem_RefPtr _ dst; closSem_ByteVector
       ws]) ->
        (match FLOOKUP (closSem_state_refs s) dst with SOME
          (closSem_ByteArray ds) ->
           (match xor_bytes ws ds with SOME ds1 -> Rval
             (closSem_Unit,closSem_state_refs_fupd (K (closSem_state_refs s |+
             (dst,closSem_ByteArray ds1))) s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(closSem_v#('c,'ffi)closSem_state
              ,closSem_v)semanticPrimitives_result))
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_StringCmp b cmp),[closSem_ByteVector b1;
       closSem_ByteVector b2]) ->
        (let s1 = implode (MAP (CHR o w2n) b1) in
         let s2 = implode (MAP (CHR o w2n) b2) in
           Rval (closSem_Boolv (str_cmp b cmp s1 s2),s))
     | (clos_BlockOp (clos_TagEq n),[closSem_Block tag xs]) ->
         Rval (closSem_Boolv (tag = n),s)
     | (clos_BlockOp (clos_LenEq l),[closSem_Block tag xs]) ->
         Rval (closSem_Boolv (LENGTH xs = l),s)
     | (clos_BlockOp (clos_TagLenEq n l),[closSem_Block tag xs]) ->
         Rval (closSem_Boolv (tag = n /\ LENGTH xs = l),s)
     | (clos_BlockOp (clos_EqualConst p),[x1]) ->
         (match p with clos_Int i -> (match x1 with closSem_Number j -> Rval
           (closSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
          | clos_W64 i -> (match x1 with closSem_Word64 j -> Rval
            (closSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
          | clos_Str i -> (match x1 with closSem_ByteVector j -> Rval
            (closSem_Boolv (j = MAP (n2w o ORD) (explode i)),s)
                      | _ -> ((Rerr (Rabort
                        Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                        ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_Equal,[x1; x2]) ->
         (match closSem_do_eq x1 x2 with Eq_val b -> Rval (closSem_Boolv
           b,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_Ref,xs) ->
         let ptr = (minimal ptr. ~(ptr IN FDOM (closSem_state_refs s))) in
           Rval (closSem_RefPtr T ptr,closSem_state_refs_fupd (K
             (closSem_state_refs s |+ (ptr,closSem_ValueArray xs))) s)
     | (clos_MemOp clos_Update,[closSem_RefPtr _ ptr; closSem_Number i; x])
       ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval
               (closSem_Unit,closSem_state_refs_fupd (K (closSem_state_refs s
               |+
                              (ptr,closSem_ValueArray (LUPDATE x (num_of_int
                                i) xs)))) s)
              else ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_IntOp int_op,vs) ->
         (match closSem_do_int_app int_op vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_WordOp word_op,vs) ->
         (match closSem_do_word_app word_op vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(closSem_v#('c,'ffi)closSem_state
           ,closSem_v)semanticPrimitives_result))
     | (clos_FFI n,[closSem_ByteVector conf; closSem_RefPtr _ ptr]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ByteArray ws) ->
            (match call_FFI (closSem_state_ffi s) (ffi_ExtCall n) conf ws
              with FFI_return ffi' ws' ->
                 Rval (closSem_Unit,closSem_state_ffi_fupd (K ffi')
                   (closSem_state_refs_fupd (K (closSem_state_refs s |+
                   (ptr,closSem_ByteArray ws')))
                       s))
             | FFI_final outcome ->
                 Rerr (Rabort (Rffi_error outcome)))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_BoundsCheckBlock,[closSem_Block tag ys;
       closSem_Number i]) ->
         Rval (closSem_Boolv ((&0) <= i /\ i < &(LENGTH ys)),s)
     | (clos_MemOp (clos_BoundsCheckByte loose),[closSem_ByteVector bs;
       closSem_Number i]) ->
         Rval (closSem_Boolv ((&0) <= i /\ (if loose then (<=) else (<)) i
           (&(LENGTH bs))),s)
     | (clos_MemOp (clos_BoundsCheckByte loose),[closSem_RefPtr _ ptr;
       closSem_Number i]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ByteArray ws) ->
              Rval (closSem_Boolv ((&0) <= i /\ (if loose then (<=) else
                (<)) i (&(LENGTH ws))),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_BoundsCheckArray,[closSem_RefPtr _ ptr;
       closSem_Number i]) ->
         (match FLOOKUP (closSem_state_refs s) ptr with SOME
           (closSem_ValueArray ws) ->
              Rval (closSem_Boolv ((&0) <= i /\ i < &(LENGTH ws)),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ConfigGC,[closSem_Number _; closSem_Number _]) ->
       (Rval (closSem_Unit,s))
     | (clos_ThunkOp th_op,vs) ->
         (match (th_op,vs) with (AllocThunk m,[v]) ->
              (if closSem_bad_thunk_update m v (closSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result) else let ptr = (minimal
                ptr. ~(ptr IN FDOM (closSem_state_refs s))) in
                 Rval (closSem_RefPtr F ptr,closSem_state_refs_fupd (K
                   (closSem_state_refs s |+ (ptr,closSem_Thunk m v))) s))
          | (UpdateThunk m,[closSem_RefPtr F ptr; v]) ->
              (if closSem_bad_thunk_update m v (closSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                ,closSem_v)semanticPrimitives_result) else match FLOOKUP
                (closSem_state_refs s) ptr with SOME (closSem_Thunk
                NotEvaluated _) ->
                  Rval (closSem_Unit,closSem_state_refs_fupd (K
                    (closSem_state_refs s |+ (ptr,closSem_Thunk m v))) s)
               | _ -> ((Rerr (Rabort
                 Rtype_error)):(closSem_v#('c,'ffi)closSem_state
                 ,closSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(closSem_v#('c,'ffi)closSem_state
            ,closSem_v)semanticPrimitives_result))
     | _ -> ((Rerr (Rabort
       Rtype_error)):(closSem_v#('c,'ffi)closSem_state
       ,closSem_v)semanticPrimitives_result)`;;

let closSem_dec_clock_def = new_definition
  `closSem_dec_clock n (s:('c,'ffi)closSem_state) = closSem_state_clock_fupd
  (K (closSem_state_clock s - n)) s`;;

(* [local] *)
let LESS_EQ_dec_clock = prove
 (`closSem_state_clock
     (r:('c,'ffi)closSem_state) <= closSem_state_clock (closSem_dec_clock
       n s) ==> closSem_state_clock r <= closSem_state_clock s`,
  CHEAT_TAC);;

let find_code_def = new_definition
  `closSem_find_code p args code =
     match FLOOKUP code p with NONE -> NONE
     | SOME (arity,exp) -> if LENGTH args = arity then SOME (args,exp)
                              else NONE`;;

(* The evaluation is defined as a clocked functional version of
   a conventional big-step operational semantics. *)

(* Proving termination of the evaluator directly is tricky. We make
   our life simpler by forcing the clock to stay good using
   fix_clock. At the bottom of this file, we remove all occurrences
   of fix_clock. *)

let closSem_fix_clock_def = new_definition
  `closSem_fix_clock s (res,s1) = (res,closSem_state_clock_fupd (K (MIN
  (closSem_state_clock s) (closSem_state_clock s1))) s1)`;;

(* fix_clock_IMP[local] *)
let closSem_fix_clock_IMP = prove
 (`closSem_fix_clock s x = (res,s1) ==> closSem_state_clock s1 <=
  closSem_state_clock s`,
  CHEAT_TAC);;

(* The semantics of expression evaluation is defined next. For
   convenience of subsequent proofs, the evaluation function is
   defined to evaluate a list of clos_exp expressions. *)

let check_loc_def = define_cases
  `(check_loc (max_app:num) NONE loc num_params num_args so_far <=>
        num_args <= max_app) /\
   (check_loc (max_app:num) (SOME p) loc num_params num_args so_far <=>
        num_params = num_args /\ so_far = (0:num) /\ SOME p = loc)`;;

let app_kind_INDUCT,app_kind_RECURSION = define_datatype
  "app_kind =
     Partial_app closSem_v
   | Full_app clos_exp (closSem_v list) (closSem_v list)";;

let dest_closure_def = new_definition
  `dest_closure max_app loc_opt f args =
     match f with closSem_Closure loc arg_env clo_env num_args exp ->
         if check_loc max_app loc_opt loc num_args (LENGTH args) (LENGTH
           arg_env) /\ LENGTH arg_env < num_args then
           if ~(LENGTH args + LENGTH arg_env < num_args) then
             SOME (Full_app exp
                            (APPEND (APPEND (REVERSE (TAKE (num_args -
                              LENGTH arg_env) (REVERSE args)))
                             arg_env) clo_env)
                            (REVERSE (DROP (num_args - LENGTH arg_env)
                              (REVERSE args))))
           else SOME (Partial_app (closSem_Closure loc (APPEND args arg_env)
             clo_env num_args exp))
         else NONE
     | closSem_Recclosure loc arg_env clo_env fns i ->
         let (num_args,exp) = EL i fns in
           if LENGTH fns <= i \/
              ~(check_loc max_app
                         loc_opt
                         (OPTION_MAP ((+) (2 * i)) loc) num_args
                         (LENGTH args)
                         (LENGTH arg_env)) \/
              ~(LENGTH arg_env < num_args) then NONE
           else let rs = list_of_seq (closSem_Recclosure loc [] clo_env fns)
             (LENGTH fns) in
               if ~(LENGTH args + LENGTH arg_env < num_args) then
                 SOME (Full_app exp
                              (APPEND (APPEND (APPEND (REVERSE (TAKE
                                (num_args - LENGTH arg_env) (REVERSE args)))
                              arg_env) rs) clo_env)
                              (REVERSE (DROP (num_args - LENGTH arg_env)
                                (REVERSE args))))
               else SOME (Partial_app (closSem_Recclosure loc (APPEND args
                 arg_env) clo_env fns i))
     | _ -> NONE`;;

let dest_closure_length = prove
 (`!max_app loc_opt f args exp args1 args2 so_far.
     dest_closure max_app loc_opt f args = SOME (Full_app exp args1 args2)
       ==>
     LENGTH args2 < LENGTH args`,
  CHEAT_TAC);;

let clos_env_def = new_definition
  `clos_env restrict names env =
     if restrict then lookup_vars names env else SOME env`;;

let build_recc_def = new_definition
  `build_recc restrict loc env names fns =
     match clos_env restrict names env with SOME env1 -> SOME (list_of_seq
       (closSem_Recclosure loc [] env1 fns) (LENGTH fns))
     | NONE -> NONE`;;

(* HOL4 closSemScript.sml:639-649: HOL4 computes this statement *)
let case_eq_thms = prove
 (`((match (x16:const_part) with clos_Con y1 y2 -> (f29:num->num list->'a) y1
  y2 | clos_Int y1 -> (f110:int->'a) y1 | clos_Str y1 -> (f215:mlstring->'a)
  y1 | clos_W64 y1 -> (f34:64 word->'a) y1) = (v:'a) <=> (?(n:num) (l5:num
  list). x16 = clos_Con n l5 /\ f29 n l5 = v) \/ (?(i:int). x16 = clos_Int i
  /\ f110 i = v) \/ (?(m1:mlstring). x16 = clos_Str m1 /\ f215 m1 = v) \/
  (?(c:64 word). x16 = clos_W64 c /\ f34 c = v)) /\ ((match (x15:clos_op)
  with clos_Label y1 -> (f27:num->'a) y1 | clos_FFI y1 -> (f19:mlstring->'a)
  y1 | clos_IntOp y1 -> (f214:clos_int_op->'a) y1 | clos_WordOp y1 ->
  (f33:clos_word_op->'a) y1 | clos_BlockOp y1 -> (f44:block_op->'a) y1 |
  clos_GlobOp y1 -> (f53:glob_op->'a) y1 | clos_MemOp y1 ->
  (f63:clos_mem_op->'a) y1 | clos_Install -> v | clos_ThunkOp y1 ->
  (f72:ast_thunk_op->'a) y1) = (v20:'a) <=> (?(n:num). x15 = clos_Label n
  /\ f27 n = v20) \/ (?(m1:mlstring). x15 = clos_FFI m1 /\ f19 m1 = v20) \/
  (?(i1:clos_int_op). x15 = clos_IntOp i1 /\ f214 i1 = v20) \/
  (?(w1:clos_word_op). x15 = clos_WordOp w1 /\ f33 w1 = v20) \/
  (?(b1:block_op). x15 = clos_BlockOp b1 /\ f44 b1 = v20) \/ (?(g:glob_op).
  x15 = clos_GlobOp g /\ f53 g = v20) \/ (?(m:clos_mem_op). x15 = clos_MemOp
  m /\ f63 m = v20) \/ x15 = clos_Install /\ v = v20 \/ (?(t2:ast_thunk_op).
  x15 = clos_ThunkOp t2 /\ f72 t2 = v20)) /\ ((match (x14:clos_int_op) with
  clos_Const y1 -> (f24:int->'a) y1 | clos_Add -> v | clos_Sub -> (v1:'a) |
  clos_Mult -> (v2:'a) | clos_Div -> (v3:'a) | clos_Mod -> (v4:'a) |
  clos_Less -> (v5:'a) | clos_LessEq -> (v6:'a) | clos_Greater -> (v7:'a) |
  clos_GreaterEq -> (v8:'a) | clos_LessConstSmall y1 -> (f17:num->'a) y1) =
  v20 <=> (?(i:int). x14 = clos_Const i /\ f24 i = v20) \/ x14 = clos_Add
  /\ v = v20 \/ x14 = clos_Sub /\ v1 = v20 \/ x14 = clos_Mult /\ v2 = v20 \/
  x14 = clos_Div /\ v3 = v20 \/ x14 = clos_Mod /\ v4 = v20 \/ x14 = clos_Less
  /\ v5 = v20 \/ x14 = clos_LessEq /\ v6 = v20 \/ x14 = clos_Greater /\ v7 =
  v20 \/ x14 = clos_GreaterEq /\ v8 = v20 \/ (?(n:num). x14 =
  clos_LessConstSmall n /\ f17 n = v20)) /\ ((match (x13:clos_word_op) with
  WordOpw y1 y2 -> (f28:word_size->opw->'a) y1 y2 | WordShift y1 y2 y3 ->
  (f18:word_size->ast_shift->num->'a) y1 y2 y3 | WordTest y1 y2 ->
  (f213:word_size->ast_test->'a) y1 y2 | WordFromInt -> v | WordToInt -> v1 |
  WordFromWord y1 -> (f31:bool->'a) y1 | FP_cmp y1 -> (f43:fp_cmp->'a) y1 |
  FP_uop y1 -> (f52:fp_uop->'a) y1 | FP_bop y1 -> (f62:fp_bop->'a) y1 |
  FP_top y1 -> (f71:fp_top->'a) y1) = v20 <=> (?(w:word_size) (o2:opw). x13 =
  WordOpw w o2 /\ f28 w o2 = v20) \/ (?(w:word_size) (s:ast_shift) (n:num).
  x13 = WordShift w s n /\ f18 w s n = v20) \/ (?(w:word_size) (t1:ast_test).
  x13 = WordTest w t1 /\ f213 w t1 = v20) \/ x13 = WordFromInt /\ v = v20 \/
  x13 = WordToInt /\ v1 = v20 \/ (?(b:bool). x13 = WordFromWord b /\ f31 b =
  v20) \/ (?(f36:fp_cmp). x13 = FP_cmp f36 /\ f43 f36 = v20) \/
  (?(f35:fp_uop). x13 = FP_uop f35 /\ f52 f35 = v20) \/ (?(f30:fp_bop). x13 =
  FP_bop f30 /\ f62 f30 = v20) \/ (?(f':fp_top). x13 = FP_top f' /\ f71 f' =
  v20)) /\ ((match (x12:block_op) with clos_Cons y1 -> f27 y1 | clos_ElemAt
  y1 -> f17 y1 | clos_TagLenEq y1 y2 -> (f212:num->num->'a) y1 y2 |
  clos_LenEq y1 -> (f32:num->'a) y1 | clos_TagEq y1 -> (f42:num->'a) y1 |
  clos_LengthBlock -> v | clos_BoolTest y1 -> (f51:ast_test->'a) y1 |
  clos_BoolNot -> v1 | clos_BoundsCheckBlock -> v2 | clos_ConsExtend y1 ->
  (f61:num->'a) y1 | clos_FromList y1 -> (f7:num->'a) y1 | clos_ListAppend ->
  v3 | clos_Constant y1 -> (f8:const->'a) y1 | clos_Equal -> v4 |
  clos_EqualConst y1 -> (f9:const_part->'a) y1 | clos_Build y1 ->
  (f10:const_part list->'a) y1) = v20 <=> (?(n:num). x12 = clos_Cons n /\ f27
  n = v20) \/ (?(n:num). x12 = clos_ElemAt n /\ f17 n = v20) \/ (?(n:num)
  (n0:num). x12 = clos_TagLenEq n n0 /\ f212 n n0 = v20) \/ (?(n:num). x12 =
  clos_LenEq n /\ f32 n = v20) \/ (?(n:num). x12 = clos_TagEq n /\ f42 n =
  v20) \/ x12 = clos_LengthBlock /\ v = v20 \/ (?(t1:ast_test). x12 =
  clos_BoolTest t1 /\ f51 t1 = v20) \/ x12 = clos_BoolNot /\ v1 = v20 \/ x12
  = clos_BoundsCheckBlock /\ v2 = v20 \/ (?(n:num). x12 = clos_ConsExtend n
  /\ f61 n = v20) \/ (?(n:num). x12 = clos_FromList n /\ f7 n = v20) \/ x12 =
  clos_ListAppend /\ v3 = v20 \/ (?(c2:const). x12 = clos_Constant c2 /\ f8
  c2 = v20) \/ x12 = clos_Equal /\ v4 = v20 \/ (?(c1:const_part). x12 =
  clos_EqualConst c1 /\ f9 c1 = v20) \/ (?(l4:const_part list). x12 =
  clos_Build l4 /\ f10 l4 = v20)) /\ ((match (x11:glob_op) with clos_Global
  y1 -> f27 y1 | clos_SetGlobal y1 -> f17 y1 | clos_AllocGlobal -> v |
  clos_GlobalsPtr -> v1 | clos_SetGlobalsPtr -> v2) = v20 <=> (?(n:num). x11
  = clos_Global n /\ f27 n = v20) \/ (?(n:num). x11 = clos_SetGlobal n /\ f17
  n = v20) \/ x11 = clos_AllocGlobal /\ v = v20 \/ x11 = clos_GlobalsPtr
  /\ v1 = v20 \/ x11 = clos_SetGlobalsPtr /\ v2 = v20) /\ ((match
  (x10:clos_mem_op) with clos_Ref -> v | clos_Update -> v1 | clos_El -> v2 |
  clos_Length -> v3 | clos_LengthByte -> v4 | clos_RefByte y1 ->
  (f20:bool->'a) y1 | clos_RefArray -> v5 | clos_DerefByte -> v6 |
  clos_UpdateByte -> v7 | clos_ConcatByteVec -> v8 | clos_CopyByte y1 ->
  (f16:bool->'a) y1 | clos_FromListByte -> (v9:'a) | clos_ToListByte ->
  (v10:'a) | clos_LengthByteVec -> (v11:'a) | clos_DerefByteVec -> (v12:'a) |
  clos_StringCmp y1 y2 -> (f211:bool->opb->'a) y1 y2 | clos_XorByte ->
  (v13:'a) | clos_BoundsCheckArray -> (v14:'a) | clos_BoundsCheckByte y1 ->
  f31 y1 | clos_MutCons y1 y2 -> (f41:num->num->'a) y1 y2 | clos_UpdateCons
  -> (v15:'a) | clos_FinaliseCons -> (v16:'a) | clos_ConfigGC -> (v17:'a)) =
  v20 <=> x10 = clos_Ref /\ v = v20 \/ x10 = clos_Update /\ v1 = v20 \/ x10 =
  clos_El /\ v2 = v20 \/ x10 = clos_Length /\ v3 = v20 \/ x10 =
  clos_LengthByte /\ v4 = v20 \/ (?(b:bool). x10 = clos_RefByte b /\ f20 b =
  v20) \/ x10 = clos_RefArray /\ v5 = v20 \/ x10 = clos_DerefByte /\ v6 = v20
  \/ x10 = clos_UpdateByte /\ v7 = v20 \/ x10 = clos_ConcatByteVec /\ v8 =
  v20 \/ (?(b:bool). x10 = clos_CopyByte b /\ f16 b = v20) \/ x10 =
  clos_FromListByte /\ v9 = v20 \/ x10 = clos_ToListByte /\ v10 = v20 \/ x10
  = clos_LengthByteVec /\ v11 = v20 \/ x10 = clos_DerefByteVec /\ v12 = v20
  \/ (?(b:bool) (o1:opb). x10 = clos_StringCmp b o1 /\ f211 b o1 = v20) \/
  x10 = clos_XorByte /\ v13 = v20 \/ x10 = clos_BoundsCheckArray /\ v14 = v20
  \/ (?(b:bool). x10 = clos_BoundsCheckByte b /\ f31 b = v20) \/ (?(n:num)
  (n0:num). x10 = clos_MutCons n n0 /\ f41 n n0 = v20) \/ x10 =
  clos_UpdateCons /\ v15 = v20 \/ x10 = clos_FinaliseCons /\ v16 = v20 \/ x10
  = clos_ConfigGC /\ v17 = v20) /\ ((match (x9:ast_thunk_op) with AllocThunk
  y1 -> (f26:thunk_mode->'a) y1 | UpdateThunk y1 -> (f15:thunk_mode->'a) y1 |
  ForceThunk -> v) = v20 <=> (?(t:thunk_mode). x9 = AllocThunk t /\ f26 t =
  v20) \/ (?(t:thunk_mode). x9 = UpdateThunk t /\ f15 t = v20) \/ x9 =
  ForceThunk /\ v = v20) /\ ((match (x8:'a list) with [] -> (v18:'b) | (CONS
  y1 y2) -> (f25:'a->'a list->'b) y1 y2) = (v21:'b) <=> x8 = [] /\ v18 = v21
  \/ (?(a1:'a) (l3:'a list). x8 = CONS a1 l3 /\ f25 a1 l3 = v21)) /\ ((match
  (x7:'a option) with NONE -> v18 | SOME y1 -> (f21:'a->'b) y1) = v21 <=> x7
  = NONE /\ v18 = v21 \/ (?(a1:'a). x7 = SOME a1 /\ f21 a1 = v21)) /\ ((match
  (x6:closSem_v) with closSem_Number y1 -> f24 y1 | closSem_Word64 y1 ->
  (f14:64 word->'a) y1 | closSem_Block y1 y2 -> (f210:num->closSem_v
  list->'a) y1 y2 | closSem_ByteVector y1 -> (f3:(8 word) list->'a) y1 |
  closSem_RefPtr y1 y2 -> (f4:bool->num->'a) y1 y2 | closSem_Closure y1 y2 y3
  y4 y5 -> (f5:num option->closSem_v list->closSem_v list->num->clos_exp->'a)
  y1 y2 y3 y4 y5 | closSem_Recclosure y1 y2 y3 y4 y5 -> (f6:num
  option->closSem_v list->closSem_v list->(num#clos_exp) list->num->'a) y1 y2
  y3 y4 y5) = v <=> (?(i:int). x6 = closSem_Number i /\ f24 i = v) \/ (?(c:64
  word). x6 = closSem_Word64 c /\ f14 c = v) \/ (?(n:num) (l:closSem_v list).
  x6 = closSem_Block n l /\ f210 n l = v) \/ (?(l2:(8 word) list). x6 =
  closSem_ByteVector l2 /\ f3 l2 = v) \/ (?(b:bool) (n:num). x6 =
  closSem_RefPtr b n /\ f4 b n = v) \/ (?(o':num option) (l:closSem_v list)
  (l0:closSem_v list) (n:num) (e:clos_exp). x6 = closSem_Closure o' l l0 n e
  /\ f5 o' l l0 n e = v) \/ (?(o':num option) (l:closSem_v list)
  (l0:closSem_v list) (l1:(num#clos_exp) list) (n:num). x6 =
  closSem_Recclosure o' l l0 l1 n /\ f6 o' l l0 l1 n = v)) /\ ((match (x5:'a
  closSem_ref) with closSem_ValueArray y1 -> (f23:'a list->'b) y1 |
  closSem_ByteArray y1 -> (f13:(8 word) list->'b) y1 | closSem_Thunk y1 y2 ->
  (f2:thunk_mode->'a->'b) y1 y2) = v18 <=> (?(l3:'a list). x5 =
  closSem_ValueArray l3 /\ f23 l3 = v18) \/ (?(l2:(8 word) list). x5 =
  closSem_ByteArray l2 /\ f13 l2 = v18) \/ (?(t:thunk_mode) (a1:'a). x5 =
  closSem_Thunk t a1 /\ f2 t a1 = v18)) /\ ((match
  (x4:('a,'b)semanticPrimitives_result) with Rval y1 -> (f22:'a->'c) y1 |
  Rerr y1 -> (f12:'b error_result->'c) y1) = (v19:'c) <=> (?(a1:'a). x4 =
  Rval a1 /\ f22 a1 = v19) \/ (?(e1:'b error_result). x4 = Rerr e1 /\ f12 e1
  = v19)) /\ ((match (x3:'a error_result) with Rraise y1 -> f21 y1 | Rabort
  y1 -> (f11:semanticPrimitives_abort->'b) y1) = v18 <=> (?(a1:'a). x3 =
  Rraise a1 /\ f21 a1 = v18) \/ (?(a:semanticPrimitives_abort). x3 = Rabort a
  /\ f11 a = v18)) /\ ((match (x2:eq_result) with Eq_val y1 -> f20 y1 |
  Eq_type_error -> v) = v20 <=> (?(b:bool). x2 = Eq_val b /\ f20 b = v20) \/
  x2 = Eq_type_error /\ v = v20) /\ ((match (x1:app_kind) with Partial_app y1
  -> (f:closSem_v->'a) y1 | Full_app y1 y2 y3 -> (f1:clos_exp->closSem_v
  list->closSem_v list->'a) y1 y2 y3) = v <=> (?(v':closSem_v). x1 =
  Partial_app v' /\ f v' = v) \/ (?(e:clos_exp) (l:closSem_v list)
  (l0:closSem_v list). x1 = Full_app e l l0 /\ f1 e l l0 = v)) /\ ((match
  (x:word_size) with ast_W8 -> (v0:'a) | ast_W64 -> v1) = v <=> x = ast_W8
  /\ v0 = v \/ x = ast_W64 /\ v1 = v)`,
  CHEAT_TAC);;

let do_install_clock = prove
 (`closSem_do_install vs s = (Rval e,s') ==> 0 < closSem_state_clock s
  /\ closSem_state_clock s' = closSem_state_clock s - 1`,
  CHEAT_TAC);;

let do_install_clock_less_eq = prove
 (`closSem_do_install vs s = (res,s') ==> closSem_state_clock s' <=
  closSem_state_clock s`,
  CHEAT_TAC);;

let AppUnit_def = new_definition
  `closSem_AppUnit x = clos_App backend_common_None NONE x [clos_Op
  backend_common_None (clos_BlockOp (clos_Cons 0)) []]`;;

make_size "clos_op";;
make_size "mlstring";;
make_size "tra";;
let exp_alt_size_def,exp_alt_size_ind = define_rec_clauses
  [`closSem_exp_alt_size (clos_Var a0 a1) = 1 + (tra_size a0 + a1)`;
   `closSem_exp_alt_size (clos_If a0 a1 a2 a3) =
    1 + (tra_size a0 + (closSem_exp_alt_size a1 + (closSem_exp_alt_size
        a2 + closSem_exp_alt_size a3)))`;
   `closSem_exp_alt_size (clos_Let a0 a1 a2) =
    1 + (tra_size a0 + (closSem_exp3_alt_size a1 + closSem_exp_alt_size
        a2))`;
   `closSem_exp_alt_size (clos_Raise a0 a1) = 1 + (tra_size a0 +
    closSem_exp_alt_size a1)`;
   `closSem_exp_alt_size (clos_Handle a0 a1 a2) =
    1 + (tra_size a0 + (closSem_exp_alt_size a1 + closSem_exp_alt_size
        a2))`;
   `closSem_exp_alt_size (clos_Tick a0 a1) = 1 + (tra_size a0 +
    closSem_exp_alt_size a1)`;
   `closSem_exp_alt_size (clos_Call a0 a1 a2 a3) =
    1 + (tra_size a0 + (a1 + (a2 + closSem_exp3_alt_size a3)))`;
   `closSem_exp_alt_size (clos_App a0 a1 a2 a3) =
    1 +
    (tra_size a0 + (option_size (\x. x) a1 + (closSem_exp_alt_size a2 +
        closSem_exp3_alt_size a3)))`;
   `closSem_exp_alt_size (clos_Fn a0 a1 a2 a3 a4) =
    1 +
    (mlstring_size a0 +
     (option_size (\x. x) a1 +
      (option_size (list_size (\x. x)) a2 + (a3 + closSem_exp_alt_size
          a4))))`;
   `closSem_exp_alt_size (clos_Letrec a0 a1 a2 a3 a4) =
    1 +
    (list_size mlstring_size a0 +
     (option_size (\x. x) a1 +
      (option_size (list_size (\x. x)) a2 + (closSem_exp1_alt_size a3 +
          closSem_exp_alt_size a4))))`;
   `closSem_exp_alt_size (clos_Op a0 a1 a2) =
      1 + (tra_size a0 + (clos_op_size a1 + closSem_exp3_alt_size a2))
          + (if a1 = clos_ThunkOp ForceThunk then 100 else 0)`;
   `closSem_exp1_alt_size [] = 0`;
   `closSem_exp1_alt_size (CONS a0 a1) = 1 + (closSem_exp2_alt_size a0 +
    closSem_exp1_alt_size a1)`;
   `closSem_exp2_alt_size (a0,a1) = 1 + (a0 + closSem_exp_alt_size a1)`;
   `closSem_exp3_alt_size [] = 0`;
   `closSem_exp3_alt_size (CONS a0 a1) = 1 + (closSem_exp_alt_size a0 +
    closSem_exp3_alt_size a1)`];;
add_simp exp_alt_size_def;;

(* [local] *)
let exp3_alt_size = prove
 (`closSem_exp3_alt_size xs = list_size closSem_exp_alt_size xs`,
  CHEAT_TAC);;
add_simp exp3_alt_size;;

let closSem_fix_clock_IMP =
  try prove
   (`!s x res s1. closSem_fix_clock s x = (res,s1)
                  ==> closSem_state_clock s1 <= closSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; closSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "closSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "closSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nclosSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl closSem_fix_clock_IMP <> `T` then
  cake_term_facts := closSem_fix_clock_IMP :: (!cake_term_facts);;

(* the clauses in two quotations: a0 is tra, mlstring, (mlstring list) and
   exp; a1 is num, exp, (exp list), (_)list, (num option) and op; a2 is exp,
   num, (num list option), (exp list) and (_)list; a3 is exp, (exp list),
   (_)list, num and ((num # exp) list), which one quotation cannot typecheck
   *)
let closSem_evaluate_def,closSem_evaluate_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(closSem_evaluate ([],(env:closSem_v list),(s:('c,'ffi)closSem_state)) =
    (Rval [],s)) /\
    (closSem_evaluate (CONS x (CONS y xs),env,s) =
         match closSem_fix_clock s (closSem_evaluate ([x],env,s)) with
             (Rval v1,s1) ->
             (match closSem_evaluate (CONS y xs,env,s1) with (Rval vs,s2)
                 -> (Rval (CONS (HD v1) vs),s2)
              | res -> res)
         | res -> res) /\
    (closSem_evaluate ([clos_Var _ n],env,s) =
         if n < LENGTH env then (Rval [EL n env],s) else (Rerr (Rabort
             Rtype_error),s)) /\
    (closSem_evaluate ([clos_If _ x1 x2 x3],env,s) =
         match closSem_fix_clock s (closSem_evaluate ([x1],env,s)) with
             (Rval vs,s1) ->
              if closSem_Boolv T = HD vs then closSem_evaluate
                  ([x2],env,s1) else if closSem_Boolv F = HD vs then
                  closSem_evaluate ([x3],env,s1) else (Rerr (Rabort
                  Rtype_error),s1)
         | res -> res) /\
    (closSem_evaluate ([clos_Let _ xs x2],env,s) =
         match closSem_fix_clock s (closSem_evaluate (xs,env,s)) with (Rval
             vs,s1) -> closSem_evaluate ([x2],APPEND vs env,s1)
         | res -> res) /\
    (closSem_evaluate ([clos_Raise _ x1],env,s) =
         match closSem_evaluate ([x1],env,s) with (Rval vs,s) -> (Rerr
             (Rraise (HD vs)),s)
         | res -> res) /\
    (closSem_evaluate ([clos_Handle _ x1 x2],env,s1) =
         match closSem_fix_clock s1 (closSem_evaluate ([x1],env,s1)) with
             (Rerr (Rraise v),s) -> closSem_evaluate ([x2],CONS v env,s)
         | res -> res) /\
    (closSem_evaluate ([clos_Op _ op xs],env,s) =
         match closSem_fix_clock s (closSem_evaluate (xs,env,s)) with (Rval
             vs,s) ->
           (if op = clos_Install then
           (match closSem_do_install (REVERSE vs) s with (Rval es,s) ->
                (match closSem_evaluate (es,[],s) with (Rval vs,s) -> (Rval
                    [LAST vs],s)
                 | res -> res)
            | (Rerr err,s) -> (Rerr err,s))
           else if op = clos_ThunkOp ForceThunk then
             (match closSem_dest_thunk vs (closSem_state_refs s) with
                 closSem_BadRef -> (Rerr (Rabort Rtype_error),s)
              | closSem_NotThunk -> (Rerr (Rabort Rtype_error),s)
              | closSem_IsThunk Evaluated v -> (Rval [v],s)
              | closSem_IsThunk NotEvaluated f ->
                 (match closSem_evaluate ([closSem_AppUnit (clos_Var
                     backend_common_None 0)],[f],s) with (Rval vs2,s) ->
                     (match closSem_update_thunk vs (closSem_state_refs s)
                         vs2 with NONE -> (Rerr (Rabort Rtype_error),s)
                      | SOME refs -> (Rval vs2,closSem_state_refs_fupd (K
                          refs) s))
                  | (Rerr e,s) -> (Rerr e,s)))
           else (match closSem_do_app op (REVERSE vs) s with Rerr err ->
               (Rerr err,s)
            | Rval (v,s) -> (Rval [v],s)))
         | res -> res) /\
    (closSem_evaluate ([clos_Fn _ loc vsopt num_args exp],env,s) =
         if num_args <= closSem_state_max_app s /\ ~(num_args = 0) then
           match vsopt with NONE -> (Rval [closSem_Closure loc [] env
               num_args exp],s)
             | SOME vs ->
               (match lookup_vars vs env with NONE -> (Rerr (Rabort
                   Rtype_error),s)
                  | SOME env' -> (Rval [closSem_Closure loc [] env'
                      num_args exp],s))
         else (Rerr (Rabort Rtype_error),s)) /\
    (closSem_evaluate ([clos_Letrec _ loc namesopt fns exp],env,s) =
         if ALL (\(num_args,e). num_args <= closSem_state_max_app s
             /\ ~(num_args = 0)) fns then
           let
             build_rc = (\e. list_of_seq (closSem_Recclosure loc [] e fns)
                 (LENGTH fns)) in
           let
             envdelta =
               (match namesopt with NONE -> SOME (build_rc env)
               | SOME names -> OPTION_MAP build_rc (lookup_vars names env))
                   in
             match envdelta with
                 NONE -> (Rerr (Rabort Rtype_error),s)
               | SOME ed -> closSem_evaluate ([exp],APPEND ed env,s)
         else (Rerr (Rabort Rtype_error),s)) /\
    (closSem_evaluate ([clos_App _ loc_opt x1 args],env,s) =
         if LENGTH args > 0 then
           (match closSem_fix_clock s (closSem_evaluate (args,env,s)) with
               (Rval y2,s1) ->
              (match closSem_fix_clock s1 (closSem_evaluate ([x1],env,s1))
                  with (Rval y1,s2) -> evaluate_app loc_opt (HD y1) y2 s2
               | res -> res)
            | res -> res)
         else (Rerr (Rabort Rtype_error),s)) /\
    (closSem_evaluate ([clos_Tick _ x],env,s) =
         if closSem_state_clock s = 0 then (Rerr (Rabort
             Rtimeout_error),s) else closSem_evaluate
             ([x],env,closSem_dec_clock 1 s)) /\
    (closSem_evaluate ([clos_Call _ ticks dest xs],env,s1) =
         match closSem_fix_clock s1 (closSem_evaluate (xs,env,s1)) with
             (Rval vs,s) ->
             (match closSem_find_code dest vs (closSem_state_code s) with
                 NONE -> (Rerr (Rabort Rtype_error),s)
              | SOME (args,exp) ->
                  if (closSem_state_clock s < ticks + 1) then (Rerr (Rabort
                      Rtimeout_error),closSem_state_clock_fupd (K 0) s) else
                      closSem_evaluate ([exp],args,closSem_dec_clock (ticks +
                      1) s))
         | res -> res)`;
   `(evaluate_app loc_opt f [] (s:('c,'ffi)closSem_state) = (Rval [f],s)) /\
    (evaluate_app loc_opt f args (s:('c,'ffi)closSem_state) =
         match dest_closure (closSem_state_max_app s) loc_opt f args with
             NONE -> (Rerr (Rabort Rtype_error),s)
         | SOME (Partial_app v) ->
             if closSem_state_clock s < LENGTH args then (Rerr (Rabort
                 Rtimeout_error),closSem_state_clock_fupd (K 0) s)
             else (Rval [v],closSem_dec_clock (LENGTH args) s)
         | SOME (Full_app exp env rest_args) ->
             (if closSem_state_clock s < (LENGTH args - LENGTH rest_args)
                 then (Rerr (Rabort Rtimeout_error),closSem_state_clock_fupd (K
                 0) s)
             else match closSem_fix_clock (closSem_dec_clock (LENGTH args -
                 LENGTH rest_args) s)
                        (closSem_evaluate ([exp],env,closSem_dec_clock
                            (LENGTH args - LENGTH rest_args) s)) with (Rval
                            [v],s1) ->
                   evaluate_app loc_opt v rest_args s1
               | res -> res))`];;

let evaluate_app_NIL =
  SIMP_CONV [closSem_evaluate_def] `evaluate_app loc v [] s`;;
add_simp evaluate_app_NIL;;

(* We prove that the clock never increases. *)

let do_app_const = prove
 (`(closSem_do_app op args s1 = Rval (res,s2)) ==>
    (closSem_state_clock s2 = closSem_state_clock s1) /\
    (closSem_state_max_app s2 = closSem_state_max_app s1) /\
    (closSem_state_code s2 = closSem_state_code s1) /\
    (closSem_state_compile_oracle s2 = closSem_state_compile_oracle s1) /\
    (closSem_state_compile s2 = closSem_state_compile s1)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_clock_help = prove
 (`(!tup vs (s2:('c,'ffi)closSem_state).
       (closSem_evaluate tup = (vs,s2)) ==> closSem_state_clock s2 <=
         closSem_state_clock (SND (SND tup))) /\
     (!loc_opt f args (s1:('c,'ffi)closSem_state) vs s2.
       (evaluate_app loc_opt f args s1 = (vs,s2)) ==> closSem_state_clock
         s2 <= closSem_state_clock s1)`,
  CHEAT_TAC);;

(* evaluate_clock *)
let closSem_evaluate_clock = prove
 (`(!xs env s1 vs s2.
        (closSem_evaluate (xs,env,s1) = (vs,s2)) ==> closSem_state_clock s2
          <= closSem_state_clock s1) /\
      (!loc_opt f args s1 vs s2.
        (evaluate_app loc_opt f args s1 = (vs,s2)) ==> closSem_state_clock
          s2 <= closSem_state_clock s1)`,
  CHEAT_TAC);;

(* fix_clock_evaluate *)
let closSem_fix_clock_evaluate = prove
 (`closSem_fix_clock s (closSem_evaluate (xs,env,s)) = closSem_evaluate
  (xs,env,s)`,
  CHEAT_TAC);;

(* Finally, we remove fix_clock from the induction and definition theorems. *)

(* [compute,allow_rebind] *)
let closSem_evaluate_def =
  REWRITE_RULE [closSem_fix_clock_evaluate] closSem_evaluate_def;;

(* [allow_rebind] *)
let closSem_evaluate_ind =
  REWRITE_RULE [closSem_fix_clock_evaluate] closSem_evaluate_ind;;

(* observational semantics *)

let initial_state_def = new_definition
  `closSem_initial_state ffi ma code co cc k = mk_closSem_state [] FEMPTY
  ffi k cc co code ma`;;

let semantics_def = new_definition
  `closSem_semantics ffi ma code co cc es =
     let st = closSem_initial_state ffi ma code co cc in
       if ?k. FST (closSem_evaluate (es,[],st k)) = Rerr (Rabort
         Rtype_error) then ffi_Fail
       else match some (\res.
         ?k r s outcome.
           closSem_evaluate (es,[],st k) = (r,s) /\
           (match r with Rerr (Rabort Rtimeout_error) -> F
            | Rerr (Rabort (Rffi_error e)) -> outcome = ffi_FFI_outcome e
            | _ -> outcome = ffi_Success) /\
           res = ffi_Terminate outcome (ffi_state_io_events
             (closSem_state_ffi s))) with SOME res -> res
        | NONE ->
          ffi_Diverge
            (build_lprefix_lub
              (IMAGE (\k. fromList (ffi_state_io_events (closSem_state_ffi
                 (SND (closSem_evaluate (es,[],st k)))))) UNIV))`;;

(* and the interface *)
let _ = unhide_overloads ();;
