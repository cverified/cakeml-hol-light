(* ======================================================== *)
(*  dataSem: ported from HOL4's
    compiler/backend/semantics/dataSemScript.sml
    A definition theory, with 73 definitions, 5 datatypes and 16
    theorems.  Needed by 11 files of the port.  *)
(* ======================================================== *)

(*
  The formal semantics of dataLang
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/dataLang.ml";;
needs "compiler/backend/data_live.ml";;
needs "compiler/backend/data_simp.ml";;
needs "compiler/backend/data_space.ml";;
needs "compiler/backend/data_to_word.ml";;
(* TODO: immoral, semantics shouldn't depend on compiler *)
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/bvlSem.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "compiler/backend/word_depth.ml";;
needs "lib/balanced_map.ml";;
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
let _ = cake_theory "dataSem"
  ["backendProps"; "bvlSem"; "dataLang"; "data_live"; "data_simp";
   "data_space"; "data_to_word"];;

let dataSem_v_INDUCT,dataSem_v_RECURSION = define_datatype
  "dataSem_v =
     dataSem_Number int
     // integer
   | dataSem_Word64 word64
     // 64-bit word
   | dataSem_Block num num (dataSem_v list)
     // cons block: timestamp, tag and payload
   | dataSem_CodePtr num
     // code pointer
   | dataSem_RefPtr bool num
     // pointer to ref cell
  ";;

let dataSem_Boolv_def = new_definition
  `dataSem_Boolv b = dataSem_Block 0 (bool_to_tag b) []`;;

let dataSem_Unit_def = new_definition
  `dataSem_Unit = dataSem_Block 0 (tuple_tag) []`;;

(* Stack frame with:
   -  A stack frame size `ss` (NONE when unbounded)
   -  The local environment `env`
   -  Possibly a `handler`

  *)
let dataSem_stack_INDUCT,dataSem_stack_RECURSION = define_datatype
  "dataSem_stack =
     // Env  ss           env
     dataSem_Env (num option) (dataSem_v spt)
     // Exc  ss           env        handler
   | dataSem_Exc (num option) (dataSem_v spt) num";;

let limits_FIELDS = define_record "limits"
  ["heap_limit","num";
   (* number of words in the heap *)
   "length_limit","num";
   (* length field in a Block *)
   "stack_limit","num";
   (* max stack size *)
   "arch_64_bit","bool";
   (* the arch is either 64-bit or 32-bit *)
   "has_fp_ops","bool";
   (* the arch supports float ops *)
   "has_fp_tops","bool"
   (* the arch supports float ops *)
  ];;

let dataSem_state_FIELDS = define_record "dataSem_state"
  ["locals","dataSem_v spt";
   "locals_size","num option";
   (* size of locals when pushed to stack, NONE if unbounded *)
   "stack","dataSem_stack list";
   "stack_max","num option";
   (* largest stack seen so far, NONE if unbounded *)
   "stack_frame_sizes","num spt";
   (* stack frame sizes, unbounded if unmapped *)
   "global","num option";
   "handler","num";
   "refs","(dataSem_v bvlSem_ref) spt";
   "compile","'c->(num#num#data_prog) list->(word8 list#word64 list#'c) \
   option";
   "clock","num";
   "code","(num#data_prog) spt";
   "ffi","'ffi ffi_state";
   "space","num";
   "tstamps","num option";
   "limits","limits";
   "safe_for_space","bool";
   "peak_heap_length","num";
   "compile_oracle","num->'c#(num#num#data_prog) list"];;

(* HOL4 dataSemScript.sml:76-77: the ML values that the definitions below
   antiquote *)

let arch_size_def = new_definition
  `arch_size lims = if limits_arch_64_bit lims then 64 else 32:num`;;

let check_res_def = new_definition
  `check_res r (n,refs,seen) =
     if sptree__size refs <= sptree__size r then (n,refs,seen) else
       (n,r,seen)`;;

let check_res_IMP = prove
 (`!y. (n,r,s) = check_res t y ==> sptree__size r <= sptree__size t`,
  CHEAT_TAC);;

let small_num_def = new_definition
  `small_num arch64 (i:int) =
     if arch64 then --(&(2 EXP 61)) <= i /\ i < (&(2 EXP 61))
               else --(&(2 EXP 29)) <= i /\ i < (&(2 EXP 29))`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let bignum_digits_def,bignum_digits_ind = define_wf
  `MEASURE (\(x0,x1). (\n. n) x1)`
  `bignum_digits arch64 n =
     if n = 0 then 0 else let d = (if arch64 then 64 else 32) in
         1 + bignum_digits arch64 (n DIV 2 EXP d)`;;

let bignum_size_def = new_definition
  `bignum_size arch64 i =
     1 + bignum_digits arch64 (num_of_int (abs i))`;;

(* the clauses in three quotations: vs is (_)list and (v list), which one
   quotation cannot typecheck *)
let size_of_def,size_of_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(size_of lims [] refs seen = (0,refs,seen)) /\
    (size_of lims (CONS x (CONS y ys)) refs seen =
        let (n1,refs1,seen1) = check_res refs (size_of lims (CONS y ys)
            refs seen) in
        let (n2,refs2,seen2) = size_of lims [x] refs1 seen1 in
          (n1 + n2,refs2,seen2)) /\
    (size_of lims [dataSem_Word64 _] refs seen = (3,refs,seen)) /\
    (size_of lims [dataSem_Number i] refs seen =
        ((if small_num (limits_arch_64_bit lims) i then 0 else
            bignum_size (limits_arch_64_bit lims) i),refs,seen)) /\
    (size_of lims [dataSem_CodePtr _] refs seen = (0,refs,seen)) /\
    (size_of lims [dataSem_RefPtr _ r] refs seen =
         match sptree_lookup r refs with NONE -> (0,refs,seen)
         | SOME (bvlSem_ByteArray _ bs) -> (LENGTH bs DIV (arch_size lims
             DIV 8) + 2,sptree_delete r refs,seen)
         | SOME (bvlSem_ValueArray vs) -> let (n,refs,seen) = size_of lims
             vs (sptree_delete r refs) seen in
                              (n + LENGTH vs + 1,refs,seen)
         | SOME (bvlSem_Thunk _ v) -> let (n,refs,seen) = size_of lims [v]
             (sptree_delete r refs) seen in
                              (n + 2,refs,seen)
         | SOME (bvlSem_MutBlock tg fin ls c rs) ->
             let (n,refs,seen) = size_of lims (APPEND (APPEND ls [c]) rs)
                 (sptree_delete r refs) seen in
               (n + LENGTH ls + LENGTH rs + 2,refs,seen))`;
   `(size_of lims [dataSem_Block ts tag []]) refs seen = (0,refs,seen)`;
   `size_of lims [dataSem_Block ts tag vs] refs seen =
         if IS_SOME (sptree_lookup ts seen) then (0,refs,seen) else let
             (n,refs,seen) = size_of lims vs refs (sptree_insert ts one seen)
             in
             (n + LENGTH vs + 1,refs,seen)`];;

(* [local] *)
let check_res_size_of = prove
 (`check_res refs (size_of lims vs refs seen) = size_of lims vs refs seen`,
  CHEAT_TAC);;

(* [allow_rebind,compute] *)
let dataSem_size_of_def = REWRITE_RULE [check_res_size_of] size_of_def;;
(* [allow_rebind] *)
let size_of_ind = REWRITE_RULE [check_res_size_of] size_of_ind;;

let extract_stack_def = define_cases
  `(extract_stack (dataSem_Env _ env) = sptree_toList env) /\
   (extract_stack (dataSem_Exc _ env _) = sptree_toList env)`;;

let global_to_vs_def = define_cases
  `(global_to_vs NONE = []) /\
   (global_to_vs (SOME n) = [dataSem_RefPtr T n])`;;

let stack_to_vs_def = new_definition
  `stack_to_vs (s:('c,'ffi)dataSem_state) = APPEND (APPEND (sptree_toList
  (dataSem_state_locals s)) (FLAT (MAP extract_stack (dataSem_state_stack
  s)))) (global_to_vs (dataSem_state_global s))`;;

(* Measures the amount of space everything in a dataLang "heap" would need
   to fit in wordLang memory (over-approximation) *)
let size_of_heap_def = new_definition
  `size_of_heap (s:('c,'ffi)dataSem_state) =
     let (n,_,_) = size_of (dataSem_state_limits s) (stack_to_vs
       ((s:('c,'ffi)dataSem_state))) (dataSem_state_refs
       ((s:('c,'ffi)dataSem_state))) LN in
       n`;;

let no_thunks_in_refs_def = new_definition
  `no_thunks_in_refs refs <=> (!k e v. ~(sptree_lookup k refs = SOME
  (bvlSem_Thunk e v)))`;;

(* HOL4 dataSemScript.sml:189-192: the overload add_space_safe, which the
   port expands *)

(* HOL4 dataSemScript.sml:194-195: the overload heap_peak, which the port
   expands *)

let add_space_def = new_definition
  `add_space (s:('c,'ffi)dataSem_state) k = dataSem_state_peak_heap_length_fupd
  (K ((\k s. MAX (dataSem_state_peak_heap_length s) (size_of_heap s + k)) k s))
  (dataSem_state_safe_for_space_fupd (K ((\k s.
            dataSem_state_safe_for_space s /\
            no_thunks_in_refs (dataSem_state_refs s) /\ size_of_heap s + k
              <= limits_heap_limit (dataSem_state_limits s)) k s))
              (dataSem_state_space_fupd (K k)
     s))`;;

(* Args-aware variant: cost reflects op_args + non-arg locals as the
   GC-root set, matching wordSem's view at the op's inner Alloc.
   stack_to_vs already covers s.locals (which, when the dataLang
   evaluator hands the state to do_app, is the NARROW cut without args). *)
let size_of_heap_args_def = new_definition
  `size_of_heap_args op_args (s:('c,'ffi)dataSem_state) =
     let (n,_,_) = size_of (dataSem_state_limits s) (APPEND op_args
       (stack_to_vs ((s:('c,'ffi)dataSem_state)))) (dataSem_state_refs
       ((s:('c,'ffi)dataSem_state))) LN in
       n`;;

(* HOL4 dataSemScript.sml:214-216: the overload add_space_safe_args, which
   the port expands *)

(* HOL4 dataSemScript.sml:218-219: the overload heap_peak_args, which the
   port expands *)

let consume_space_def = new_definition
  `consume_space k (s:('c,'ffi)dataSem_state) =
     if dataSem_state_space s < k then NONE else SOME
       (dataSem_state_space_fupd (K (dataSem_state_space s - k)) s)`;;

(* Determines which operations are safe for space *)
let allowed_op_def = new_definition
  `allowed_op op _ = (~(op = clos_Install) /\ (!t i. ~(op = clos_MemOp
  (clos_MutCons t i))))`;;

make_size "dataSem_v";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let dataSem_v_to_list_def,dataSem_v_to_list_ind = define_wf
  `MEASURE (\x0. dataSem_v_size x0)`
  `dataSem_v_to_list x1 =
     match x1 with
       dataSem_Block ts tag [] ->
        if tag = nil_tag then SOME [] else NONE
     | dataSem_Block ts tag [h; bt] ->
        if tag = cons_tag then
          (match dataSem_v_to_list bt with SOME t -> SOME (CONS h t)
           | _ -> NONE)
        else NONE
     | _ -> NONE`;;

(* HOL4 dataSemScript.sml:243-247: the overload bignum_limit, which the port
   expands *)

(* Gives an upper bound to the memory consuption of an operation *)
let space_consumed_def = new_definition
  `space_consumed s x2 x3 =
     match (s,x2,x3) with
       ((s:('c,'ffi)dataSem_state),clos_BlockOp (clos_ConsExtend tag),CONS
         (dataSem_Block _ _ xs') (CONS (dataSem_Number lower) (CONS
         (dataSem_Number len) (CONS (dataSem_Number tot) xs)))) ->
      LENGTH (APPEND xs (TAKE (num_of_int len) (DROP (num_of_int lower)
        xs'))) + 1
     | (s,clos_MemOp clos_RefArray,[dataSem_Number len; _]) -> num_of_int
       len + 1
     | (s,clos_MemOp (clos_RefByte _),[dataSem_Number len; _]) -> num_of_int
       len DIV (arch_size (dataSem_state_limits s) DIV 8) + 2
     | (s,clos_BlockOp (clos_FromList n),[dataSem_Number len; lv]) ->
       num_of_int len + 1
     | (s,clos_IntOp clos_Add,[dataSem_Number i1; dataSem_Number i2]) ->
       if small_num (limits_arch_64_bit (dataSem_state_limits s)) i1 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) i2 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) (i1 + i2)
            then 0 else (\i1 i2 s.
         let il = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i1 in
         let jl = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i2 in
           2 * il + 2 * jl) i1 i2 s
     | (s,clos_IntOp clos_Sub,[dataSem_Number i1; dataSem_Number i2]) ->
       if small_num (limits_arch_64_bit (dataSem_state_limits s)) i1 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) i2 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) (i1 - i2)
            then 0 else (\i1 i2 s.
         let il = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i1 in
         let jl = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i2 in
           2 * il + 2 * jl) i1 i2 s
     | (s,clos_IntOp clos_Mult,[dataSem_Number i1; dataSem_Number i2]) ->
       if small_num (limits_arch_64_bit (dataSem_state_limits s)) i1 /\ (&0)
         <= i1 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) i2 /\ (&0)
            <= i2 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) (i1 * i2)
            then 0 else (\i1 i2 s.
         let il = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i1 in
         let jl = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i2 in
           2 * il + 2 * jl) i1 i2 s
     | (s,clos_IntOp clos_Div,[dataSem_Number i1; dataSem_Number i2]) ->
       if small_num (limits_arch_64_bit (dataSem_state_limits s)) i1 /\ (&0)
         <= i1 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) i2 /\ (&0)
            <= i2 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) (i1 / i2)
            then 0 else (\i1 i2 s.
         let il = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i1 in
         let jl = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i2 in
           2 * il + 2 * jl) i1 i2 s
     | (s,clos_IntOp clos_Mod,[dataSem_Number i1; dataSem_Number i2]) ->
       if small_num (limits_arch_64_bit (dataSem_state_limits s)) i1 /\ (&0)
         <= i1 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) i2 /\ (&0)
            <= i2 /\
          small_num (limits_arch_64_bit (dataSem_state_limits s)) (i1 % i2)
            then 0 else (\i1 i2 s.
         let il = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i1 in
         let jl = bignum_size (limits_arch_64_bit (dataSem_state_limits s))
           i2 in
           2 * il + 2 * jl) i1 i2 s
     | (s,clos_BlockOp clos_ListAppend,[lv1; lv2]) ->
      (match dataSem_v_to_list lv1 with
       SOME l -> SUC (LENGTH l) * 3
      | NONE -> 0)
     | (s,(op:clos_op),(vs:dataSem_v list)) -> (0:num)`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let vb_size_def,vb_size_ind = define_wf
  `MEASURE (\x0. dataSem_v_size x0)`
  `vb_size x1' =
     match x1' with
       dataSem_Block ts t ls -> 1 + t + SUM (MAP vb_size ls) + LENGTH ls
     | _ -> 1`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
(* the clauses of the source overlap -- the second one says 0 of
   every value, the Block of the first one among them -- and HOL4
   takes the first that matches, so the port writes them as a
   match, which takes the first arm (see ml/lib/define.ml, "A
   definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
let vs_depth_def,vs_depth_ind = define_wf
  `MEASURE (sum_measure (\x0. dataSem_v_size x0) (\x0. dataSem_v_size1 x0))`
  `(vs_depth x1 =
      match x1 with
        dataSem_Block ts t ls -> vs_depth_list ls
      | _ -> 0) /\
   (vs_depth_list [] = 0) /\
   (vs_depth_list (CONS x xs) = MAX (1 + vs_depth x) (vs_depth_list xs))`;;

let eq_code_stack_max_def = new_definition
  `eq_code_stack_max n tsz =
   OPTION_MAP ((*) n)
     (OPTION_MAP2 MAX
       (sptree_lookup Equal_location tsz)
       (OPTION_MAP2 MAX
         (sptree_lookup Equal1_location tsz)
         (sptree_lookup Compare1_location tsz)))`;;

let stack_consumed_def = new_definition
  `stack_consumed sfs lims p vs =
     match (p,vs) with
       (clos_MemOp (clos_CopyByte _),vs) ->
       OPTION_MAP2 MAX
        (sptree_lookup ByteCopy_location sfs)
        (OPTION_MAP2 MAX
           (sptree_lookup ByteCopyAdd_location sfs)
           (sptree_lookup ByteCopySub_location sfs))
     | (clos_MemOp (clos_RefByte _),vs) ->
       OPTION_MAP2 MAX
        (sptree_lookup RefByte_location sfs)
        (sptree_lookup Replicate_location sfs)
     | (clos_MemOp (clos_RefArray),vs) ->
       OPTION_MAP2 MAX
        (sptree_lookup RefArray_location sfs)
        (sptree_lookup Replicate_location sfs)
     | (clos_MemOp clos_XorByte,vs) ->
       sptree_lookup XorLoop_location sfs
     | (clos_MemOp (clos_StringCmp b cmp),vs) ->
       sptree_lookup StringCmpLoop_location sfs
     | (clos_BlockOp (clos_ConsExtend _),vs) ->
       sptree_lookup MemCopy_location sfs
     // MemCopy looks not always necessary. Could be refined for more precise bounds.
     | (clos_BlockOp (clos_FromList _),vs) ->
       OPTION_MAP2 MAX
        (sptree_lookup FromList_location sfs)
        (sptree_lookup FromList1_location sfs)
     | (clos_BlockOp clos_ListAppend,vs) ->
       OPTION_MAP2 MAX
        (sptree_lookup Append_location sfs)
        (OPTION_MAP2 MAX
          (sptree_lookup AppendLenLoop_location sfs)
          (sptree_lookup AppendMainLoop_location sfs))
     | (clos_IntOp clos_Div,[dataSem_Number n1; dataSem_Number n2]) ->
       if small_num (limits_arch_64_bit lims) n1 /\ (&0) <= n1 /\
          small_num (limits_arch_64_bit lims) n2 /\ (&0) <= n2 /\
          small_num (limits_arch_64_bit lims) (n1 / n2) then
         OPTION_MAP2 MAX
           (sptree_lookup LongDiv_location sfs)
           (sptree_lookup LongDiv1_location sfs)
       else OPTION_MAP2 MAX (sptree_lookup Div_location sfs)
           (max_depth sfs AnyArith_call_tree)
     | (clos_IntOp clos_Mod,[dataSem_Number n1; dataSem_Number n2]) ->
       if small_num (limits_arch_64_bit lims) n1 /\ (&0) <= n1 /\
          small_num (limits_arch_64_bit lims) n2 /\ (&0) <= n2 /\
          small_num (limits_arch_64_bit lims) (n1 % n2) then
         OPTION_MAP2 MAX
           (sptree_lookup LongDiv_location sfs)
           (sptree_lookup LongDiv1_location sfs)
       else OPTION_MAP2 MAX (sptree_lookup Mod_location sfs)
           (max_depth sfs AnyArith_call_tree)
     | (clos_IntOp clos_Mult,[dataSem_Number n1; dataSem_Number n2]) ->
       if small_num (limits_arch_64_bit lims) n1 /\ (&0) <= n1 /\
          small_num (limits_arch_64_bit lims) n2 /\ (&0) <= n2 /\
          small_num (limits_arch_64_bit lims) (n1 * n2) then SOME 0 else
            OPTION_MAP2 MAX (sptree_lookup Mul_location sfs)
           (max_depth sfs AnyArith_call_tree)
     | (clos_BlockOp clos_Equal,[v1; v2]) ->
      (eq_code_stack_max (MIN (vs_depth v1 + 1) (vs_depth v2 + 1)) sfs)
     | (clos_IntOp clos_Sub,[dataSem_Number n1; dataSem_Number n2]) ->
       if small_num (limits_arch_64_bit lims) n1 /\
          small_num (limits_arch_64_bit lims) n2 /\
          small_num (limits_arch_64_bit lims) (n1 - n2) then SOME 0 else
            OPTION_MAP2 MAX (sptree_lookup Sub_location sfs)
           (max_depth sfs AnyArith_call_tree)
     | (clos_IntOp clos_Add,[dataSem_Number n1; dataSem_Number n2]) ->
       if small_num (limits_arch_64_bit lims) n1 /\
          small_num (limits_arch_64_bit lims) n2 /\
          small_num (limits_arch_64_bit lims) (n1 + n2) then SOME 0 else
            OPTION_MAP2 MAX (sptree_lookup Add_location sfs)
           (max_depth sfs AnyArith_call_tree)
     | (clos_IntOp clos_LessEq,vs) ->
       // This is a conservative estimate --- no calls happen for smallnums
       OPTION_MAP2 MAX
        (sptree_lookup Compare_location sfs)
        (sptree_lookup Compare1_location sfs)
     | (clos_IntOp clos_Less,vs) ->
       // This is a conservative estimate --- no calls happen for smallnums
       OPTION_MAP2 MAX
        (sptree_lookup Compare_location sfs)
        (sptree_lookup Compare1_location sfs)
     // TODO: add more clauses as the need arises
     | (p,vs) ->
        if allowed_op p (LENGTH vs) then SOME 0 else NONE`;;

(* HOL4 dataSemScript.sml:405-412: the overload do_space_safe, which the
   port expands *)

(* HOL4 dataSemScript.sml:414-417: the overload do_space_peak, which the
   port expands *)

let do_space_def = new_definition
  `do_space op vs (s:('c,'ffi)dataSem_state) =
     if op_space_reset op then SOME (dataSem_state_peak_heap_length_fupd (K
       ((\op vs s. if op_space_reset op then (\k op_args s. MAX
       (dataSem_state_peak_heap_length s) (size_of_heap_args op_args s + k))
       (space_consumed s op vs) vs s
               else dataSem_state_peak_heap_length s) op vs s))
                 (dataSem_state_safe_for_space_fupd (K ((\op vs s. if
                 op_space_reset op then
                    dataSem_state_safe_for_space s /\
                    no_thunks_in_refs (dataSem_state_refs s) /\
                        size_of_heap_args vs s + space_consumed s op vs <=
                          limits_heap_limit (dataSem_state_limits s)
               else dataSem_state_safe_for_space s) op vs s))
                 (dataSem_state_space_fupd (K 0) s)))
     else if op_space_req op (LENGTH vs) = 0 then SOME s
          else consume_space (op_space_req op (LENGTH vs)) s`;;

let size_of_stack_frame_def = define_cases
  `(size_of_stack_frame (dataSem_Env n _) = n) /\
   (size_of_stack_frame (dataSem_Exc n _ _) = OPTION_MAP ((+) 3) n)`;;

let size_of_stack_def = new_definition
  `size_of_stack = FOLDR (OPTION_MAP2 (+) o size_of_stack_frame) (SOME 1)`;;

let do_stack_def = new_definition
  `do_stack op vs (s:('c,'ffi)dataSem_state) =
   let new_stack = OPTION_MAP2 (+) (stack_consumed
     (dataSem_state_stack_frame_sizes s) (dataSem_state_limits s) op vs)
                       (OPTION_MAP2 (+) (size_of_stack (dataSem_state_stack
                         s)) (dataSem_state_locals_size s)) in
                         dataSem_state_stack_max_fupd (K (OPTION_MAP2 MAX
                         (dataSem_state_stack_max s) new_stack))
                         (dataSem_state_safe_for_space_fupd (K (
                              dataSem_state_safe_for_space s /\ the F
                                (OPTION_MAP ((>) (limits_stack_limit
                                (dataSem_state_limits s))) new_stack)))
     s)`;;

let dataSem_v_to_bytes_def = new_definition
  `dataSem_v_to_bytes lv = some (\(ns:word8 list).
                     dataSem_v_to_list lv = SOME (MAP (dataSem_Number o
                       (&) o w2n) ns))`;;

let dataSem_v_to_words_def = new_definition
  `dataSem_v_to_words lv = some (\ns. dataSem_v_to_list lv = SOME (MAP
  dataSem_Word64 ns))`;;

(* TODO: move this stuff *)
let dataSem_isClos_def = new_definition
  `dataSem_isClos t1 l1 = (((t1 = closure_tag) \/ (t1 = partial_app_tag))
  /\ ~(l1 = []))`;;

make_size "bvlSem_ref";;
make_size "spt";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
(* the clauses of the source overlap -- a later one says
   Eq_type_error of a pair that an earlier one has already given a
   value -- and HOL4 takes the first that matches, so the port
   writes them as a match, which takes the first arm (see
   ml/lib/define.ml, "A definition whose clauses overlap").  As a
   list of clauses they would be inconsistent. *)
let dataSem_do_eq_def,dataSem_do_eq_ind = define_wf
  `MEASURE (sum_measure  (\(x0,x1,x2).       spt_size (bvlSem_ref_size (\x.
  0)) x0 +       dataSem_v_size x1 +       dataSem_v_size x2) (\(x0,x1,x2).
    spt_size (bvlSem_ref_size (\x. 0)) x0 +      dataSem_v_size1 x1 +
  dataSem_v_size1 x2))`
  `(dataSem_do_eq refs x2 x3 =
      match (x2,x3) with
        (dataSem_CodePtr _,_) -> Eq_type_error
      | (_,dataSem_CodePtr _) -> Eq_type_error
      | (dataSem_Number n1,dataSem_Number n2) -> (Eq_val (n1 = n2))
      | (dataSem_Number _,_) -> Eq_type_error
      | (_,dataSem_Number _) -> Eq_type_error
      | (dataSem_Word64 w1,dataSem_Word64 w2) -> (Eq_val (w1 = w2))
      | (dataSem_Word64 _,_) -> Eq_type_error
      | (_,dataSem_Word64 _) -> Eq_type_error
      | (dataSem_RefPtr b1 n1,dataSem_RefPtr b2 n2) ->
        if b1 /\ b2 then
         (match (sptree_lookup n1 refs,sptree_lookup n2 refs) with
            (SOME (bvlSem_ByteArray T bs1),SOME (bvlSem_ByteArray T bs2))
                -> Eq_val (bs1 = bs2)
          | (SOME (bvlSem_ByteArray T bs1),_) -> Eq_type_error
          | (_,SOME (bvlSem_ByteArray T bs2)) -> Eq_type_error
          | _ -> Eq_val (n1 = n2))
        else Eq_type_error
      | (dataSem_RefPtr _ _,_) -> Eq_type_error
      | (_,dataSem_RefPtr _ _) -> Eq_type_error
      // TODO: How time-stamps impact equality between blocks?
      | (dataSem_Block _ t1 l1,dataSem_Block _ t2 l2) ->
       if dataSem_isClos t1 l1 \/ dataSem_isClos t2 l2 then if
           dataSem_isClos t1 l1 /\ dataSem_isClos t2 l2 then Eq_val T else
           Eq_type_error
       else if (t1 = t2) /\ (LENGTH l1 = LENGTH l2) then dataSem_do_eq_list
           refs l1 l2
            else Eq_val F) /\
   (dataSem_do_eq_list refs x2' x3' =
      match (x2',x3') with
        ([],[]) -> Eq_val T
      | (CONS v1 vs1,CONS v2 vs2) ->
       (match dataSem_do_eq refs v1 v2 with Eq_val T -> dataSem_do_eq_list
           refs vs1 vs2
       | Eq_val F -> Eq_val F
       | bad -> bad)
      | (_,_) -> Eq_val F)`;;
add_simp dataSem_do_eq_def;;

(* HOL4 dataSemScript.sml:499-500: the overload Error, which the port
   expands *)

let dataSem_do_install_def = new_definition
  `dataSem_do_install vs (s:('c,'ffi)dataSem_state) =
       (match vs with [v1; v2; vl1; vl2] ->
            (match (dataSem_v_to_bytes v1,dataSem_v_to_words v2) with (SOME
              bytes,SOME data) ->
                (if ~(vl1 = dataSem_Number (&(LENGTH bytes))) \/ ~(vl2 =
                  dataSem_Number (&(LENGTH data))) then Rerr (Rabort
                  Rtype_error) else let (cfg,progs) =
                  dataSem_state_compile_oracle s 0 in
                let new_oracle = misc_shift_seq 1
                  (dataSem_state_compile_oracle s) in
                  (match dataSem_state_compile s cfg progs,progs with SOME
                    (bytes',data',cfg'),CONS (k,prog) _ ->
                       if bytes = bytes' /\ data = data' /\ FST (new_oracle
                         0) = cfg' then
                         let s' = dataSem_state_compile_oracle_fupd (K
                           new_oracle) (dataSem_state_code_fupd (K
                           (sptree_union (dataSem_state_code s) (fromAList
                           progs))) (dataSem_state_safe_for_space_fupd (K F)
                           s)) in
                           Rval (dataSem_CodePtr k,s')
                       else Rerr (Rabort Rtype_error)
                   | _ -> Rerr (Rabort Rtype_error)))
             | _ -> Rerr (Rabort Rtype_error))
        | _ -> Rerr (Rabort Rtype_error))`;;

let dataSem_list_to_v_def,dataSem_list_to_v_ind = define_rec
  `(dataSem_list_to_v ts t [] = t) /\
   (dataSem_list_to_v ts t (CONS h l) = dataSem_Block ts cons_tag [h;
    dataSem_list_to_v (ts + 1) t l])`;;

(* HOL4 dataSemScript.sml:534: the overload Block_nil, which the port
   expands *)

let with_fresh_ts_def = new_definition
  `with_fresh_ts (s:('c,'ffi)dataSem_state) n f = match dataSem_state_tstamps s
  with
                            SOME ts -> f ts (dataSem_state_tstamps_fupd (K
                              (SOME (ts + n))) s)
                          | NONE -> f 0 s`;;

let lim_safe_part_def = define_cases
  `(lim_safe_part lims (clos_Con tag xs) <=> (if xs = [] then tag < 2 EXP
    (arch_size lims) DIV 16
                              else LENGTH xs < 2 EXP limits_length_limit
                                  lims /\
                              LENGTH xs < 2 EXP (arch_size lims - 4) /\
                              4 * tag < 2 EXP (arch_size lims) DIV 16 /\
                              4 * tag < 2 EXP (arch_size lims -
                                  limits_length_limit lims - 2))) /\
   (lim_safe_part lims (clos_Int i) <=>
         (if small_num (limits_arch_64_bit lims) i then T else let il =
             bignum_size (limits_arch_64_bit lims) i in
              il <= 2 EXP limits_length_limit lims)) /\
   (lim_safe_part lims (clos_Str s) <=>
         (let i = strlen s in
            i DIV (arch_size lims DIV 8) < 2 EXP (arch_size lims) DIV
                arch_size lims /\
            i DIV (arch_size lims DIV 8) + 1 < 2 EXP limits_length_limit
                lims /\
            small_num (limits_arch_64_bit lims) (&i))) /\
   (lim_safe_part lims (clos_W64 w) <=> 1 < limits_length_limit lims)`;;
add_simp lim_safe_part_def;;

let lim_safe_def = new_definition
  `lim_safe lims x2 xs =
     match (x2,xs) with
       (clos_BlockOp (clos_Cons tag),xs) ->
       if xs = [] then tag < 2 EXP (arch_size lims) DIV 16
       else LENGTH xs < 2 EXP limits_length_limit lims /\
         LENGTH xs < 2 EXP (arch_size lims - 4) /\
         4 * tag < 2 EXP (arch_size lims) DIV 16 /\
         4 * tag < 2 EXP (arch_size lims - limits_length_limit lims - 2)
     | (clos_MemOp (clos_MutCons tag i),xs) ->
         (LENGTH xs < 2 EXP limits_length_limit lims /\
          LENGTH xs < 2 EXP (arch_size lims - 4) /\
          4 * tag < 2 EXP (arch_size lims) DIV 16 /\
          4 * tag < 2 EXP (arch_size lims - limits_length_limit lims - 2))
     | (clos_BlockOp (clos_FromList tag),xs) ->
      (match xs with [len; lv] ->
         (match dataSem_v_to_list lv with SOME n ->
             if len = dataSem_Number (&(LENGTH n)) then small_num
               (limits_arch_64_bit lims) (&(LENGTH n)) /\
                  LENGTH n < 2 EXP limits_length_limit lims /\
                  LENGTH n < arch_size lims DIV 16 /\
                  4 * tag < 2 EXP (arch_size lims - limits_length_limit lims
                    - 2) /\
                  4 * tag < 2 EXP (arch_size lims) DIV 16
             else T
         | _ -> T)
       | _ -> T)
     | (clos_BlockOp clos_ListAppend,[x1; x2]) ->
      (match (dataSem_v_to_list x1,dataSem_v_to_list x2) with (SOME xs,SOME
        ys) ->
           1 < limits_length_limit lims /\
           3 * (SUC (LENGTH xs)) < 2 EXP (arch_size lims) DIV 8
       | _ -> T)
     | (clos_BlockOp (clos_ConsExtend tag),CONS (dataSem_Block _ _ xs')
       (CONS (dataSem_Number lower) (CONS (dataSem_Number len) (CONS
       (dataSem_Number tot) xs)))) ->
           if lower < (&0) \/ len < (&0) \/ lower + len > &(LENGTH xs') \/
              tot = (&0) \/ ~(tot = &(LENGTH xs) + len) then T
           else LENGTH (APPEND xs (TAKE (num_of_int len) (DROP (num_of_int
             lower) xs'))) < 2 EXP limits_length_limit lims /\
                LENGTH (APPEND xs (TAKE (num_of_int len) (DROP (num_of_int
                  lower) xs'))) < 2 EXP (arch_size lims) DIV 16 /\
                4 * tag < 2 EXP (arch_size lims) DIV 16 /\
                4 * tag < 2 EXP (arch_size lims - limits_length_limit lims -
                  2)
     | (clos_IntOp clos_Add,[dataSem_Number i1; dataSem_Number i2]) ->
      (if small_num (limits_arch_64_bit lims) i1 /\
          small_num (limits_arch_64_bit lims) i2 /\
          small_num (limits_arch_64_bit lims) (i1 + i2) then T else let il =
            bignum_size (limits_arch_64_bit lims) i1 in
         let jl = bignum_size (limits_arch_64_bit lims) i2 in
           il + jl <= 2 EXP limits_length_limit lims)
     | (clos_IntOp clos_Sub,[dataSem_Number i1; dataSem_Number i2]) ->
      (if small_num (limits_arch_64_bit lims) i1 /\
          small_num (limits_arch_64_bit lims) i2 /\
          small_num (limits_arch_64_bit lims) (i1 - i2) then T else let il =
            bignum_size (limits_arch_64_bit lims) i1 in
         let jl = bignum_size (limits_arch_64_bit lims) i2 in
           il + jl <= 2 EXP limits_length_limit lims)
     | (clos_IntOp clos_Mult,[dataSem_Number i1; dataSem_Number i2]) ->
      (if small_num (limits_arch_64_bit lims) i1 /\ (&0) <= i1 /\
          small_num (limits_arch_64_bit lims) i2 /\ (&0) <= i2 /\
          small_num (limits_arch_64_bit lims) (i1 * i2) then T else let il =
            bignum_size (limits_arch_64_bit lims) i1 in
         let jl = bignum_size (limits_arch_64_bit lims) i2 in
           il + jl <= 2 EXP limits_length_limit lims)
     | (clos_IntOp clos_Div,[dataSem_Number i1; dataSem_Number i2]) ->
      (if small_num (limits_arch_64_bit lims) i1 /\ (&0) <= i1 /\
          small_num (limits_arch_64_bit lims) i2 /\ (&0) <= i2 /\
          small_num (limits_arch_64_bit lims) (i1 / i2) then T else let il =
            bignum_size (limits_arch_64_bit lims) i1 in
         let jl = bignum_size (limits_arch_64_bit lims) i2 in
           il + jl <= 2 EXP limits_length_limit lims)
     | (clos_IntOp clos_Mod,[dataSem_Number i1; dataSem_Number i2]) ->
      (if small_num (limits_arch_64_bit lims) i1 /\ (&0) <= i1 /\
          small_num (limits_arch_64_bit lims) i2 /\ (&0) <= i2 /\
          small_num (limits_arch_64_bit lims) (i1 % i2) then T else let il =
            bignum_size (limits_arch_64_bit lims) i1 in
         let jl = bignum_size (limits_arch_64_bit lims) i2 in
           il + jl <= 2 EXP limits_length_limit lims)
     | (clos_MemOp clos_RefArray,[dataSem_Number i; v]) ->
      ((&0) <= i /\
       num_of_int i < 2 EXP (arch_size lims) DIV 16 /\
       num_of_int i < 2 EXP limits_length_limit lims)
     | (clos_MemOp (clos_RefByte _),CONS (dataSem_Number i) xs) ->
      ((&0) <= i /\
       num_of_int i DIV (arch_size lims DIV 8) < 2 EXP (arch_size lims) DIV
         arch_size lims /\
       num_of_int i DIV (arch_size lims DIV 8) + 1 < 2 EXP
         limits_length_limit lims /\
       small_num (limits_arch_64_bit lims) i)
     | (clos_MemOp clos_Ref,xs) ->
      (LENGTH xs < 2 EXP limits_length_limit lims /\
       LENGTH xs < 2 EXP arch_size lims DIV 16)
     | (clos_BlockOp (clos_Build parts'),_) ->
      ALL (lim_safe_part lims) parts'
     | (clos_WordOp WordToInt,_) ->
      (1 < limits_length_limit lims)
     | (clos_WordOp WordFromInt,_) ->
      (1 < limits_length_limit lims)
     | (clos_WordOp (WordOpw ast_W64 _),_) ->
      (1 < limits_length_limit lims)
     | (clos_WordOp (WordShift ast_W64 _ _),_) ->
      (1 < limits_length_limit lims)
     | (clos_WordOp (WordFromWord _),_) ->
      (1 < limits_length_limit lims)
     | (clos_WordOp (FP_cmp _),_) -> limits_has_fp_ops
      lims
     | (clos_WordOp (FP_uop _),_) ->
      (limits_has_fp_ops lims /\ (limits_arch_64_bit lims \/ 1 <
        limits_length_limit lims))
     | (clos_WordOp (FP_bop _),_) ->
      (limits_has_fp_ops lims /\ (limits_arch_64_bit lims \/ 1 <
        limits_length_limit lims))
     | (clos_WordOp (FP_top _),_) ->
      (limits_has_fp_ops lims /\ limits_has_fp_tops lims
        /\ (limits_arch_64_bit lims \/ 1 < limits_length_limit lims))
     | (_,_) -> T`;;
add_simp lim_safe_def;;

let do_lim_safe = new_definition
  `do_lim_safe (s:('c,'ffi)dataSem_state) op vs =
  dataSem_state_safe_for_space_fupd (K (
                             lim_safe (dataSem_state_limits s) op vs
                               /\ dataSem_state_safe_for_space s))
   s`;;
add_simp do_lim_safe;;

let check_lim_def = new_definition
  `check_lim (s:('c,'ffi)dataSem_state) n = dataSem_state_safe_for_space_fupd
  (K (n < 2 EXP limits_length_limit (dataSem_state_limits s)
  /\ dataSem_state_safe_for_space
                              s))
      s`;;

(* the clauses in two quotations: t is num and mlstring, which one quotation
   cannot typecheck *)
let dataSem_do_part_def = define_cases_clauses
  [`(dataSem_do_part m (clos_Int i) s ts = (dataSem_Number i,s,ts)) /\
    (dataSem_do_part m (clos_W64 w) s ts = (dataSem_Word64 w,s,ts)) /\
    (dataSem_do_part m (clos_Con t ns) s ts =
      (if ns = [] then (dataSem_Block 0 t [],s,ts)
                  else match ts with NONE -> (dataSem_Block 0 t (MAP m
                      ns),s,ts)
                       | SOME n -> (dataSem_Block n t (MAP m ns),s,SOME
                           (n + (1:num)))))`;
   `dataSem_do_part m (clos_Str t) s ts =
      let ptr = (minimal ptr. ~(ptr IN sptree_domain s)) in
      let bytes = MAP (n2w o ORD) (explode t) in
        (dataSem_RefPtr T ptr,sptree_insert ptr (bvlSem_ByteArray T
            bytes) s,ts)`];;

let dataSem_do_build_def,dataSem_do_build_ind = define_rec
  `(dataSem_do_build m i [] s ts = (m (i - 1),s,ts)) /\
   (dataSem_do_build m i (CONS p rest) s ts =
      let (x,s1,ts1) = dataSem_do_part m p s ts in
        dataSem_do_build ((i =+ x) m) (i + 1) rest s1 ts1)`;;

let dataSem_do_build_const_def = new_definition
  `dataSem_do_build_const xs s ts = dataSem_do_build (\x. dataSem_Number
  (&0)) 0 xs s ts`;;

let dataSem_do_int_app_def = new_definition
  `dataSem_do_int_app x1 x2 =
   match (x1,x2) with
     (clos_Const n,[]) ->
     (if small_enough_int n then SOME (dataSem_Number n)
     else NONE)
   | (clos_Add,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Number (n1 + n2))
   | (clos_Sub,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Number (n1 - n2))
   | (clos_Mult,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Number (n1 * n2))
   | (clos_Div,[dataSem_Number n1; dataSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (dataSem_Number (n1 / n2)))
   | (clos_Mod,[dataSem_Number n1; dataSem_Number n2]) ->
       (if n2 = (&0) then NONE else SOME (dataSem_Number (n1 % n2)))
   | (clos_Less,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Boolv (n1 < n2))
   | (clos_LessEq,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Boolv (n1 <= n2))
   | (clos_Greater,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Boolv (n1 > n2))
   | (clos_GreaterEq,[dataSem_Number n1; dataSem_Number n2]) -> SOME
     (dataSem_Boolv (n1 >= n2))
   | (clos_LessConstSmall n,[dataSem_Number i]) ->
         (if (&0) <= i /\ i <= (&1000000) /\ n < 1000000 then
           SOME (dataSem_Boolv (i < &n)) else NONE)
   | ((op:clos_int_op),(vs:dataSem_v list)) -> NONE`;;

let dataSem_do_word_app_def = new_definition
  `dataSem_do_word_app x1' ws =
     match (x1',ws) with
       (WordOpw ast_W8 opw,[dataSem_Number n1; dataSem_Number n2]) ->
          (match some (\((w1:word8),(w2:word8)). n1 = &(w2n w1) /\ n2 =
            &(w2n w2)) with NONE -> NONE
           | SOME (w1,w2) -> SOME (dataSem_Number (&(w2n (opw_lookup opw w1
             w2)))))
     | (WordOpw ast_W64 opw,[dataSem_Word64 w1; dataSem_Word64 w2]) ->
           SOME (dataSem_Word64 (opw_lookup opw w1 w2))
     | (WordTest ast_W8 test,[dataSem_Number n1; dataSem_Number n2]) ->
          (if (&0) <= n1 /\ n1 < (&256) /\ (&0) <= n2 /\ n2 < (&256) then
             (match test with ast_Equal -> SOME (dataSem_Boolv (n1 = n2))
              | ast_Compare ast_Lt -> SOME (dataSem_Boolv (n1 < n2))
              | ast_Compare ast_Leq -> SOME (dataSem_Boolv (n1 <= n2))
              | _ -> NONE)
           else NONE)
     | (WordShift ast_W8 sh n,[dataSem_Number i]) ->
          (match some (\(w:word8). i = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (dataSem_Number (&(w2n (shift_lookup sh w n)))))
     | (WordShift ast_W64 sh n,[dataSem_Word64 w]) ->
          SOME (dataSem_Word64 (shift_lookup sh w n))
     | (WordFromInt,[dataSem_Number i]) ->
          SOME (dataSem_Word64 (i2w i))
     | (WordToInt,[dataSem_Word64 w]) ->
          SOME (dataSem_Number (&(w2n w)))
     | (WordFromWord T,[dataSem_Word64 w]) ->
          SOME (dataSem_Number (&(w2n ((w2w:word64->word8) w))))
     | (WordFromWord F,[dataSem_Number n]) ->
          (match some (\(w:word8). n = &(w2n w)) with NONE -> NONE
           | SOME w -> SOME (dataSem_Word64 (w2w w)))
     | (FP_top t_op,ws) ->
           (match ws with [dataSem_Word64 w1; dataSem_Word64 w2;
             dataSem_Word64 w3] ->
                (SOME (dataSem_Word64 (fp_top_comp t_op w1 w2 w3)))
            | _ -> NONE)
     | (FP_bop bop,ws) ->
           (match ws with [dataSem_Word64 w1; dataSem_Word64 w2] -> (SOME
             (dataSem_Word64 (fp_bop_comp bop w1 w2)))
            | _ -> NONE)
     | (FP_uop uop,ws) ->
           (match ws with [dataSem_Word64 w] -> (SOME (dataSem_Word64
             (fp_uop_comp uop w)))
            | _ -> NONE)
     | (FP_cmp cmp,ws) ->
           (match ws with [dataSem_Word64 w1; dataSem_Word64 w2] -> (SOME
             (dataSem_Boolv (fp_cmp_comp cmp w1 w2)))
            | _ -> NONE)
     | ((op:clos_word_op),(vs:dataSem_v list)) -> NONE`;;

let dest_Boolv_def = new_definition
  `dest_Boolv x1'' =
   match x1'' with
     dataSem_Block _ tag xs ->
     (if xs = [] /\ tag < 2 then SOME (tag = 1) else NONE)
   | _ -> NONE`;;

let dataSem_dest_thunk_ret_INDUCT,dataSem_dest_thunk_ret_RECURSION =
  define_datatype
  "dataSem_dest_thunk_ret =
     dataSem_BadRef
   | dataSem_NotThunk
   | dataSem_IsThunk thunk_mode dataSem_v";;

let dataSem_dest_thunk_def = new_definition
  `dataSem_dest_thunk v refs =
   match v with
     dataSem_RefPtr b ptr ->
     (match sptree_lookup ptr refs with NONE -> dataSem_BadRef
      | SOME (bvlSem_Thunk Evaluated v) ->
          if b then dataSem_BadRef else dataSem_IsThunk Evaluated v
      | SOME (bvlSem_Thunk NotEvaluated v) ->
          if b then dataSem_BadRef else dataSem_IsThunk NotEvaluated v
      | SOME _ -> dataSem_NotThunk)
   | v -> dataSem_NotThunk`;;

let dataSem_bad_thunk_update_def = new_definition
  `dataSem_bad_thunk_update m v refs <=>
     m = Evaluated /\ ~(dataSem_dest_thunk v refs = dataSem_NotThunk)`;;

(* mirrors bviSem$finalise_cons, but threads the timestamp counter so that
   each block produced by the finalisation gets a fresh time stamp *)
(* the termination relation that HOL4 gives is
     MEASURE (sptree__size o FST o SND)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 dataSemScript.sml:854-858: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let dataSem_finalise_cons_def,dataSem_finalise_cons_ind = define_guess_cheat
  `dataSem_finalise_cons v refs ts =
     match v with
       dataSem_RefPtr b ptr ->
       (match sptree_lookup ptr refs with SOME (bvlSem_MutBlock tag
         finalised l c r) ->
           if ~finalised then
             (match dataSem_finalise_cons c (sptree_delete ptr refs) ts with
               SOME (c',refs',ts') ->
                  SOME (dataSem_Block (match ts' with NONE -> 0 | SOME n ->
                    n) tag (APPEND (APPEND l [c']) r),
                        sptree_insert ptr (bvlSem_MutBlock tag T l c r)
                          refs',
                        OPTION_MAP SUC ts')
              | NONE -> NONE)
           else NONE
       | SOME res -> SOME (dataSem_RefPtr b ptr,refs,ts)
       | NONE -> NONE)
     | v -> SOME (v,refs,ts)`;;

let dataSem_do_app_aux_def = new_definition
  `dataSem_do_app_aux op (vs:dataSem_v list) (s:('c,'ffi)dataSem_state) =
     match (op,vs) with (
        // bvi part
        clos_Label l,xs) ->
         (match xs with [] -> if l IN sptree_domain (dataSem_state_code s)
           then
                    Rval (dataSem_CodePtr l,s)
                  else ((Rerr (Rabort
                    Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                    ,dataSem_v)semanticPrimitives_result)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_GlobOp clos_GlobalsPtr,xs) ->
         (match xs with [] -> (match dataSem_state_global s with SOME p ->
           Rval (dataSem_RefPtr T p,s)
                   | NONE -> ((Rerr (Rabort
                     Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                     ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_Global n),xs) ->
         (match xs with [] -> (match dataSem_state_global s with SOME ptr ->
                       (match sptree_lookup ptr (dataSem_state_refs s) with
                         SOME (bvlSem_ValueArray xs) ->
                            (if n < LENGTH xs then Rval (EL n xs,s)
                             else ((Rerr (Rabort
                               Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                               ,dataSem_v)semanticPrimitives_result))
                        | _ -> ((Rerr (Rabort
                          Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                          ,dataSem_v)semanticPrimitives_result))
                   | NONE -> ((Rerr (Rabort
                     Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                     ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_SetGlobal n),xs) ->
         (match xs with [x] -> (match dataSem_state_global s with SOME ptr
           ->
                        (match sptree_lookup ptr (dataSem_state_refs s) with
                          SOME (bvlSem_ValueArray xs) ->
                             (if n < LENGTH xs then Rval
                               (dataSem_Unit,dataSem_state_refs_fupd (K
                               (sptree_insert ptr
                              (bvlSem_ValueArray (LUPDATE x n xs))
                                (dataSem_state_refs s))) s)
                              else ((Rerr (Rabort
                                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                                ,dataSem_v)semanticPrimitives_result))
                         | _ -> ((Rerr (Rabort
                           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                           ,dataSem_v)semanticPrimitives_result))
                    | NONE -> ((Rerr (Rabort
                      Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                      ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_GlobOp (clos_SetGlobalsPtr),xs) ->
         (match xs with [dataSem_RefPtr T p] -> Rval
           (dataSem_Unit,dataSem_state_global_fupd (K (SOME p)) s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_FromList n),xs) ->
         (match xs with [len; lv] ->
             (match dataSem_v_to_list lv with SOME [] -> if len =
               dataSem_Number (&0) then Rval (dataSem_Block 0 n [],s)
                           else ((Rerr (Rabort
                             Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                             ,dataSem_v)semanticPrimitives_result)
              | SOME vs -> if len = dataSem_Number (&(LENGTH vs)) then
                with_fresh_ts s 1
                             (\ts s'. Rval (dataSem_Block ts n vs,
                              check_lim (s') (LENGTH vs)))
                           else ((Rerr (Rabort
                             Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                             ,dataSem_v)semanticPrimitives_result)
              | _ -> ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_RefByte f),xs) ->
         (match xs with [dataSem_Number i; dataSem_Number b] ->
             if (&0) <= i /\ (?(w:word8). b = &(w2n w)) then
               let ptr = (minimal ptr. ~(ptr IN sptree_domain
                 (dataSem_state_refs s))) in
                 Rval (dataSem_RefPtr T ptr,dataSem_state_refs_fupd (K
                   (sptree_insert ptr
                   (bvlSem_ByteArray f (REPLICATE (num_of_int i) (i2w b)))
                     (dataSem_state_refs s))) s)
             else Rerr (Rabort Rtype_error)
           | _ -> Rerr (Rabort Rtype_error))
     | (clos_GlobOp clos_AllocGlobal,_) -> Rerr (Rabort Rtype_error)
     | (clos_MemOp clos_FromListByte,_) -> Rerr (Rabort Rtype_error)
     | (clos_MemOp clos_ConcatByteVec,_) -> Rerr (Rabort Rtype_error)
     | (clos_MemOp (clos_CopyByte T),_) -> Rerr (Rabort Rtype_error)
     | (
        // bvl part
        clos_BlockOp (clos_Build parts'),[]) ->
         (match dataSem_do_build_const parts' (dataSem_state_refs s)
           (dataSem_state_tstamps s) with (v,s1,ts1) -> Rval
           (v,dataSem_state_tstamps_fupd (K ts1) (dataSem_state_refs_fupd (K
           s1) s)))
     | (clos_BlockOp (clos_Cons tag),xs) -> (if xs = [] then Rval
       (dataSem_Block 0 tag [],s)
                         else with_fresh_ts s 1
                              (\ts s'. Rval (dataSem_Block ts tag xs,
                              check_lim s' (LENGTH xs))))
     | (clos_BlockOp (clos_ConsExtend tag),CONS (dataSem_Block x y xs')
       (CONS (dataSem_Number lower) (CONS (dataSem_Number len) (CONS
       (dataSem_Number tot) xs)))) ->
         if lower < (&0) \/ len < (&0) \/ lower + len > &(LENGTH xs') \/
            tot = (&0) \/ ~(tot = &(LENGTH xs) + len) then
           ((Rerr (Rabort
             Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
             ,dataSem_v)semanticPrimitives_result)
         else with_fresh_ts s 1
                            (\ts s'.
                              let l = (APPEND xs (TAKE (num_of_int len)
                                (DROP (num_of_int lower) xs'))) in Rval
                                (dataSem_Block ts tag l,
                              check_lim s' (LENGTH l)))
     | (clos_BlockOp (clos_ConsExtend tag),_) -> ((Rerr (Rabort
       Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
       ,dataSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[dataSem_Block _ tag xs; dataSem_Number i]) ->
         if (&0) <= i /\ num_of_int i < LENGTH xs then Rval (EL (num_of_int
           i) xs,s) else ((Rerr (Rabort
           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
           ,dataSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_El,[dataSem_RefPtr _ ptr; dataSem_Number i]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval (EL (num_of_int i)
               xs,s)
              else ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_ElemAt n),[dataSem_Block _ tag xs]) ->
         if n < LENGTH xs then Rval (EL n xs,s) else ((Rerr (Rabort
           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
           ,dataSem_v)semanticPrimitives_result)
     | (clos_BlockOp (clos_ElemAt n),[dataSem_RefPtr _ ptr]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ValueArray xs) ->
             (if n < LENGTH xs then Rval (EL n xs,s)
              else ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_BoolTest test),[v1; v2]) ->
         (match (dest_Boolv v1,dest_Boolv v2) with (SOME b1,SOME b2) -> Rval
           (dataSem_Boolv (b1 = b2),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_BoolNot,[v1]) ->
         (match dest_Boolv v1 with SOME b1 -> Rval (dataSem_Boolv (~b1),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_ListAppend,[x1; x2]) ->
         (match (dataSem_v_to_list x1,dataSem_v_to_list x2) with (SOME
           xs,SOME ys) ->
              with_fresh_ts ((s:('c,'ffi)dataSem_state)) (LENGTH xs)
              (\ts s'. Rval (dataSem_list_to_v ts x2 xs,
                            check_lim (s') 2))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_LengthBlock,[dataSem_Block _ tag xs]) ->
         Rval (dataSem_Number (&(LENGTH xs)),s)
     | (clos_MemOp clos_Length,[dataSem_RefPtr _ ptr]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ValueArray xs) ->
               Rval (dataSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
             ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_LengthByte,[dataSem_RefPtr _ ptr]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ByteArray _ xs) ->
               Rval (dataSem_Number (&(LENGTH xs)),s)
           | _ -> ((Rerr (Rabort
             Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
             ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_RefArray,[dataSem_Number i; v]) ->
         if (&0) <= i then
           let ptr = (minimal ptr. ~(ptr IN sptree_domain
             (dataSem_state_refs s))) in
             Rval (dataSem_RefPtr T ptr,dataSem_state_refs_fupd (K
               (sptree_insert ptr
                              (bvlSem_ValueArray (REPLICATE (num_of_int i)
                                v)) (dataSem_state_refs s)))
                   s)
          else ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result)
     | (clos_MemOp clos_DerefByte,[dataSem_RefPtr _ ptr; dataSem_Number i])
       ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ByteArray _ ws) ->
             (if (&0) <= i /\ i < &(LENGTH ws) then Rval (dataSem_Number
               (&(w2n (EL (num_of_int i) ws))),s)
              else ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_UpdateByte,[dataSem_RefPtr _ ptr; dataSem_Number i;
       dataSem_Number b]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ByteArray f bs) ->
             (if (&0) <= i /\ i < &(LENGTH bs) /\ (?(w:word8). b = &(w2n w))
               then
                Rval (dataSem_Unit,dataSem_state_refs_fupd (K (sptree_insert
                  ptr
                  (bvlSem_ByteArray f (LUPDATE (i2w b) (num_of_int i) bs))
                    (dataSem_state_refs s))) s)
              else ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_XorByte,[dataSem_RefPtr _ dst; dataSem_RefPtr _
       src]) ->
         (match (sptree_lookup src (dataSem_state_refs s),sptree_lookup dst
           (dataSem_state_refs s)) with (SOME (bvlSem_ByteArray _ ws),SOME
           (bvlSem_ByteArray f ds)) ->
            (match xor_bytes ws ds with SOME ds1 -> Rval
              (dataSem_Unit,dataSem_state_refs_fupd (K (sptree_insert dst
              (bvlSem_ByteArray f ds1) (dataSem_state_refs s))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
               ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_StringCmp b cmp),[dataSem_RefPtr _ s1;
       dataSem_RefPtr _ s2]) ->
         (match (sptree_lookup s1 (dataSem_state_refs s),sptree_lookup s2
           (dataSem_state_refs s)) with (SOME (bvlSem_ByteArray _ ws1),SOME
           (bvlSem_ByteArray _ ws2)) ->
              (let s1 = implode (MAP (CHR o w2n) ws1) in
               let s2 = implode (MAP (CHR o w2n) ws2) in
                 Rval (dataSem_Boolv (str_cmp b cmp s1 s2),s))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_CopyByte F),[dataSem_RefPtr _ src; dataSem_Number
       srcoff; dataSem_Number len; dataSem_RefPtr _ dst; dataSem_Number
       dstoff]) ->
         (match (sptree_lookup src (dataSem_state_refs s),sptree_lookup dst
           (dataSem_state_refs s)) with (SOME (bvlSem_ByteArray _ ws),SOME
           (bvlSem_ByteArray fl ds)) ->
            (match copy_array (ws,srcoff) len (SOME (ds,dstoff)) with
               // no time-stamp
               SOME ds -> Rval (dataSem_Unit,dataSem_state_refs_fupd (K
                 (sptree_insert dst (bvlSem_ByteArray fl ds)
                 (dataSem_state_refs s))) s)
             | NONE -> ((Rerr (Rabort
               Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
               ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp (clos_TagEq n),[dataSem_Block _ tag xs]) ->
         Rval (dataSem_Boolv (tag = n),s)
     | (clos_BlockOp (clos_LenEq l),[dataSem_Block _ tag xs]) ->
         Rval (dataSem_Boolv (LENGTH xs = l),s)
     | (clos_BlockOp (clos_TagLenEq n l),[dataSem_Block _ tag xs]) ->
         Rval (dataSem_Boolv (tag = n /\ LENGTH xs = l),s)
     | (clos_BlockOp (clos_EqualConst p),[x1]) ->
         (match p with clos_Int i -> (match x1 with dataSem_Number j -> Rval
           (dataSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
           ,dataSem_v)semanticPrimitives_result))
          | clos_W64 i -> (match x1 with dataSem_Word64 j -> Rval
            (dataSem_Boolv (i = j),s) | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
          | clos_Str i -> (match x1 with dataSem_RefPtr _ p ->
                        (match sptree_lookup p (dataSem_state_refs s) with
                          SOME (bvlSem_ByteArray T j) ->
                           Rval (dataSem_Boolv (j = MAP (n2w o ORD) (explode
                             i)),s)
                         | _ -> ((Rerr (Rabort
                           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                           ,dataSem_v)semanticPrimitives_result))
                      | _ -> ((Rerr (Rabort
                        Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                        ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_Equal,[x1; x2]) ->
         (match dataSem_do_eq (dataSem_state_refs s) x1 x2 with Eq_val b ->
           Rval (dataSem_Boolv b,s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_Ref,xs) ->
         let ptr = (minimal ptr. ~(ptr IN sptree_domain (dataSem_state_refs
           s))) in
           Rval (dataSem_RefPtr T ptr,dataSem_state_refs_fupd (K
             (sptree_insert ptr (bvlSem_ValueArray xs) (dataSem_state_refs s)))
             s)
     | (clos_MemOp clos_Update,[dataSem_RefPtr _ ptr; dataSem_Number i; x])
       ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_ValueArray xs) ->
             (if (&0) <= i /\ i < &(LENGTH xs) then Rval
               (dataSem_Unit,dataSem_state_refs_fupd (K (sptree_insert ptr
                              (bvlSem_ValueArray (LUPDATE x (num_of_int i)
                                xs)) (dataSem_state_refs s))) s)
              else ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_MutCons tag i),xs) ->
         (let ptr = (minimal ptr. ~(ptr IN sptree_domain (dataSem_state_refs
           s))) in
            if i >= LENGTH xs then ((Rerr (Rabort
              Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
              ,dataSem_v)semanticPrimitives_result) else let l = TAKE i xs in
              let c = EL i xs in
              let r = DROP (i + 1) xs in
                Rval (dataSem_RefPtr F ptr,dataSem_state_refs_fupd (K
                  (sptree_insert ptr (bvlSem_MutBlock tag F l c r)
                  (dataSem_state_refs s)))
                      s))
     | (clos_MemOp clos_UpdateCons,[dataSem_RefPtr _ ptr; dataSem_Number i;
       x]) ->
         (match sptree_lookup ptr (dataSem_state_refs s) with SOME
           (bvlSem_MutBlock tag finalised l c r) ->
              if ~(i = &(LENGTH l)) \/ finalised then ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result) else Rval
                (dataSem_Unit,dataSem_state_refs_fupd (K (sptree_insert ptr
                (bvlSem_MutBlock tag F l x r) (dataSem_state_refs s))) s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_FinaliseCons,[x]) ->
         (match dataSem_finalise_cons x (dataSem_state_refs s)
           (dataSem_state_tstamps s) with SOME (v,refs',ts') ->
              Rval (v,dataSem_state_tstamps_fupd (K ts')
                (dataSem_state_refs_fupd (K refs') s))
          | NONE -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_IntOp intop,vs) ->
         (match dataSem_do_int_app intop vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
           ,dataSem_v)semanticPrimitives_result))
     | (clos_WordOp wordop,vs) ->
         (match dataSem_do_word_app wordop vs with SOME res -> Rval (res,s)
         | _ -> ((Rerr (Rabort
           Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
           ,dataSem_v)semanticPrimitives_result))
     | (clos_FFI n,[dataSem_RefPtr _ cptr; dataSem_RefPtr _ ptr]) ->
         (match (sptree_lookup cptr (dataSem_state_refs s),sptree_lookup ptr
           (dataSem_state_refs s)) with SOME (bvlSem_ByteArray T cws),SOME
           (bvlSem_ByteArray F ws) ->
            (match call_FFI (dataSem_state_ffi s) (ffi_ExtCall n) cws ws
              with FFI_return ffi' ws' ->
                 Rval (dataSem_Unit,dataSem_state_ffi_fupd (K ffi')
                   (dataSem_state_refs_fupd (K (sptree_insert ptr
                   (bvlSem_ByteArray F ws') (dataSem_state_refs s)))
                       s))
             | FFI_final outcome ->
                 Rerr (Rabort (Rffi_error outcome)))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_BlockOp clos_BoundsCheckBlock,xs) ->
         (match xs with [dataSem_Block _ tag ys; dataSem_Number i] ->
                Rval (dataSem_Boolv ((&0) <= i /\ i < &(LENGTH ys)),s)
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp (clos_BoundsCheckByte loose),xs) ->
         (match xs with [dataSem_RefPtr _ ptr; dataSem_Number i] ->
           (match sptree_lookup ptr (dataSem_state_refs s) with SOME
             (bvlSem_ByteArray _ ws) ->
                Rval (dataSem_Boolv ((&0) <= i /\ (if loose then (<=) else
                  (<)) i (&(LENGTH ws))),s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
              ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_BoundsCheckArray,xs) ->
         (match xs with [dataSem_RefPtr _ ptr; dataSem_Number i] ->
           (match sptree_lookup ptr (dataSem_state_refs s) with SOME
             (bvlSem_ValueArray ws) ->
                Rval (dataSem_Boolv ((&0) <= i /\ i < &(LENGTH ws)),s)
            | _ -> ((Rerr (Rabort
              Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
              ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | (clos_MemOp clos_ConfigGC,[dataSem_Number _; dataSem_Number _]) ->
       (Rval (dataSem_Unit,s))
     | (clos_ThunkOp th_op,vs) ->
         (match (th_op,vs) with (AllocThunk m,[v]) ->
              (if dataSem_bad_thunk_update m v (dataSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result) else let ptr = (minimal
                ptr. ~(ptr IN sptree_domain (dataSem_state_refs s))) in
                 Rval (dataSem_RefPtr F ptr,dataSem_state_refs_fupd (K
                   (sptree_insert ptr (bvlSem_Thunk m v) (dataSem_state_refs
                   s)))
                       s))
          | (UpdateThunk m,[dataSem_RefPtr F ptr; v]) ->
              (if dataSem_bad_thunk_update m v (dataSem_state_refs s) then
                ((Rerr (Rabort
                Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                ,dataSem_v)semanticPrimitives_result) else match sptree_lookup
                ptr (dataSem_state_refs s) with SOME (bvlSem_Thunk NotEvaluated
                _) ->
                  Rval (dataSem_Unit,dataSem_state_refs_fupd (K
                    (sptree_insert ptr (bvlSem_Thunk m v) (dataSem_state_refs
                    s))) s)
               | _ -> ((Rerr (Rabort
                 Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
                 ,dataSem_v)semanticPrimitives_result))
          | _ -> ((Rerr (Rabort
            Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
            ,dataSem_v)semanticPrimitives_result))
     | _ -> ((Rerr (Rabort
       Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
       ,dataSem_v)semanticPrimitives_result)`;;

(* HOL4 dataSemScript.sml:1149-1156: the overload do_app_safe, which the
   port expands *)

(* HOL4 dataSemScript.sml:1158-1162: the overload do_app_peak, which the
   port expands *)

let dataSem_do_app_def = new_definition
  `dataSem_do_app op vs (s:('c,'ffi)dataSem_state) =
     if op = clos_Install then dataSem_do_install vs
       (dataSem_state_stack_frame_sizes_fupd (K LN)
       (dataSem_state_stack_max_fupd (K NONE) s)) else if MEM op [clos_IntOp
       clos_Greater; clos_IntOp clos_GreaterEq] then ((Rerr (Rabort
       Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
       ,dataSem_v)semanticPrimitives_result) else match do_space op vs s with
       NONE -> ((Rerr (Rabort
       Rtype_error)):(dataSem_v#('c,'ffi)dataSem_state
       ,dataSem_v)semanticPrimitives_result)
     | SOME s1 -> dataSem_do_app_aux op vs (do_stack op vs (do_lim_safe
       s1 op vs))`;;

let dataSem_get_var_def = new_definition
  `dataSem_get_var v = sptree_lookup v`;;

let get_vars_def,get_vars_ind = define_rec
  `(dataSem_get_vars [] s = SOME []) /\
   (dataSem_get_vars (CONS v vs) s =
         match dataSem_get_var v s with NONE -> NONE
         | SOME x -> (match dataSem_get_vars vs s with NONE -> NONE
                      | SOME xs -> SOME (CONS x xs)))`;;

let set_var_def = new_definition
  `dataSem_set_var v x s = (dataSem_state_locals_fupd (K (sptree_insert v x
  (dataSem_state_locals s))) s)`;;

let dataSem_dec_clock_def = new_definition
  `dataSem_dec_clock s = dataSem_state_clock_fupd (K (dataSem_state_clock s
  - 1)) s`;;

let dataSem_fix_clock_def = new_definition
  `dataSem_fix_clock s (res,s1) = (res,dataSem_state_clock_fupd (K (MIN
  (dataSem_state_clock s) (dataSem_state_clock s1))) s1)`;;

(* fix_clock_IMP[local] *)
let dataSem_fix_clock_IMP = prove
 (`dataSem_fix_clock s x = (res,s1) ==> dataSem_state_clock s1 <=
  dataSem_state_clock s`,
  CHEAT_TAC);;

(* LESS_EQ_dec_clock[local] *)
let dataSem_LESS_EQ_dec_clock = prove
 (`dataSem_state_clock
     r <= dataSem_state_clock (dataSem_dec_clock s) ==>
       dataSem_state_clock r <= dataSem_state_clock s`,
  CHEAT_TAC);;

let flush_state_def = define_general
  `(dataSem_flush_state T (s:('c,'ffi)dataSem_state) =
    dataSem_state_locals_size_fupd (K (SOME 0)) (dataSem_state_stack_fupd
    (K []) (dataSem_state_locals_fupd (K LN) s))) /\
   (dataSem_flush_state F (s:('c,'ffi)dataSem_state) =
    dataSem_state_locals_size_fupd (K (SOME 0)) (dataSem_state_locals_fupd
    (K LN) s))`;;

let call_env_def = new_definition
  `dataSem_call_env args size' (s:('c,'ffi)dataSem_state) =
     let new_stack_max = OPTION_MAP2 MAX (dataSem_state_stack_max s)
                              (OPTION_MAP2 (+) (size_of_stack
                                (dataSem_state_stack s)) size') in let
         stack_safe = the F (OPTION_MAP ((>) (limits_stack_limit
           (dataSem_state_limits s))) new_stack_max) in
           dataSem_state_safe_for_space_fupd (K (dataSem_state_safe_for_space s
           /\ stack_safe)) (dataSem_state_stack_max_fupd (K new_stack_max)
           (dataSem_state_locals_size_fupd (K size') (dataSem_state_locals_fupd
           (K (sptree_fromList args))
       s)))`;;

let push_env_def = define_general
  `(dataSem_push_env env F (s:('c,'ffi)dataSem_state) =
        let stack' = CONS (dataSem_Env (dataSem_state_locals_size s) env)
            (dataSem_state_stack s) in let
            stack_max = OPTION_MAP2 MAX (dataSem_state_stack_max s)
                (size_of_stack stack') in let
            stack_safe = the F (OPTION_MAP ((>) (limits_stack_limit
                (dataSem_state_limits s))) stack_max) in
                dataSem_state_safe_for_space_fupd (K
                (dataSem_state_safe_for_space s /\ stack_safe))
                (dataSem_state_stack_max_fupd (K stack_max)
                (dataSem_state_stack_fupd (K stack') s))) /\
   (dataSem_push_env env T (s:('c,'ffi)dataSem_state) =
       let stack' = CONS (dataSem_Exc (dataSem_state_locals_size s) env
           (dataSem_state_handler s)) (dataSem_state_stack s) in let
           stack_max = OPTION_MAP2 MAX (dataSem_state_stack_max s)
               (size_of_stack stack') in let
           stack_safe = the F (OPTION_MAP ((>) (limits_stack_limit
               (dataSem_state_limits s))) stack_max) in
               dataSem_state_safe_for_space_fupd (K
               (dataSem_state_safe_for_space s /\ stack_safe))
               (dataSem_state_handler_fupd (K (LENGTH (dataSem_state_stack
               s))) (dataSem_state_stack_max_fupd (K stack_max)
               (dataSem_state_stack_fupd (K stack') s))))`;;

let pop_env_def = new_definition
  `dataSem_pop_env (s:('c,'ffi)dataSem_state) =
     match dataSem_state_stack s with (CONS (dataSem_Env ss e) xs) ->
         SOME (dataSem_state_locals_size_fupd (K ss)
           (dataSem_state_stack_fupd (K xs) (dataSem_state_locals_fupd (K e)
           s)))
     | (CONS (dataSem_Exc ss e n) xs) ->
         SOME (dataSem_state_handler_fupd (K n)
           (dataSem_state_locals_size_fupd (K ss) (dataSem_state_stack_fupd (K
           xs) (dataSem_state_locals_fupd (K e) s))))
     | _ -> NONE`;;

let jump_exc_def = new_definition
  `dataSem_jump_exc (s:('c,'ffi)dataSem_state) =
     if dataSem_state_handler s < LENGTH (dataSem_state_stack s) then
       match LASTN (dataSem_state_handler s + 1) (dataSem_state_stack s)
         with CONS (dataSem_Exc ss e n) xs ->
           SOME (dataSem_state_locals_size_fupd (K ss)
             (dataSem_state_stack_fupd (K xs) (dataSem_state_locals_fupd (K e)
             (dataSem_state_handler_fupd (K n) s))))
       | _ -> NONE
     else NONE`;;

let cut_env_def = new_definition
  `dataSem_cut_env (name_set:1 spt) env =
     if sptree_domain name_set SUBSET sptree_domain env then SOME (mk_wf
       (inter env name_set))
     else NONE`;;

let cut_state_def = new_definition
  `dataSem_cut_state names (s:('c,'ffi)dataSem_state) =
     match dataSem_cut_env names (dataSem_state_locals s) with NONE -> NONE
     | SOME env -> SOME (dataSem_state_locals_fupd (K env) s)`;;

let cut_state_opt_def = new_definition
  `dataSem_cut_state_opt names s =
     match names with NONE -> SOME s
     | SOME names -> dataSem_cut_state names s`;;

(* [local] *)
let pop_env_clock = prove
 (`(dataSem_pop_env s = SOME s1) ==> (dataSem_state_clock s1 =
  dataSem_state_clock s)`,
  CHEAT_TAC);;

(* [local] *)
let push_env_clock = prove
 (`dataSem_state_clock
     (dataSem_push_env env b s) = dataSem_state_clock s`,
  CHEAT_TAC);;

let dataSem_find_code_def = define_cases
  `(dataSem_find_code (SOME p) args code ssize =
         match sptree_lookup p code with NONE -> NONE
         | SOME (arity,exp) ->
            if LENGTH args = arity then SOME (args,exp,sptree_lookup p
                ssize)
            else NONE) /\
   (dataSem_find_code NONE args code ssize =
         if args = [] then NONE else match LAST args with dataSem_CodePtr
             loc ->
               (match sptree_lookup loc code with NONE -> NONE
                | SOME (arity,exp) ->
                   if LENGTH args = arity + 1 then SOME (BUTLAST
                       args,exp,sptree_lookup loc ssize)
                   else NONE)
           | other -> NONE)`;;

let isBool_def = new_definition
  `isBool b x2 =
   match x2 with
     dataSem_Block _ tag [] -> (bool_to_tag b = tag)
   | _ -> F`;;

let install_sfs_def = new_definition
  `install_sfs op (s:('c,'ffi)dataSem_state) =
  dataSem_state_safe_for_space_fupd (K (~(op = clos_Install)
  /\ dataSem_state_safe_for_space s)) s`;;
add_simp install_sfs_def;;

let set_vars_def = new_definition
  `dataSem_set_vars ns vs s = (dataSem_state_locals_fupd (K (sptree_union
  (fromAList (ZIP ns vs)) (dataSem_state_locals s))) s)`;;

let dataSem_fix_clock_IMP =
  try prove
   (`!s x res s1. dataSem_fix_clock s x = (res,s1)
                  ==> dataSem_state_clock s1 <= dataSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; dataSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "dataSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "dataSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\ndataSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl dataSem_fix_clock_IMP <> `T` then
  cake_term_facts := dataSem_fix_clock_IMP :: (!cake_term_facts);;

(* the clauses in two quotations: dest is num and (num option); ret is ((num
   # num_set) option) and ((num list # num_set) option), which one quotation
   cannot typecheck *)
let dataSem_evaluate_def,dataSem_evaluate_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(dataSem_evaluate (data_Skip,(s:('c,'ffi)dataSem_state)) = (NONE,s)) /\
    (dataSem_evaluate (data_Move dest src,s) =
         match dataSem_get_var src (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME v -> (NONE,dataSem_set_var dest v s)) /\
    (dataSem_evaluate (data_Assign dest op args names_opt,s) =
         if op_requires_names op = IS_NONE names_opt then
           (SOME (Rerr (Rabort Rtype_error)),s)
         else match dataSem_get_vars args (dataSem_state_locals s) with
             NONE -> (SOME (Rerr (Rabort Rtype_error)),s)
           | SOME xs ->
               (match dataSem_cut_state_opt names_opt s with NONE -> (SOME
                   (Rerr (Rabort Rtype_error)),s)
               | SOME s ->
                   (match dataSem_do_app op xs s with Rerr e -> (SOME (Rerr
                       e),dataSem_flush_state T (install_sfs op s))
                   | Rval (v,s) ->
                       (NONE,dataSem_set_var dest v (install_sfs op
                           s))))) /\
    (dataSem_evaluate (data_Tick,s) =
         if dataSem_state_clock s = 0 then (SOME (Rerr (Rabort
             Rtimeout_error)),dataSem_flush_state T s)
                        else (NONE,dataSem_dec_clock s)) /\
    (dataSem_evaluate (data_MakeSpace k names,s) =
         match dataSem_cut_env names (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME env -> (NONE,add_space (dataSem_state_locals_fupd (K
             env) s) k)) /\
    (dataSem_evaluate (data_Raise n,s) =
         match dataSem_get_var n (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME x ->
           (match dataSem_jump_exc s with NONE -> (SOME (Rerr (Rabort
               Rtype_error)),s)
            | SOME s -> (SOME (Rerr (Rraise x)),s))) /\
    (dataSem_evaluate (data_Return ns,s) =
         match dataSem_get_vars ns (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME xs -> (SOME (Rval xs),dataSem_flush_state F s)) /\
    (dataSem_evaluate (data_Seq c1 c2,s) =
         let (res,s1) = dataSem_fix_clock s (dataSem_evaluate (c1,s)) in
           if res = NONE then dataSem_evaluate (c2,s1) else (res,s1)) /\
    (dataSem_evaluate (data_If n c1 c2,s) =
         match dataSem_get_var n (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         |
           // no time stamp
           SOME x -> if isBool T x then dataSem_evaluate (c1,s) else if
               isBool F x then dataSem_evaluate (c2,s) else (SOME (Rerr
               (Rabort Rtype_error)),s)) /\
    (dataSem_evaluate (data_Force ret loc src,s) =
         match dataSem_get_var src (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME thunk_v ->
           (match dataSem_dest_thunk thunk_v (dataSem_state_refs s) with
               dataSem_BadRef -> (SOME (Rerr (Rabort Rtype_error)),s)
            | dataSem_NotThunk -> (SOME (Rerr (Rabort Rtype_error)),s)
            | dataSem_IsThunk Evaluated v ->
              (match ret with NONE -> (SOME (Rval [v]),dataSem_flush_state
                  F s)
               | SOME (dest,names) ->
                 (match dataSem_cut_env names (dataSem_state_locals s) with
                     NONE -> (SOME (Rerr (Rabort Rtype_error)),s)
                  | SOME env -> (NONE,dataSem_set_var dest v
                      (dataSem_state_locals_fupd (K env) s))))
            | dataSem_IsThunk NotEvaluated f ->
               (match dataSem_find_code (SOME loc) [thunk_v; f]
                   (dataSem_state_code s) (dataSem_state_stack_frame_sizes s)
                   with NONE -> (SOME (Rerr (Rabort Rtype_error)),s)
                | SOME (args1,prog,ss) ->
                  (match ret with NONE ->
                      (if dataSem_state_clock s = 0 then
                         (SOME (Rerr (Rabort
                             Rtimeout_error)),dataSem_state_locals_fupd (K LN)
                             (dataSem_state_stack_fupd (K [])
                              s))
                       else (match dataSem_evaluate (prog,dataSem_call_env
                           args1 ss (dataSem_dec_clock s)) with (NONE,s) ->
                           (SOME (Rerr (Rabort Rtype_error)),s)
                          | (SOME res,s) -> (SOME res,s)))
                   | SOME (dest,names) ->
                     (match dataSem_cut_env names (dataSem_state_locals s)
                         with NONE -> (SOME (Rerr (Rabort Rtype_error)),s)
                      | SOME env ->
                          (let s1 = dataSem_call_env args1 ss
                              (dataSem_push_env env F (dataSem_dec_clock s)) in
                            if dataSem_state_clock s = 0 then
                              (SOME (Rerr (Rabort
                                  Rtimeout_error)),dataSem_state_locals_fupd (K
                                  LN) (dataSem_state_stack_fupd (K [])
                              s1))
                            else (match dataSem_fix_clock s1
                                (dataSem_evaluate (prog,s1)) with (SOME (Rval
                                xs),s2) ->
                              (if LENGTH xs = 1 then
                              match dataSem_pop_env s2 with NONE -> (SOME
                                  (Rerr (Rabort Rtype_error)),s2)
                              | SOME s1 -> (NONE,dataSem_set_var dest (HD
                                  xs) s1)
                              else (SOME (Rerr (Rabort Rtype_error)),s2))
                              | (NONE,s) -> (SOME (Rerr (Rabort
                                  Rtype_error)),s)
                              | res -> res)))))))`;
   `dataSem_evaluate (data_Call ret dest args handler,s) =
         match dataSem_get_vars args (dataSem_state_locals s) with NONE ->
             (SOME (Rerr (Rabort Rtype_error)),s)
         | SOME xs ->
           (match dataSem_find_code dest xs (dataSem_state_code s)
               (dataSem_state_stack_frame_sizes s) with NONE -> (SOME (Rerr
               (Rabort Rtype_error)),s)
            | SOME (args1,prog,ss) ->
              (match ret with NONE ->
                 // tail call
                 if handler = NONE then
                   if dataSem_state_clock s = 0 then (SOME (Rerr (Rabort
                       Rtimeout_error)),
                         dataSem_flush_state T s)
                   else (match dataSem_evaluate (prog,dataSem_call_env
                       args1 ss (dataSem_dec_clock s)) with (NONE,s) -> (SOME
                       (Rerr (Rabort Rtype_error)),s)
                      | (SOME res,s) -> (SOME res,s))
                   else (SOME (Rerr (Rabort Rtype_error)),s)
               | SOME (ns,names) ->
                 // returning call, returns into var n
                 (if ~(ALL_DISTINCT ns) then (SOME (Rerr (Rabort
                     Rtype_error)),s) else (match dataSem_cut_env names
                     (dataSem_state_locals s) with NONE -> (SOME (Rerr (Rabort
                     Rtype_error)),s)
                  | SOME env ->
                    (let s1 = dataSem_call_env args1 ss
                            (dataSem_push_env env (IS_SOME handler)
                                (dataSem_dec_clock s)) in if
                                dataSem_state_clock s = 0 then (SOME (Rerr
                                (Rabort
                                Rtimeout_error)),dataSem_state_locals_fupd (K
                                LN) (dataSem_state_stack_fupd (K [])
                            s1))
                       else (match dataSem_fix_clock s1 (dataSem_evaluate
                           (prog,s1)) with (SOME (Rval xs),s2) ->
                              (if LENGTH xs = LENGTH ns then
                              (match dataSem_pop_env s2 with NONE -> (SOME
                                  (Rerr (Rabort Rtype_error)),s2)
                              | SOME s1 -> (NONE,dataSem_set_vars ns xs
                                  s1))
                              else (SOME (Rerr (Rabort Rtype_error)),s2))
                             | (SOME (Rerr (Rraise x)),s2) ->
                              (
                              // if handler is present, then handle exc
                              match handler with NONE -> (SOME (Rerr
                                  (Rraise x)),s2)
                              | SOME (n,h) -> dataSem_evaluate
                                  (h,dataSem_set_var n x s2))
                             | (NONE,s) -> (SOME (Rerr (Rabort
                                 Rtype_error)),s)
                             | res -> res))))))`];;

(* HOL4 dataSemScript.sml:1497: ML code, not ported *)

let evaluate_safe_def = new_definition
  `evaluate_safe c s = let (x,s1) = dataSem_evaluate (c,s) in
  dataSem_state_safe_for_space s1`;;

let evaluate_peak_def = new_definition
  `evaluate_peak c s = let (x,s1) = dataSem_evaluate (c,s) in
  dataSem_state_peak_heap_length s1`;;

(* We prove that the clock never increases. *)

(* HOL4 dataSemScript.sml:1511-1517: HOL4 computes this statement *)
(* case_eq_thms *)
let dataSem_case_eq_thms = prove
 (`((match (p:'b#'c) with (y1,y2) -> (f18:'b->'c->'a) y1 y2) = (v:'a) <=>
  (?(x9:'b) (y:'c). p = (x9,y) /\ f18 x9 y = v)) /\ ((if (x8:bool) then
  (t1:'a) else (t2:'a)) = v <=> (x8 <=> T) /\ t1 = v \/ (x8 <=> F) /\ t2 = v)
  /\ ((match (x7:'a list) with [] -> (v2:'b) | (CONS y1 y2) -> (f17:'a->'a
  list->'b) y1 y2) = (v3:'b) <=> x7 = [] /\ v2 = v3 \/ (?(a:'a) (l1:'a list).
  x7 = CONS a l1 /\ f17 a l1 = v3)) /\ ((match (x6:'a option) with NONE -> v2
  | SOME y1 -> (f16:'a->'b) y1) = v3 <=> x6 = NONE /\ v2 = v3 \/ (?(a:'a). x6
  = SOME a /\ f16 a = v3)) /\ ((match (x5:clos_op) with clos_Label y1 ->
  (f15:num->'a) y1 | clos_FFI y1 -> (f13:mlstring->'a) y1 | clos_IntOp y1 ->
  (f22:clos_int_op->'a) y1 | clos_WordOp y1 -> (f32:clos_word_op->'a) y1 |
  clos_BlockOp y1 -> (f41:block_op->'a) y1 | clos_GlobOp y1 ->
  (f5:glob_op->'a) y1 | clos_MemOp y1 -> (f6:clos_mem_op->'a) y1 |
  clos_Install -> v | clos_ThunkOp y1 -> (f7:ast_thunk_op->'a) y1) = (v':'a)
  <=> (?(n:num). x5 = clos_Label n /\ f15 n = v') \/ (?(m1:mlstring). x5 =
  clos_FFI m1 /\ f13 m1 = v') \/ (?(i1:clos_int_op). x5 = clos_IntOp i1
  /\ f22 i1 = v') \/ (?(w:clos_word_op). x5 = clos_WordOp w /\ f32 w = v') \/
  (?(b1:block_op). x5 = clos_BlockOp b1 /\ f41 b1 = v') \/ (?(g:glob_op). x5
  = clos_GlobOp g /\ f5 g = v') \/ (?(m:clos_mem_op). x5 = clos_MemOp m /\ f6
  m = v') \/ x5 = clos_Install /\ v = v' \/ (?(t3:ast_thunk_op). x5 =
  clos_ThunkOp t3 /\ f7 t3 = v')) /\ ((match (x4:dataSem_v) with
  dataSem_Number y1 -> (f14:int->'a) y1 | dataSem_Word64 y1 -> (f12:64
  word->'a) y1 | dataSem_Block y1 y2 y3 -> (f21:num->num->dataSem_v list->'a)
  y1 y2 y3 | dataSem_CodePtr y1 -> (f31:num->'a) y1 | dataSem_RefPtr y1 y2 ->
  (f4:bool->num->'a) y1 y2) = v <=> (?(i:int). x4 = dataSem_Number i /\ f14 i
  = v) \/ (?(c:64 word). x4 = dataSem_Word64 c /\ f12 c = v) \/ (?(n0:num)
  (n:num) (l2:dataSem_v list). x4 = dataSem_Block n0 n l2 /\ f21 n0 n l2 = v)
  \/ (?(n:num). x4 = dataSem_CodePtr n /\ f31 n = v) \/ (?(b:bool) (n:num).
  x4 = dataSem_RefPtr b n /\ f4 b n = v)) /\ ((match (x3:'a bvlSem_ref) with
  bvlSem_ValueArray y1 -> (f10:'a list->'b) y1 | bvlSem_ByteArray y1 y2 ->
  (f11:bool->(8 word) list->'b) y1 y2 | bvlSem_Thunk y1 y2 ->
  (f2:thunk_mode->'a->'b) y1 y2 | bvlSem_MutBlock y1 y2 y3 y4 y5 ->
  (f3:num->bool->'a list->'a->'a list->'b) y1 y2 y3 y4 y5) = v2 <=> (?(l1:'a
  list). x3 = bvlSem_ValueArray l1 /\ f10 l1 = v2) \/ (?(b:bool) (l:(8 word)
  list). x3 = bvlSem_ByteArray b l /\ f11 b l = v2) \/ (?(t:thunk_mode)
  (a:'a). x3 = bvlSem_Thunk t a /\ f2 t a = v2) \/ (?(n:num) (b:bool) (l1:'a
  list) (a:'a) (l0:'a list). x3 = bvlSem_MutBlock n b l1 a l0 /\ f3 n b l1 a
  l0 = v2)) /\ ((match (x2:word_size) with ast_W8 -> (v0:'a) | ast_W64 ->
  (v1:'a)) = v <=> x2 = ast_W8 /\ v0 = v \/ x2 = ast_W64 /\ v1 = v)
  /\ ((match (x1:eq_result) with Eq_val y1 -> (f9:bool->'a) y1 |
  Eq_type_error -> v) = v' <=> (?(b:bool). x1 = Eq_val b /\ f9 b = v') \/ x1
  = Eq_type_error /\ v = v') /\ ((match (x:'ffi ffi_ffi_result) with
  FFI_return y1 y2 -> (f:'ffi ffi_state->(8 word) list->'a) y1 y2 | FFI_final
  y1 -> (f1:final_event->'a) y1) = v <=> (?(f8:'ffi ffi_state) (l:(8 word)
  list). x = FFI_return f8 l /\ f f8 l = v) \/ (?(f':final_event). x =
  FFI_final f' /\ f1 f' = v))`,
  CHEAT_TAC);;

let do_stack_clock = prove
 (`dataSem_state_clock
      (do_stack op args s1) = dataSem_state_clock s1`,
  CHEAT_TAC);;

let do_app_clock = prove
 (`(dataSem_do_app op args s1 = Rval (res,s2)) ==> dataSem_state_clock s2 <=
  dataSem_state_clock s1`,
  CHEAT_TAC);;

(* [local] *)
let set_vars_clock = prove
 (`dataSem_state_clock
     (dataSem_set_vars ns vs s) = dataSem_state_clock s`,
  CHEAT_TAC);;
add_simp set_vars_clock;;

(* evaluate_clock *)
let dataSem_evaluate_clock = prove
 (`!xs s1 vs s2. (dataSem_evaluate (xs,s1) = (vs,s2)) ==> dataSem_state_clock
  s2 <= dataSem_state_clock s1`,
  CHEAT_TAC);;

(* fix_clock_evaluate *)
let dataSem_fix_clock_evaluate = prove
 (`dataSem_fix_clock s (dataSem_evaluate (xs,s)) = dataSem_evaluate (xs,s)`,
  CHEAT_TAC);;

(* Finally, we remove fix_clock from the induction and definition theorems. *)

(* [compute,allow_rebind] *)
let dataSem_evaluate_def =
  REWRITE_RULE [dataSem_fix_clock_evaluate] dataSem_evaluate_def;;

(* [allow_rebind] *)
let dataSem_evaluate_ind =
  REWRITE_RULE [dataSem_fix_clock_evaluate] dataSem_evaluate_ind;;

(* observational semantics *)

let dataSem_initial_state_def = new_definition
  `dataSem_initial_state ffi code coracle cc stamps lims ss k =
  mk_dataSem_state LN (SOME 0) [] (SOME 1) ss NONE 0 LN cc k code ffi 0 (if
  stamps then SOME 0 else NONE) lims (if stamps then T else F) 0 coracle`;;

let dataSem_semantics_def = new_definition
  `dataSem_semantics init_ffi code coracle cc lims ss start' =
   let p = data_Call NONE (SOME start') [] NONE in
   let init = dataSem_initial_state init_ffi code coracle cc T lims ss in
     if ?k. match FST (dataSem_evaluate (p,init k)) with SOME (Rerr e) ->
       ~(e = Rabort Rtimeout_error) /\ (!f. ~(e = Rabort (Rffi_error f)))
              | NONE -> T | _ -> F then ffi_Fail
     else match some (\res.
       ?k s r outcome.
         dataSem_evaluate (p,init k) = (SOME r,s) /\
         (match r with Rerr (Rabort (Rffi_error e)) -> outcome =
           ffi_FFI_outcome e
          | Rval _ -> outcome = ffi_Success
          | _ -> F) /\
         res = ffi_Terminate outcome (ffi_state_io_events (dataSem_state_ffi
           s))) with SOME res -> res
      | NONE ->
        ffi_Diverge
          (build_lprefix_lub
            (IMAGE (\k. fromList (ffi_state_io_events (dataSem_state_ffi
              (SND (dataSem_evaluate (p,init k)))))) UNIV))`;;

let data_lang_safe_for_space_def = new_definition
  `data_lang_safe_for_space init_ffi code (lims:limits) (ss:num spt) start' =
     (!ck.
       let p = data_Call NONE (SOME start') [] NONE in
       let init = dataSem_initial_state init_ffi code ARB ARB T lims ss in
       let (res,s) = dataSem_evaluate (p,((init ck):(1,'ffi)dataSem_state))
         in dataSem_state_safe_for_space
         s)`;;

let compute_limits_def = new_definition
  `compute_limits len_bits a64 fpops fptops stack_heap_limit =
      mk_limits (SND stack_heap_limit) len_bits (FST stack_heap_limit)
        a64 fpops fptops`;;

(* clean up *)

(* HOL4 dataSemScript.sml:1660: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
