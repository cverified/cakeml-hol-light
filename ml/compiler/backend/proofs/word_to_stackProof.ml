(* ======================================================== *)
(*  word_to_stackProof: ported from HOL4's
    compiler/backend/proofs/word_to_stackProofScript.sml
    A proof theory about word_to_stack.ml, with 18 definitions and
    364 theorems.  Needed by backendProof.ml and
    stack_to_labProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for word_to_stack
*)

needs "basis/pure/mllist.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/backend_common.ml";;
(* for word_add_carry_def *)
needs "compiler/backend/reg_alloc/parmove.ml";;
needs "compiler/backend/reg_alloc/reg_alloc.ml";;
needs "compiler/backend/semantics/stackProps.ml";;
(* for extract_labels *)
needs "compiler/backend/semantics/stackSem.ml";;
needs "compiler/backend/semantics/wordConvs.ml";;
needs "compiler/backend/semantics/wordProps.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/backend/stackLang.ml";;
(* for list_Seq *)
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_to_stack.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/bitstring.ml";;
needs "lib/byte.ml";;
needs "lib/pegexec.ml";;
needs "lib/sorting.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/semanticsProps.ml";;
(* for extend_with_resource_limit *)

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "word_to_stackProof"
  ["backend_common"; "mllist"; "semanticsProps"; "stackLang"; "stackProps";
   "stackSem"; "wordProps"; "wordSem"; "word_to_stack"];;

let _ = do_list hide_constant ["GC"; "cf"; "concl"; "every"; "fv"; "rand"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code";
   "memory","memory";
   "oracle","ag32Bootstrap_oracle";
   "oracle","arm8Bootstrap_oracle";
   "oracle","x64Bootstrap_oracle";
   "oracle","x64_32Bootstrap_oracle"];;

(* Set up ML bindings *)
(* HOL4 word_to_stackProofScript.sml:18-20: ML code, not ported *)

(* HOL4 word_to_stackProofScript.sml:31-32: ML code, not ported *)
(* HOL4 word_to_stackProofScript.sml:33: the type abbreviation state, which
   the port expands *)
(* HOL4 word_to_stackProofScript.sml:34-35: the overload word_cmp, which the
   port expands *)

(* HOL4 word_to_stackProofScript.sml:37: the ML values that the definitions
   below antiquote *)

(* HOL4 word_to_stackProofScript.sml:39-40: the ML values that the
   definitions below antiquote *)

let StackHandlerArgs_F = prove
 (`StackHandlerArgs F dest arg_count (k,f,f') =
     StackArgs dest arg_count (k,f + 3,f' + 3)`,
  CHEAT_TAC);;

let PushHandler_F = prove
 (`PushHandler F l1 l2 (k,f,f') =
     stack_Seq (stack_StackAlloc 3)
    (stack_Seq (stack_Inst (asm_Const k (n2w 1)))
    (stack_Seq (stack_StackStore k 0)
    (stack_Seq (stack_LocValue k l1 l2)
    (stack_Seq (stack_StackStore k 1)
    (stack_Seq (stack_Get k Handler)
    (stack_Seq (stack_StackStore k 2)
    (stack_Seq stack_Skip
    (stack_Seq (stack_StackGetSize k)
         (stack_Set Handler k)))))))))`,
  CHEAT_TAC);;

let PopHandler_F = prove
 (`PopHandler F (k,f,f') prog =
     stack_Seq (stack_StackLoad k 2)
    (stack_Seq (stack_Set Handler k)
    (stack_Seq (stack_StackFree 3) prog))`,
  CHEAT_TAC);;

let raise_stub_F = prove
 (`raise_stub F k =
     stack_Seq (stack_Get k Handler)
    (stack_Seq (stack_StackSetSize k)
    (stack_Seq stack_Skip
    (stack_Seq (stack_StackLoad k 2)
    (stack_Seq (stack_Set Handler k)
    (stack_Seq (stack_StackLoad k 1)
    (stack_Seq (stack_StackFree 3)
         (stack_Raise k)))))))`,
  CHEAT_TAC);;

let copy_ret_F = prove
 (`copy_ret F is_handle (k,f,f') vs kont =
     let n = num_stack_ret k vs in
     if n = 0 then kont
     else stack_Seq (copy_ret_aux k (if is_handle then f + 3 else f) n)
              (SeqStackFree n kont)`,
  CHEAT_TAC);;

(* TODO: move to word/stackProps? *)
let set_var_swap = prove
 (`~(a = a') ==> stackSem_set_var a b (stackSem_set_var a' b' c) =
  stackSem_set_var a' b' (stackSem_set_var a b c)`,
  CHEAT_TAC);;

let set_var_swap_word = prove
 (`~(a = a') ==> wordSem_set_var a b (wordSem_set_var a' b' c) =
  wordSem_set_var a' b' (wordSem_set_var a b c)`,
  CHEAT_TAC);;

let set_var_cancel = prove
 (`stackSem_set_var a b (stackSem_set_var a b' t) = stackSem_set_var a b t`,
  CHEAT_TAC);;

let set_var_cancel_word = prove
 (`wordSem_set_var a b (wordSem_set_var a b' s) = wordSem_set_var a b s`,
  CHEAT_TAC);;

(* get_var_set_var *)
let word_to_stackProof_get_var_set_var = prove
 (`stackSem_get_var k (stackSem_set_var k v st) = SOME v`,
  CHEAT_TAC);;
add_simp word_to_stackProof_get_var_set_var;;

let state_with_const = prove
 (`(stackSem_state_clock_fupd (K (stackSem_state_clock t)) t) =
  (t:('a,'c,'ffi)stackSem_state)`,
  CHEAT_TAC);;
add_simp state_with_const;;

let set_store_set_var = prove
 (`stackSem_set_store a b (stackSem_set_var c d e) = stackSem_set_var c d
  (stackSem_set_store a b e)`,
  CHEAT_TAC);;

(* Move to props END *)

(* TODO delete *)
let DROP_DROP_EQ = prove
 (`!n m xs. DROP m (DROP n xs) = DROP (m + n) xs`,
  CHEAT_TAC);;

(* [local] *)
let TAKE_TAKE_MIN = prove
 (`!xs m n. TAKE n (TAKE m xs) = TAKE (MIN m n) xs`,
  CHEAT_TAC);;

(* [local] *)
let TAKE_DROP_EQ = prove
 (`!xs n m. TAKE m (DROP n xs) = DROP n (TAKE (m + n) xs)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_TAKE_NIL = prove
 (`DROP n (TAKE n xs) = []`,
  CHEAT_TAC);;

(* delete END *)

let MAX_LIST_GENLIST_evens = prove
 (`!n. MAX_LIST (list_of_seq (\x. 2 * x) n) = 2 * (n - 1)`,
  CHEAT_TAC);;

let MAX_LIST_GENLIST_evens2 = prove
 (`!n. MAX_LIST (list_of_seq (\x. 2 * (x + 1)) n) = 2 * n`,
  CHEAT_TAC);;

(*misc word stuff*)

(* word_or_eq_0[local] *)
let word_to_stackProof_word_or_eq_0 = prove
 (`((w || v) = (n2w 0)) <=> (w = (n2w 0)) /\ (v = (n2w 0))`,
  CHEAT_TAC);;

(* shift_shift_lemma[local] *)
let word_to_stackProof_shift_shift_lemma = prove
 (`~(word_msb w) ==> (w << 1 >>> 1 = w)`,
  CHEAT_TAC);;

let word_shift_or_1 = prove
 (`(n << 1) || (n2w 1) = (n << 1) + (n2w 1)`,
  CHEAT_TAC);;
(*misc word_stuff end*)

(* TODO figure a normal form.
  Should set_store be pushed out always?*)
(* [local] *)
let push_env_set_store = prove
 (`wordSem_push_env env (NONE:(num#'a word_prog#num#num) option)
  (wordSem_set_store AllocSize (word_Word c) s) =
     wordSem_set_store AllocSize (word_Word c) (wordSem_push_env env
       ((NONE:(num#'a word_prog#num#num) option)) s)`,
  CHEAT_TAC);;

(* [local] *)
let LASTN_LENGTH_ID2 = prove
 (`!stack' x.
   (x + 1 = LENGTH stack') ==>
   LASTN (x + 1) stack' = CONS (HD stack') (LASTN x stack')`,
  CHEAT_TAC);;

(* [local] *)
let LASTN_MORE = prove
 (`!ls n.
   ~(n < LENGTH ls) ==> LASTN n ls = ls`,
  CHEAT_TAC);;

(*Equality theorems available if n ≤ LENGTH ls*)
(* [local] *)
let LASTN_LENGTH_BOUNDS = prove
 (`!n ls.
   let xs = LASTN n ls in
   LENGTH xs <= n /\
   LENGTH xs <= LENGTH ls`,
  CHEAT_TAC);;

(* [local] *)
let LASTN_CONS_ID = prove
 (`n = LENGTH ls ==>
   LASTN (SUC n) (CONS frame ls) = (CONS frame ls)`,
  CHEAT_TAC);;

(*Strengthened version of LASTN_DROP after change to make it total*)
(* [local] *)
let LASTN_DROP2 = prove
 (`!l n.
   LASTN n l = DROP (LENGTH l - n) l`,
  CHEAT_TAC);;

(* [local] *)
let EVERY_IMP_EVERY_LASTN = prove
 (`!xs ys P. ALL P xs /\ LASTN n xs = ys ==> ALL P ys`,
  CHEAT_TAC);;

(* [local] *)
let LASTN_HD = prove
 (`!ls x.
   x <= LENGTH ls ==>
   HD (LASTN x ls) =
   EL (LENGTH ls - x) ls`,
  CHEAT_TAC);;

let LLOOKUP_TAKE = prove
 (`n < f ==>
   (\l n. oEL n l) (TAKE f xs) (n) = (\l n. oEL n l) xs (n)`,
  CHEAT_TAC);;
(* TODO: many things in this file need moving *)

(* HOL4 word_to_stackProofScript.sml:317: ML code, not ported *)

let index_list_def,index_list_ind = define_rec
  `(index_list [] n = []) /\
   (index_list (CONS x xs) n = CONS (n + LENGTH xs,x) (index_list xs n))`;;

let LENGTH_index_list = prove
 (`!l n. LENGTH (index_list l n) = LENGTH l`,
  CHEAT_TAC);;

let EL_index_list = prove
 (`!xs i. i < LENGTH xs ==>
          (EL i (index_list xs k) = ((k + LENGTH xs) - i - 1,EL i xs))`,
  CHEAT_TAC);;

let EL_index_list2 = prove
 (`!xs i. i < LENGTH xs ==>
           (EL i (index_list xs k) = ((k + LENGTH xs) - (i + 1),EL i xs))`,
  CHEAT_TAC);;

let MAP_SND_index_list = prove
 (`!xs k. MAP SND (index_list xs k) = xs`,
  CHEAT_TAC);;

(*TODO This should use GENLIST instead of MAP _ (COUNT_LIST _)*)
let MAP_FST_index_list = prove
 (`!xs k. MAP FST (index_list xs k) = REVERSE (MAP ((+) k) (COUNT_LIST
  (LENGTH xs)))`,
  CHEAT_TAC);;

(*TODO This should use GENLIST instead of MAP _ (COUNT_LIST _)*)
let index_list_eq_ZIP = prove
 (`index_list xs k = ZIP (REVERSE (MAP ((+) k) (COUNT_LIST (LENGTH xs)))) xs`,
  CHEAT_TAC);;

(*MEM to an EL characterization for index lists*)
(* [local] *)
let MEM_index_list_LIM = prove
 (`!ls n v k.
   MEM (n,v) (index_list ls k) ==>
   n - k < LENGTH ls`,
  CHEAT_TAC);;

(* [local] *)
let MEM_index_list_EL = prove
 (`!ls n v.
   MEM (n,v) (index_list ls k) ==>
   EL (LENGTH ls - (n - k + 1)) ls = v`,
  CHEAT_TAC);;

let ALOOKUP_index_list = prove
 (`!ls n.
   n < LENGTH ls + k ==>
   ALOOKUP (index_list ls k) n =
   (\l n. oEL n l) ls ((LENGTH ls + k) - (n + 1))`,
  CHEAT_TAC);;

let IMP_filter_bitmap_EQ_SOME_NIL = prove
 (`!xs ys zs.
     (LENGTH xs = LENGTH ys) /\
     zs = MAP FST (FILTER SND (ZIP ys xs)) ==>
     (filter_bitmap xs ys = SOME (zs,[]))`,
  CHEAT_TAC);;

let filter_bitmap_length = prove
 (`!bs ls xs ys.
   filter_bitmap bs ls = SOME (xs,ys) ==>
   LENGTH xs <= LENGTH bs`,
  CHEAT_TAC);;

let filter_bitmap_length_input = prove
 (`!xs ys ls. filter_bitmap xs ys = SOME ls ==> LENGTH xs <= LENGTH ys`,
  CHEAT_TAC);;

let filter_bitmap_MAP_IMP = prove
 (`!ys xs l.
    filter_bitmap ys (MAP SND xs) = SOME (MAP SND l,[]) /\
    filter_bitmap ys (MAP FST xs) = SOME (MAP FST l,[]) ==>
    filter_bitmap ys xs = SOME (l,[])`,
  CHEAT_TAC);;

let filter_bitmap_IMP_MAP_SND = prove
 (`!ys xs l.
     filter_bitmap ys xs = SOME (l,[]) ==>
     filter_bitmap ys (MAP SND xs) = SOME (MAP SND l,[])`,
  CHEAT_TAC);;

let filter_bitmap_IMP_MAP_FST = prove
 (`!ys xs l.
     filter_bitmap ys xs = SOME (l,[]) ==>
     filter_bitmap ys (MAP FST xs) = SOME (MAP FST l,[])`,
  CHEAT_TAC);;

let filter_bitmap_TAKE_LENGTH_IMP = prove
 (`!h5 x4 l.
     filter_bitmap h5 (TAKE (LENGTH h5) x4) = SOME (MAP SND l,[]) ==>
     filter_bitmap h5 x4 = SOME (MAP SND l,DROP (LENGTH h5) x4)`,
  CHEAT_TAC);;

let filter_bitmap_lemma = prove
 (`filter_bitmap h5 (index_list (TAKE (LENGTH h5) x4) k) = SOME (l,[]) ==>
   filter_bitmap h5 x4 = SOME (MAP SND l,DROP (LENGTH h5) x4)`,
  CHEAT_TAC);;

let filter_bitmap_MEM = prove
 (`!b ls ls' x.
   filter_bitmap b ls = SOME (ls',[]) /\
   MEM x ls' ==> MEM x ls`,
  CHEAT_TAC);;

let TAKE_LUPDATE = prove
 (`!xs n x i. TAKE n (LUPDATE x i xs) = LUPDATE x i (TAKE n xs)`,
  CHEAT_TAC);;
add_simp TAKE_LUPDATE;;

(* [local] *)
let DROP_LUPDATE_lemma1 = prove
 (`!xs n m h. n <= m ==>
                DROP n (LUPDATE h m xs) = LUPDATE h (m - n) (DROP n xs)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_LUPDATE_lemma2 = prove
 (`!xs n m h. m < n ==> DROP n (LUPDATE h m xs) = DROP n xs`,
  CHEAT_TAC);;

(* DROP_LUPDATE *)
let word_to_stackProof_DROP_LUPDATE = prove
 (`!n h m xs.
      DROP n (LUPDATE h m xs) =
      if m < n then DROP n xs else LUPDATE h (m - n) (DROP n xs)`,
  CHEAT_TAC);;

(* MIN_ADD[local] *)
let word_to_stackProof_MIN_ADD = prove
 (`MIN m1 m2 + n = MIN (m1 + n) (m2 + n)`,
  CHEAT_TAC);;

let list_LUPDATE_def,list_LUPDATE_ind = define_rec
  `(list_LUPDATE [] n ys = ys) /\
   (list_LUPDATE (CONS x xs) n ys = list_LUPDATE xs (n + 1) (LUPDATE x n
    ys))`;;

let LENGTH_list_LUPDATE = prove
 (`!xs n ys. LENGTH (list_LUPDATE xs n ys) = LENGTH ys`,
  CHEAT_TAC);;
add_simp LENGTH_list_LUPDATE;;

let TAKE_list_LUPDATE = prove
 (`!ys xs n i. TAKE n (list_LUPDATE ys i xs) = list_LUPDATE ys i (TAKE n xs)`,
  CHEAT_TAC);;
add_simp TAKE_list_LUPDATE;;

(* [local] *)
let LLOOKUP_list_LUPDATE_IGNORE = prove
 (`!xs i n ys.
       i + LENGTH xs <= n ==>
       (\l n. oEL n l) (list_LUPDATE xs i ys) n = (\l n. oEL n l) ys n`,
  CHEAT_TAC);;

(* [local] *)
let DROP_list_LUPDATE = prove
 (`!ys n m xs.
       n <= m ==>
       DROP n (list_LUPDATE ys m xs) =
       list_LUPDATE ys (m - n) (DROP n xs)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_list_LUPDATE_IGNORE = prove
 (`!xs i ys n.
       LENGTH xs + i <= n ==>
       DROP n (list_LUPDATE xs i ys) = DROP n ys`,
  CHEAT_TAC);;

let list_LUPDATE_NIL = prove
 (`!xs i. list_LUPDATE xs i [] = []`,
  CHEAT_TAC);;
add_simp list_LUPDATE_NIL;;

(* [local] *)
let LUPDATE_TAKE_LEMMA = prove
 (`!xs n w. LUPDATE w n xs = APPEND (TAKE n xs) (LUPDATE w 0 (DROP n xs))`,
  CHEAT_TAC);;

let list_LUPDATE_TAKE_DROP = prove
 (`!xs (ys:'a list) n.
       list_LUPDATE xs n ys = APPEND (TAKE n ys) (list_LUPDATE xs 0 (DROP
         n ys))`,
  CHEAT_TAC);;

let list_LUPDATE_0_CONS = prove
 (`!xs x ys y. list_LUPDATE (CONS x xs) 0 (CONS y ys) = CONS x (list_LUPDATE
  xs 0 ys)`,
  CHEAT_TAC);;
add_simp list_LUPDATE_0_CONS;;

let list_LUPDATE_APPEND = prove
 (`!xs ys zs.
      LENGTH xs = LENGTH ys ==> (list_LUPDATE xs 0 (APPEND ys zs) = APPEND
        xs zs)`,
  CHEAT_TAC);;

(* move to stackProps? *)

(* [local] *)
let DIV_ADD_1 = prove
 (`0 < d ==> (m DIV d + 1 = (m + d) DIV d)`,
  CHEAT_TAC);;

(* [local] *)
let LENGTH_word_list_lemma = prove
 (`!xs d. 0 < d ==> (LENGTH (word_to_stack_word_list xs d) = (LENGTH xs - 1)
  DIV d + 1)`,
  CHEAT_TAC);;

let LENGTH_word_list = prove
 (`!xs d. LENGTH (word_to_stack_word_list xs d) =
           if d = 0 then 1 else (LENGTH xs - 1) DIV d + 1`,
  CHEAT_TAC);;

(* move to wordProps? *)

(* [local] *)
let list_rearrange_I = prove
 (`(list_rearrange I = I)`,
  CHEAT_TAC);;

(* state relation *)

(*Abstracts a stackLang stack w.r.t. wordLang's
  Note: requires assumption on dimindex(:'a) stated in state_rel *)
let abs_stack_def,abs_stack_ind = assume_definition_rec
  "termination (CHEAT_TAC)"
  `abs_stack bitmaps x2 stack' x4 =
     match (bitmaps,x2,stack',x4) with
       ((bitmaps:('a word) list),[],stack',[]) ->
       if stack' = [word_Word ((n2w 0):'a word)] then SOME [] else NONE
     | (bitmaps,CONS (StackFrame n l0 l NONE) xs,CONS w stack',CONS len
       lens) ->
       // Should cover the stack = [] case automatically
       (match full_read_bitmap bitmaps w with NONE -> NONE
       |
         // read_bitmap reads a bitmap and returns the liveness bits,
         // the words read and the rest of the stack
         SOME bits ->
           (if ~(LENGTH bits = len) then NONE else if LENGTH stack' < len
             then NONE else
             // if the (len + 1) n ≠ len + 1 then NONE else
             let frame = TAKE len stack' in
             let rest = DROP len stack' in
               match abs_stack bitmaps xs rest lens with NONE -> NONE
               | SOME ys -> SOME (CONS (NONE,bits,frame) ys)))
     | (bitmaps,CONS (StackFrame n l0 l (SOME _)) xs,CONS w stack',CONS len
       lens) ->
       // Index for bitmap for a handler frame
       (if ~(w = word_Word (n2w 1)) then NONE
       else (match stack' with CONS
           // Read next 2 elements on the stack for the handler
           loc (CONS hv (CONS w stack')) ->
            (match full_read_bitmap bitmaps w with NONE -> NONE
             |
               // read_bitmap reads a bitmap and returns the liveness bits,
               // the words read and the rest of the stack
               SOME bits ->
                 (if ~(LENGTH bits = len) then NONE else if LENGTH stack' <
                   len then NONE else
                   // if the (len + 1) n ≠ len + 1 then NONE else
                   let frame = TAKE len stack' in
                   let rest = DROP len stack' in
                     match abs_stack bitmaps xs rest lens with NONE -> NONE
                     | SOME ys -> SOME (CONS (SOME (loc,hv),bits,frame)
                       ys)))
         | _ -> NONE))
     | (bitmaps,_,_,_) -> NONE`;;

(* HOL4 word_to_stackProofScript.sml:742: ML code, not ported *)

let read_bitmap_append_extra = prove
 (`!l1 l2 bits.
   read_bitmap l1 = SOME bits ==>
   read_bitmap (APPEND l1 l2) = SOME bits`,
  CHEAT_TAC);;

let full_read_bitmap_append = prove
 (`!bitmaps w bits more_bitmaps.
   full_read_bitmap bitmaps w = SOME bits ==>
   full_read_bitmap (APPEND bitmaps more_bitmaps) w = SOME bits`,
  CHEAT_TAC);;

let abs_stack_bitmaps_prefix = prove
 (`!bitmaps frames stack' lens more_bitmaps result.
   abs_stack bitmaps frames stack' lens = SOME result ==>
   abs_stack (APPEND bitmaps more_bitmaps) frames stack' lens = SOME
     result`,
  CHEAT_TAC);;

(*TODO this should probably be an Overload*)
let MAP_FST_def = new_definition
  `MAP_FST f xs = MAP (\(x,y). (f x,y)) xs`;;

(* [local] *)
let MAP_SND_MAP_FST = prove
 (`!xs f. MAP SND (MAP_FST f xs) = MAP SND xs`,
  CHEAT_TAC);;

let adjust_names_def = new_definition
  `adjust_names n = n DIV 2`;;

(*handler_val counts the total number of words in the list of frames*)
let handler_val_def,handler_val_ind = define_shaped_rec
  "cases"
  `(handler_val [] = 1) /\
   (handler_val (CONS (NONE,_,frame) stack') =
        1 + LENGTH frame + handler_val stack') /\
   (handler_val (CONS (SOME _,_,frame) stack') =
        // 1 for handler bitmaps pointer
        // + 2 more for the pointer and locs
        // + 1 for the next bitmap pointer
        4 + LENGTH frame + handler_val stack')`;;

let is_handler_frame_def = new_definition
  `is_handler_frame x1 =
     match x1 with
       StackFrame n l0 l NONE -> F
     | _ -> T`;;

(*Checks for consistency of the values*)
make_size "stack_frame";;
make_size "word_loc";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let stack_rel_aux_def,stack_rel_aux_ind = define_wf
  `MEASURE (\(x0,x1,x2,x3).      list_size (stack_frame_size (\x. 0)) x2 +
   list_size      (pair_size       (option_size       (pair_size
  (word_loc_size (\x. 0)) (word_loc_size (\x. 0))))      (pair_size (list_size
  (\x. 0)) (list_size (word_loc_size (\x. 0)))))      x3)`
  `stack_rel_aux k len x3 x4 =
     match (x3,x4) with
       ([],[]) -> T
     | (CONS (StackFrame n l0 l NONE) xs,CONS (NONE,bits,frame) stack') ->
       (!n v.
         ALOOKUP l0 n = SOME v /\ ALOOKUP l n = NONE ==>
         adjust_names n < k + LENGTH bits /\
         oEL ((k + LENGTH bits) - (adjust_names n + 1)) bits = SOME F /\
         ALOOKUP (index_list frame k) (n DIV 2) = SOME v) /\
       filter_bitmap bits (index_list frame k) = SOME (MAP_FST adjust_names
         l,[]) /\
       the (LENGTH frame + 1) n = LENGTH frame + 1 /\
       stack_rel_aux k len xs stack'
     | (CONS (StackFrame n l0 l (SOME (h1,l1,l2))) xs,CONS (SOME
       (loc,hv),bits,frame) stack') ->
       (h1 < LENGTH stack' /\
       is_handler_frame (EL (LENGTH stack' - (h1 + 1)) xs) ==>
       hv = word_Word (n2w (len - handler_val (LASTN (h1 + 1) stack')))) /\
       loc = word_Loc l1 l2 /\
       (!n v.
         ALOOKUP l0 n = SOME v /\ ALOOKUP l n = NONE ==>
         adjust_names n < k + LENGTH bits /\
         oEL ((k + LENGTH bits) - (adjust_names n + 1)) bits = SOME F /\
         ALOOKUP (index_list frame k) (n DIV 2) = SOME v) /\
       filter_bitmap bits (index_list frame k) = SOME (MAP_FST adjust_names
         l,[]) /\
       the (LENGTH frame + 1) n = LENGTH frame + 1 /\
       stack_rel_aux k len xs stack'
     | (_,_) -> F`;;

let sorted_env_def = define_general
  `sorted_env (StackFrame n l0 l _) = SORTED (\x y. FST x > FST y) l`;;

let word_to_stackProof_stack_rel_def = new_definition
  `word_to_stackProof_stack_rel k s_handler s_stack t_handler t_rest_of_stack
  t_stack_length t_bitmaps lens <=>
     ALL sorted_env s_stack /\
     (?stack'.
       abs_stack t_bitmaps s_stack t_rest_of_stack lens = SOME stack' /\
       (
       s_handler < LENGTH s_stack /\
       is_handler_frame (EL (LENGTH s_stack - (s_handler + 1)) s_stack) ==>
       t_handler = SOME (word_Word (n2w (t_stack_length - handler_val (LASTN
         (s_handler + 1) stack'))))) /\
       stack_rel_aux k t_stack_length s_stack stack')`;;

(*f is the size of the current frame + 1 most of the time
  (extra word for the bitmap pointer)
  f' is the size of the current frame
  lens tracks the size of each remaining stack frame on the stackLang stack
*)

(* Stack size as predicted by the wordLang state is a conservative estimate of the
   actual stack usage. *)
let stack_size_rel_def = new_definition
  `stack_size_rel f s_locals_size s_stack_limit s_stack_max s_stack
     t_stack t_stack_space (extra:num) <=>
     (~(f = 0) ==> the f s_locals_size = f) /\
     s_stack_limit = LENGTH t_stack /\
     (!sm. s_stack_max = SOME sm ==>
       LENGTH t_stack - t_stack_space - f - extra <= sm /\
       IS_SOME s_locals_size /\
       (?ss. stack_size s_stack = SOME ss /\
         ss = LENGTH t_stack - t_stack_space - f - extra))`;;

let stack_size_rel_iff = prove
 (`stack_size_rel f s_locals_size s_stack_limit s_stack_max s_stack
     t_stack t_stack_space extra <=>
   (~(f = 0) ==> the f s_locals_size = f) /\
   s_stack_limit = LENGTH t_stack /\
   LENGTH t_stack - t_stack_space - f - extra <= the (LENGTH t_stack -
     t_stack_space - f - extra) s_stack_max /\
   (IS_SOME s_stack_max ==> IS_SOME (stack_size s_stack)) /\
   (IS_SOME s_stack_max ==> IS_SOME s_locals_size) /\
   (IS_SOME s_stack_max ==> the (LENGTH t_stack - t_stack_space - f -
     extra) (stack_size s_stack) = LENGTH t_stack - t_stack_space - f -
     extra)`,
  CHEAT_TAC);;

let word_to_stackProof_state_rel_def = new_definition
  `word_to_stackProof_state_rel ac k f f' (s:('a,num#'c,'ffi)wordSem_state)
  (t:('a,'c,'ffi)stackSem_state) lens extra <=>
     (wordSem_state_clock s = stackSem_state_clock t)
       /\ (wordSem_state_gc_fun s = stackSem_state_gc_fun t)
       /\ (wordSem_state_permute s = K I) /\
     (stackSem_state_ffi t = wordSem_state_ffi s)
       /\ stackSem_state_use_stack t /\ stackSem_state_use_store t
       /\ stackSem_state_use_alloc t /\
     (stackSem_state_memory t = wordSem_state_memory s)
       /\ (stackSem_state_mdomain t = wordSem_state_mdomain s) /\ 4 < k /\
     (stackSem_state_sh_mdomain t = wordSem_state_sh_mdomain s) /\
     (wordSem_state_store s = stackSem_state_store t \\ Handler)
       /\ gc_fun_ok (stackSem_state_gc_fun t) /\ wordSem_state_termdep s = 0
       /\ stackSem_state_be
     t = wordSem_state_be s /\ stackSem_state_ffi t = wordSem_state_ffi s
       /\ Handler IN FDOM (stackSem_state_store t) /\ stackSem_state_fp_regs
     t = wordSem_state_fp_regs s /\ stackSem_state_data_buffer
     t = wordSem_state_data_buffer s /\ stackSem_state_code_buffer
     t = wordSem_state_code_buffer s /\ wordSem_state_compile
     s = (\(bm0,cfg) progs.
       let (progs,fs,bm) = compile_word_to_stack ac F k progs (misc_Nil,bm0)
         in
       OPTION_MAP (\(bytes,cfg). (bytes,append (FST bm),(SND bm,cfg)))
         (stackSem_state_compile t cfg progs))
           /\ stackSem_state_compile_oracle
     t = (\n.
       let ((bm0,cfg),progs) = wordSem_state_compile_oracle s n in
       let (progs,fs,bm) = compile_word_to_stack ac F k progs (misc_Nil,bm0)
         in
         (cfg,progs,append (FST bm))) /\
     (!n. let ((bm0,cfg),progs) = wordSem_state_compile_oracle s n in
         ALL (post_alloc_conventions k o SND o SND) progs /\
         ALL (flat_exp_conventions o SND o SND) progs /\
         ALL ((\x y. ~(x = y)) raise_stub_location o FST) progs /\
         ALL ((\x y. ~(x = y)) word_store_consts_stub_location o FST) progs
           /\
         (n = 0 ==> bm0 = LENGTH (stackSem_state_bitmaps t))) /\
     sptree_domain (stackSem_state_code t) = raise_stub_location INSERT
                       word_store_consts_stub_location INSERT sptree_domain
                         (wordSem_state_code s) /\
     (!n word_prog arg_count.
        (sptree_lookup n (wordSem_state_code s) = SOME
          (arg_count,word_prog)) ==>
        post_alloc_conventions k word_prog /\
        flat_exp_conventions word_prog /\
        (?bs i bs2 i2 f stack_prog.
          word_to_stack_compile_prog ac F word_prog arg_count k (bs,i) =
            (stack_prog,f,(bs2,i2)) /\
          LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH
            (stackSem_state_bitmaps t) /\
          isPREFIX (append bs2) (DROP (i - LENGTH (append bs))
            (stackSem_state_bitmaps t)) /\
          (sptree_lookup n (stackSem_state_code t) = SOME stack_prog) /\
          the f (sptree_lookup n (wordSem_state_stack_size s)) = f)) /\
     (sptree_lookup raise_stub_location (stackSem_state_code t) = SOME
       (raise_stub F k)) /\
     (sptree_lookup word_store_consts_stub_location (stackSem_state_code t)
       = SOME (store_consts_stub k)) /\
     good_dimindex (:'a) /\ 8 <= dimindex (:'a) /\
     LENGTH (stackSem_state_bitmaps t) + LENGTH (buffer_buffer
       (wordSem_state_data_buffer s)) + buffer_space_left
       (wordSem_state_data_buffer s) + 1 < dimword (:'a) /\
     1 <= LENGTH (stackSem_state_bitmaps t) /\ HD (stackSem_state_bitmaps t)
       = (n2w 4) /\ stackSem_state_stack_space
     t + f <= LENGTH (stackSem_state_stack t) /\ LENGTH
       (stackSem_state_stack t) < dimword (:'a) /\
     (if f' = 0 then f = 0 else (f = f' + 1)) /\
     sptree_wf (wordSem_state_locals s) /\
     stack_size_rel f (wordSem_state_locals_size s)
       (wordSem_state_stack_limit s) (wordSem_state_stack_max s)
       (wordSem_state_stack s) (stackSem_state_stack
       t) (stackSem_state_stack_space t) (extra:num) /\
     (let stack' = DROP (stackSem_state_stack_space t + extra)
       (stackSem_state_stack t) in
     // First f things on stack are the live stack vars
     let current_frame = TAKE f stack' in
     let rest_of_stack = DROP f stack' in
       word_to_stackProof_stack_rel k (wordSem_state_handler s)
         (wordSem_state_stack s) (FLOOKUP (stackSem_state_store t) Handler)
         rest_of_stack (LENGTH (stackSem_state_stack t))
           (stackSem_state_bitmaps t) lens /\
       (!n v.
         (sptree_lookup n (wordSem_state_locals s) = SOME v) ==>
         EVEN n /\
         (if n DIV 2 < k then (FLOOKUP (stackSem_state_regs t) (n DIV 2) =
           SOME v)
         else ((\l n. oEL n l) current_frame (f - 1 - (n DIV 2 - k)) = SOME
           v) /\
              n DIV 2 < k + f')))`;;

(* correctness proof *)

(* [local] *)
let evaluate_SeqStackFree = prove
 (`stackSem_state_use_stack
     t /\ stackSem_state_stack_space t <= LENGTH (stackSem_state_stack t)
       ==>
       stackSem_evaluate (SeqStackFree f p,t) =
       stackSem_evaluate (stack_Seq (stack_StackFree f) p,t)`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:974-981: ML code, not ported *)

(* HOL4 word_to_stackProofScript.sml:983-993: code that the source has in a
   comment *)

(* HOL4 word_to_stackProofScript.sml:995-996: HOL4 computes this statement *)
(* [local] *)
let DROP_list_LUPDATE_lemma = prove
 (`!(ys:'a list) (xs:'a list). DROP (m:num) (list_LUPDATE ys m xs) =
  list_LUPDATE ys 0 (DROP m xs)`,
  CHEAT_TAC);;

(* [local] *)
let bits_to_word_bit = prove
 (`!bs i.
       i < dimindex (:'a) /\ i < LENGTH bs ==>
       (FAPPLY (bits_to_word bs:'a word) i = EL i bs)`,
  CHEAT_TAC);;

(* [local] *)
let bits_to_word_miss = prove
 (`!bs i.
       i < dimindex (:'a) /\ LENGTH bs <= i ==>
       ~(FAPPLY (bits_to_word bs:'a word) i)`,
  CHEAT_TAC);;

(* [local] *)
let bits_to_word_SNOC = prove
 (`!bs b.
    bits_to_word (SNOC b bs) =
   (if b then (n2w 1) else (n2w 0)) << (LENGTH bs) || (bits_to_word bs)`,
  CHEAT_TAC);;

(* [local] *)
let list_LUPDATE_write_bitmap_NOT_NIL = prove
 (`8 <= dimindex (:'a) ==>
     (~(list_LUPDATE (MAP word_Word (write_bitmap names k f')) 0 xs =
      [word_Word ((n2w 0):'a word)]))`,
  CHEAT_TAC);;


(* [local] *)
let bit_length_bits_to_word = prove
 (`!qs.
       LENGTH qs + 1 < dimindex (:'a) ==>
       bit_length (bits_to_word (APPEND qs [T]):'a word) = LENGTH qs + 1`,
  CHEAT_TAC);;

let bits_to_word_bitstring_reverse = prove
 (`(bits_to_word xs:'a word) = v2w (REVERSE xs)`,
  CHEAT_TAC);;

(* [local] *)
let GENLIST_bits_to_word_alt = prove
 (`LENGTH (APPEND xs ys) <= dimindex (:'a) ==>
     list_of_seq (\i. FAPPLY (bits_to_word (APPEND xs ys):'a word) i)
       (LENGTH xs) = xs`,
  CHEAT_TAC);;

(* [local] *)
let GENLIST_bits_to_word = prove
 (`LENGTH qs' + 1 < dimindex (:'a) ==>
     list_of_seq (\i. FAPPLY (bits_to_word (APPEND qs' [T]):'a word) i)
       (LENGTH qs') = qs'`,
  CHEAT_TAC);;

(* [local] *)
let read_bitmap_word_list = prove
 (`8 <= dimindex (:'a) ==>
     read_bitmap
       (APPEND (word_to_stack_word_list (APPEND qs [T]) (dimindex (:'a) -
         1)) (xs:('a word) list)) =
     SOME qs`,
  CHEAT_TAC);;

(* [local] *)
let APPEND_LEMMA = prove
 (`n1 + n2 + n3 <= LENGTH xs ==>
     (?xs2 xs3. (DROP n1 xs = APPEND xs2 xs3) /\ n2 = LENGTH xs2)`,
  CHEAT_TAC);;

let read_bitmap_write_bitmap = prove
 (`8 <= dimindex (:'a) ==>
   read_bitmap ((write_bitmap names k f'):('a word) list) =
   SOME (list_of_seq (\x. MEM x (MAP (\(r,y). f' - 1 - (r DIV 2 - k))
     (toAList names))) f')`,
  CHEAT_TAC);;

let read_bitmap_insert_bitmap = prove
 (`!bs n bs' n' i cur.
   i < dimword (:'a) /\
   IS_SOME (read_bitmap bm) /\
   n = LENGTH cur + LENGTH (append bs) /\
   insert_bitmap bm (bs,n) = ((bs',n'),i) ==> read_bitmap (DROP (i MOD
     dimword (:'a)) (APPEND cur (append bs'))) = read_bitmap bm`,
  CHEAT_TAC);;

(* [local] *)
let abs_stack_IMP_LENGTH = prove
 (`!bs wstack sstack lens stack'.
     abs_stack bs wstack sstack lens = SOME stack' ==> LENGTH stack' =
       LENGTH wstack /\ LENGTH lens = LENGTH wstack`,
  CHEAT_TAC);;

(* [local] *)
let SORTED_FST_LESS_IMP = prove
 (`!xs x.
       SORTED (\x y. FST x > (FST y:num)) (CONS x xs) ==>
       SORTED (\x y. FST x > FST y) xs /\ ~(MEM x xs) /\
       (!y. MEM y xs ==> FST x > FST y)`,
  CHEAT_TAC);;

(* [local] *)
let SORTED_IMP_EQ_LISTS = prove
 (`!xs ys.
       SORTED (\x y. FST x > (FST y:num)) ys /\
       SORTED (\x y. FST x > FST y) xs /\
       (!x. MEM x ys <=> MEM x xs) ==>
       (xs = ys)`,
  CHEAT_TAC);;

let transitive_key_val_compare = prove
 (`transitive key_val_compare`,
  CHEAT_TAC);;

let total_key_val_compare = prove
 (`total key_val_compare`,
  CHEAT_TAC);;

(* [local] *)
let SORTS_SORT_key_val_compare = prove
 (`SORTS sort key_val_compare`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:1259-1262: ML code, not ported *)

(* [local] *)
let SORTED_weaken2 = prove
 (`!ls. SORTED R ls /\
   ALL_DISTINCT ls /\
   (!x y. MEM x ls /\ MEM y ls /\ ~(x = y) /\ R x y ==> R' x y) ==>
   SORTED R' ls`,
  CHEAT_TAC);;

(* [local] *)
let EVEN_GT = prove
 (`!a b.
   EVEN a /\ EVEN b /\
   a > b ==>
   a DIV 2 > b DIV 2`,
  CHEAT_TAC);;

(* [local] *)
let transitive_GT = prove
 (`transitive ((>):num->num->bool)`,
  CHEAT_TAC);;

(* [local] *)
let env_to_list_K_I_IMP = prove
 (`!env l oracle'.
       env_to_list env (K I) = (l,oracle') ==>
       SORTED (\x y. FST x > FST y) l /\ oracle' = K I /\ PERM (toAList
         env) l`,
  CHEAT_TAC);;

let isPREFIX_DROP = prove
 (`!s t i.
   isPREFIX s t ==>
   isPREFIX (DROP i s) (DROP i t)`,
  CHEAT_TAC);;

(* [local] *)
let LLOOKUP_cons_SUC = prove
 (`m < n ==>
   (\l n. oEL n l) (CONS h xs) (n - m) =
   (\l n. oEL n l) xs (n - (m + 1))`,
  CHEAT_TAC);;

let EVEN_DIV2_INJ = prove
 (`EVEN x /\ EVEN y /\ DIV2 x = DIV2 y ==> x = y`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let evaluate_wLive = prove
 (cake_as_vars (fun () ->
    `wLive names (bs,n) (k,f,f') = (wlive_prog,(bs',n')) /\
     (!x. x IN sptree_domain (FST names) ==> EVEN x /\ k <= x DIV 2) /\
     (!x. x IN sptree_domain (SND names) ==> EVEN x /\ k <= x DIV 2) /\
     word_to_stackProof_state_rel ac k f f'
       (s:('a,num#'c,'ffi)wordSem_state) t lens 0 /\
     1 <= f /\
     (cut_envs names (wordSem_state_locals s) = SOME envs) /\
     LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH
       (stackSem_state_bitmaps t) /\
     isPREFIX (append bs') (DROP (n - LENGTH (append bs))
       (stackSem_state_bitmaps t)) ==>
     (?(t5:('a,'c,'ffi)stackSem_state) bs5.
       (stackSem_evaluate (wlive_prog,t) = (NONE,t5)) /\
       word_to_stackProof_state_rel ac k 0 0
         (wordSem_state_locals_size_fupd (K (SOME 0))
         (wordSem_state_locals_fupd (K LN) (wordSem_push_env envs
         ((NONE:(num#'a word_prog#num#num) option)) s))) t5 (CONS f' lens) 0 /\
       word_to_stackProof_state_rel ac k f f' s t5 lens 0 /\
       LENGTH (stackSem_state_stack t5) = LENGTH (stackSem_state_stack t)
         /\ stackSem_state_stack_space t5 = stackSem_state_stack_space t /\
       (!i. ~(i = k) ==> stackSem_get_var i t5 = stackSem_get_var i t))`),
  CHEAT_TAC);;

(* [local] *)
let state_rel_set_store_0 = prove
 (`word_to_stackProof_state_rel ac k 0 0 s5 t5 len extra ==>
   word_to_stackProof_state_rel ac k 0 0 (wordSem_set_store AllocSize w
     s5) (stackSem_set_store AllocSize w t5) len extra`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let read_bitmap_not_empty = prove
 (cake_as_vars (fun () ->
    `read_bitmap stack = SOME a ==> ~(stack = [])`),
  CHEAT_TAC);;

(* [local] *)
let n2w_lsr_1 = prove
 (`n < dimword (:'a) ==> n2w n >>> 1 = ((n2w (n DIV 2)):'a word)`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let handler_bitmap_props = prove
 (cake_as_vars (fun () ->
    `good_dimindex (:'a) ==>
     read_bitmap (CONS ((n2w 4):'a word) stack) = SOME [F; F]`),
  CHEAT_TAC);;

(* [local] *)
let enc_stack_lemma = prove
 (`!bs (wstack:('a stack_frame) list) sstack lens astack bs'.
       good_dimindex (:'a) /\
       LENGTH bs + 1 < dimword (:'a) /\
       abs_stack bs wstack sstack lens = SOME astack /\
       // The first bitmap is the handler one
       1 <= LENGTH bs /\
       HD bs = (n2w 4) /\
       stack_rel_aux k len wstack astack ==>
       stackSem_enc_stack bs sstack = SOME (wordSem_enc_stack wstack)`,
  CHEAT_TAC);;

(* [local] *)
let IMP_enc_stack = prove
 (`word_to_stackProof_state_rel ac k 0 0 s1 t1 lens 0 ==>
     (stackSem_enc_stack (stackSem_state_bitmaps t1) (DROP
       (stackSem_state_stack_space t1) (stackSem_state_stack t1)) =
        SOME (wordSem_enc_stack (wordSem_state_stack s1)))`,
  CHEAT_TAC);;

(* [local] *)
let map_bitmap_success = prove
 (`!bs stack' a b ls.
   filter_bitmap bs stack' = SOME (a,b) /\
   LENGTH ls = LENGTH a ==>
   (?x z.
   map_bitmap bs ls stack' = SOME (x,[],DROP (LENGTH bs) stack') /\
   filter_bitmap bs x = SOME (ls,[]))`,
  CHEAT_TAC);;

(*Might need to extend c as well*)
(* [local] *)
let map_bitmap_more = prove
 (`!bs ls stack' n a c ls'.
   map_bitmap bs ls stack' = SOME (a,[],c) ==>
   map_bitmap bs (APPEND ls ls') stack' = SOME (a,ls',c)`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let map_bitmap_more_simp = prove
 (cake_as_vars (fun () ->
    `map_bitmap bs (TAKE (LENGTH l) ls) stack = SOME (a,[],c) ==>
     map_bitmap bs ls stack = SOME (a,DROP (LENGTH l) ls,c)`),
  CHEAT_TAC);;

let map_bitmap_LLOOKUP_F = prove
 (`!bm ls stack' n res ls1 stack1.
   (\l n. oEL n l) bm n = SOME F /\
   map_bitmap bm ls stack' = SOME (res,ls1,stack1) ==>
   (?v.
   (\l n. oEL n l) res n = SOME v /\
   (\l n. oEL n l) stack' n = SOME v)`,
  CHEAT_TAC);;

(*These two are actually implied by s_key_eq*)
(* [local] *)
let word_stack_dec_stack_shape = prove
 (`!ls wstack res n.
   wordSem_dec_stack ls wstack = SOME res /\ n < LENGTH wstack ==>
   (is_handler_frame (EL n wstack) <=> is_handler_frame (EL n res))`,
  CHEAT_TAC);;

(* [local] *)
let sorted_env_zip = prove
 (`!(l:(num#'a word_loc) list) (ls:('a word_loc) list) x n.
   sorted_env (StackFrame n l0 l x) /\
   LENGTH ls = LENGTH l ==>
   sorted_env (StackFrame n l0 (ZIP (MAP FST l) ls) x)`,
  CHEAT_TAC);;

(* [local] *)
let word_stack_dec_stack_sorted = prove
 (`!(ls:('a word_loc) list) (wstack:('a stack_frame) list) res.
   wordSem_dec_stack ls wstack = SOME res /\
   ALL sorted_env wstack ==>
   ALL sorted_env res`,
  CHEAT_TAC);;

(* [local] *)
let abs_stack_empty = prove
 (`!bs ls stack' lens.
   abs_stack bs [] ls lens = SOME stack' ==> ls = [word_Word (n2w 0)]
     /\ lens = []`,
  CHEAT_TAC);;

let abs_frame_eq_def = new_definition
  `abs_frame_eq p q <=>
   FST p = FST q /\
   FST (SND p) = FST (SND q) /\
   LENGTH (SND (SND p)) = LENGTH (SND (SND q))`;;

(* [local] *)
let LIST_REL_abs_frame_eq_handler_val = prove
 (`!xs ys.
   ALL2 abs_frame_eq xs ys ==>
   handler_val xs = handler_val ys`,
  CHEAT_TAC);;

(*Prove the inductive bits first...*)
(* [local] *)
let dec_stack_lemma1 = prove
 (`!bs (wstack:('a stack_frame) list) sstack lens astack wdec ls.
   good_dimindex (:'a) /\
   1 <= LENGTH bs /\
   HD bs = (n2w 4) /\
   // The things going into GC are the same
   abs_stack bs wstack sstack lens = SOME astack /\
   stack_rel_aux k len wstack astack /\
   // The word stack is successfully decoded
   wordSem_dec_stack ls wstack = SOME wdec ==>
   (?sdec bstack.
   // The stackLang stack is successfully decoded
   stackSem_dec_stack bs ls sstack = SOME sdec /\
   abs_stack bs wdec sdec lens = SOME bstack /\
   stack_rel_aux k len wdec bstack /\
   // They have exactly the same shape
   ALL2 abs_frame_eq astack bstack)`,
  CHEAT_TAC);;

(* [local] *)
let dec_stack_lemma = prove
 (`good_dimindex (:'a) /\
   1 <= LENGTH (stackSem_state_bitmaps t1) /\
   HD (stackSem_state_bitmaps t1) = (n2w 4) /\ stackSem_state_stack_space
   (t1:('a,'c,'ffi)stackSem_state) <= LENGTH (stackSem_state_stack t1) /\
   stackSem_enc_stack (stackSem_state_bitmaps t1) (DROP
     (stackSem_state_stack_space t1) (stackSem_state_stack t1)) =
       SOME (wordSem_enc_stack (wordSem_state_stack s1)) /\
     (wordSem_dec_stack x0 (wordSem_state_stack
       (s1:('a,num#'c,'ffi)wordSem_state)) = SOME x) /\
     word_to_stackProof_stack_rel k (wordSem_state_handler s1)
       (wordSem_state_stack s1) (SOME (FAPPLY (stackSem_state_store t1)
       Handler))
       (DROP (stackSem_state_stack_space t1) (stackSem_state_stack t1))
         (LENGTH (stackSem_state_stack t1)) (stackSem_state_bitmaps t1) lens /\
     (LENGTH (wordSem_enc_stack (wordSem_state_stack s1)) = LENGTH x0) ==>
     (?(yy:('a word_loc) list). stackSem_dec_stack (stackSem_state_bitmaps
       t1) x0 (DROP (stackSem_state_stack_space t1) (stackSem_state_stack t1))
       = SOME yy /\
          (stackSem_state_stack_space t1 + LENGTH yy = LENGTH
            (stackSem_state_stack t1)) /\
          word_to_stackProof_stack_rel k (wordSem_state_handler s1) x (SOME
            (FAPPLY (stackSem_state_store t1) Handler)) yy
             (LENGTH (stackSem_state_stack t1)) (stackSem_state_bitmaps
               t1) lens)`,
  CHEAT_TAC);;

(* [local] *)
let dec_stack_stack_size = prove
 (`!xs st st'.
    wordSem_dec_stack xs st = SOME st' ==>
    stack_size st = stack_size st'`,
  CHEAT_TAC);;

(* [local] *)
let gc_state_rel = prove
 (`wordSem_gc (s1:('a,num#'c,'ffi)wordSem_state) = SOME s2 /\
   word_to_stackProof_state_rel ac k 0 0 s1 (t1:('a,'c,'ffi)stackSem_state)
     lens 0 ==>
   (?(t2:('a,'c,'ffi)stackSem_state).
     stackSem_gc t1 = SOME t2 /\
     word_to_stackProof_state_rel ac k 0 0 (wordSem_state_locals_fupd (K LN)
       s2) t2 lens 0 /\
     LENGTH (stackSem_state_stack t2) = LENGTH (stackSem_state_stack t1)
       /\ stackSem_state_stack_space t2 = stackSem_state_stack_space t1)`,
  CHEAT_TAC);;

(* [local] *)
let alloc_alt = prove
 (`~(FST (wordSem_alloc c names (s:('a,num#'c,'ffi)wordSem_state)) =
       SOME (wordSem_Error:'a wordSem_result)) ==>
       (wordSem_alloc c names (s:('a,num#'c,'ffi)wordSem_state) =
        (match cut_envs names (wordSem_state_locals s) with
          NONE -> (SOME wordSem_Error,s)
        | SOME env ->
            (match wordSem_gc (wordSem_set_store AllocSize (word_Word c)
                       (wordSem_state_locals_size_fupd (K (SOME 0))
                         (wordSem_state_locals_fupd (K LN) (wordSem_push_env
                         env ((NONE:(num#'a word_prog#num#num) option)) s))))
                         with
              NONE -> (SOME wordSem_Error,s)
            | SOME s' ->
                (match wordSem_pop_env s' with
                  NONE -> (SOME wordSem_Error,s')
                | SOME s' ->
                    (match wordSem_get_store AllocSize s' with
                      NONE -> (SOME wordSem_Error,s')
                    | SOME w ->
                        (match wordSem_has_space w s' with
                          NONE -> (SOME wordSem_Error,s')
                        | SOME T -> (NONE,s')
                        | SOME F ->
                            (SOME
                              wordSem_NotEnoughSpace,wordSem_flush_state T
                              s')))))))`,
  CHEAT_TAC);;


(* HOL4 word_to_stackProofScript.sml:2105: the type abbreviation result,
   which the port expands *)

(* s_key_eq_stack_size *)
let word_to_stackProof_s_key_eq_stack_size = prove
 (`!stack'' stack'. s_key_eq stack'' stack' ==> stack_size stack'' =
  stack_size stack'`,
  CHEAT_TAC);;

let s_key_eq_push_env_locals_size = prove
 (`s_key_eq (wordSem_state_stack (wordSem_push_env env opt1 s))
            (CONS (StackFrame n l0 l opt2) stack') ==>
   n = wordSem_state_locals_size s /\ stack_size (wordSem_state_stack s) =
     stack_size stack'`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let alloc_IMP_alloc = prove
 (cake_as_vars (fun () ->
    `(wordSem_alloc c names (s:('a,num#'c,'ffi)wordSem_state) = ((res:('a
  wordSem_result) option),s1)) /\
       (!x. x IN sptree_domain (FST names) ==> EVEN x /\ k <= x DIV 2) /\
       (!x. x IN sptree_domain (SND names) ==> EVEN x /\ k <= x DIV 2) /\
       1 <= f /\
       word_to_stackProof_state_rel ac k f f' s t5 lens 0 /\
       word_to_stackProof_state_rel ac k 0 0
         (wordSem_state_locals_size_fupd (K (SOME 0))
         (wordSem_state_locals_fupd (K LN) (wordSem_push_env envs
         ((NONE:(num#'a word_prog#num#num) option)) s))) t5 (CONS f' lens) 0 /\
       (cut_envs names (wordSem_state_locals s) = SOME envs) /\ ~(res =
         SOME wordSem_Error) ==>
       (?(t1:('a,'c,'ffi)stackSem_state) res1.
         (stackSem_alloc c t5 = ((res1:('a stackSem_result) option),t1))
           /\
         (if res = NONE then
           res1 = NONE /\
           word_to_stackProof_state_rel ac k f f' s1 t1 lens 0 /\
           LENGTH (stackSem_state_stack t1) = LENGTH (stackSem_state_stack
             t5) /\ stackSem_state_stack_space
           t1 = stackSem_state_stack_space t5
         else res = SOME wordSem_NotEnoughSpace /\ res1 = SOME
           (stackSem_Halt (word_Word (n2w 1))) /\ wordSem_state_clock
           s1 = stackSem_state_clock t1 /\ wordSem_state_ffi s1 =
             stackSem_state_ffi t1))`),
  CHEAT_TAC);;

(* [local] *)
let word_gc_empty_frame = prove
 (`wordSem_gc (wordSem_state_stack_fupd (K (CONS (StackFrame n [] [] NONE)
  (wordSem_state_stack s))) s) = SOME x /\
   wordSem_pop_env x = SOME y ==> wordSem_state_locals
   y = LN /\
   wordSem_gc s = SOME (wordSem_state_locals_size_fupd (K
     (wordSem_state_locals_size s)) (wordSem_state_locals_fupd (K
     (wordSem_state_locals s)) y))`,
  CHEAT_TAC);;

(* [local] *)
let inter_eq_empty_2 = prove
 (`sptree_domain t = {} ==>
   inter s t = LN`,
  CHEAT_TAC);;

(* [local] *)
let alloc_IMP_alloc2 = prove
 (`(wordSem_alloc c names (s:('a,num#'c,'ffi)wordSem_state) = ((res:('a
  wordSem_result) option),s1)) /\
   word_to_stackProof_state_rel ac k 0 0 s t lens 0 /\
   sptree_domain (FST names) = {} /\
   sptree_domain (SND names) = {} /\ ~(res = SOME wordSem_Error) ==>
   (?(t1:('a,'c,'ffi)stackSem_state) res1.
     (stackSem_alloc c t = ((res1:('a stackSem_result) option),t1)) /\
     (if res = NONE then
       res1 = NONE /\
       word_to_stackProof_state_rel ac k 0 0 s1 t1 lens 0 /\
       LENGTH (stackSem_state_stack t1) = LENGTH (stackSem_state_stack t)
         /\ stackSem_state_stack_space
       t1 = stackSem_state_stack_space t
     else res = SOME wordSem_NotEnoughSpace /\ res1 = SOME (stackSem_Halt
       (word_Word (n2w 1))) /\ wordSem_state_clock
       s1 = stackSem_state_clock t1 /\ wordSem_state_ffi s1 =
         stackSem_state_ffi t1))`,
  CHEAT_TAC);;

(* the clauses in two quotations: w2 is (('w word_loc) list) and ('w
   word_loc), which one quotation cannot typecheck *)
let compile_result_def = define_cases_clauses
  [`compile_result (wordSem_Result w1 w2) = stackSem_Result w1`;
   `(compile_result (wordSem_Exception w1 w2) = stackSem_Exception w1) /\
    (compile_result wordSem_TimeOut = stackSem_TimeOut) /\
    (compile_result wordSem_NotEnoughSpace = stackSem_Halt (word_Word (n2w
    1))) /\
    (compile_result (wordSem_FinalFFI f) = stackSem_FinalFFI f) /\
    (compile_result (wordSem_Break k) = stackSem_Break k) /\
    (compile_result (wordSem_Continue k) = stackSem_Continue k) /\
    (compile_result wordSem_Error = stackSem_Error)`];;
add_simp compile_result_def;;

(* [local] *)
let Halt_EQ_compile_result = prove
 (`(stackSem_Halt (word_Word (n2w 1)) = compile_result z <=> z =
  wordSem_NotEnoughSpace) /\
     (good_dimindex (:'a) ==> ~(stackSem_Halt (word_Word ((n2w 2):'a
       word)) = compile_result z))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:2429-2431: ML code, not ported *)

let push_locals_def = new_definition
  `push_locals l0 l s = wordSem_state_stack_fupd (K (CONS (StackFrame
  (wordSem_state_locals_size s) l0 l NONE) (wordSem_state_stack s)))
  (wordSem_state_locals_size_fupd (K (SOME 0)) (wordSem_state_locals_fupd (K
  LN) s))`;;

(* [local] *)
let stack_rel_aux_LENGTH = prove
 (`!k len xs ys.
   stack_rel_aux k len xs ys ==>
   LENGTH xs = LENGTH ys`,
  CHEAT_TAC);;


(* [local] *)
let stack_rel_aux_LASTN = prove
 (`!k len xs ys n.
   stack_rel_aux k len xs ys ==>
   stack_rel_aux k len (LASTN n xs) (LASTN n ys)`,
  CHEAT_TAC);;

(* [local] *)
let abs_stack_to_stack_LENGTH = prove
 (`!bs wstack sstack lens stack'.
   abs_stack bs wstack sstack lens = SOME stack' ==>
   handler_val stack' = LENGTH sstack`,
  CHEAT_TAC);;

(* Allow prefixes of (frames of) stacks to be directly dropped
  using handler_val
*)
(* [local] *)
let abs_stack_prefix_drop = prove
 (`!bs wstack sstack lens stack' h wrest k len.
   h <= LENGTH wstack /\
   LASTN h wstack = wrest /\
   abs_stack bs wstack sstack lens = SOME stack' /\
   stack_rel_aux k len wstack stack' ==>
   (let rest = LASTN h stack' in
   let lrest = LASTN h lens in
   let srest = LASTN (handler_val rest) sstack in
   abs_stack bs wrest srest lrest = SOME rest /\
   stack_rel_aux k len wrest rest)`,
  CHEAT_TAC);;

(* [local] *)
let abs_stack_len = prove
 (`!bs wstack sstack lens stack' handler.
   abs_stack bs wstack sstack lens = SOME stack' ==>
   handler_val (LASTN handler stack') <= LENGTH sstack`,
  CHEAT_TAC);;

(* [local] *)
let EL_REVERSE_REWRITE = prove
 (`!l n k. n < LENGTH l /\ k < n ==>
   EL (LENGTH l - n + k) l = EL (n - k - 1) (REVERSE l)`,
  CHEAT_TAC);;

(* [local] *)
let LASTN_LESS = prove
 (`!ls n x xs.
   n + 1 <= LENGTH ls /\
   LASTN (n + 1) ls = CONS x xs ==>
   LASTN n ls = xs`,
  CHEAT_TAC);;

(* [local] *)
let ALOOKUP_IFF_MEM = prove
 (`ALL_DISTINCT (MAP FST l) ==>
     (ALOOKUP l q = SOME r <=> MEM (q,r) l)`,
  CHEAT_TAC);;

(* [local] *)
let SORTED_CONS_IMP = prove
 (`SORTED (\x y. FST x > ((FST y):num)) (CONS h t) ==>
     ~(MEM h t) /\ SORTED (\x y. FST x > FST y) t /\
     (!x. MEM x t ==> FST h > FST x)`,
  CHEAT_TAC);;

(* [local] *)
let SORTED_IMP_ALL_DISTINCT_LEMMA = prove
 (`!l. SORTED (\x y. FST x > ((FST y):num)) l ==> ALL_DISTINCT (MAP FST l)`,
  CHEAT_TAC);;

(* [local] *)
let MEM_toAList_fromAList = prove
 (`SORTED (\x y. FST x > ((FST y):num)) l ==>
     MEM a (toAList (fromAList l)) = MEM a l`,
  CHEAT_TAC);;

(* [local] *)
let SORTED_FST_PERM_IMP_ALIST_EQ = prove
 (`SORTED (\x y. FST x > FST y) l /\
   SORTED (\x y. FST x > FST y) q /\
   PERM (toAList (fromAList l)) q ==>
   q = l`,
  CHEAT_TAC);;

let inter_union_left = prove
 (`sptree_wf s ==>
   inter (sptree_union s t) s = s`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let stack_rel_raise = prove
 (cake_as_vars (fun () ->
    `n <= LENGTH sstack /\
     handler + 1 <= LENGTH wstack /\ SORTED (\x y. FST x > FST y) l /\
     LASTN (handler + 1) wstack = CONS (StackFrame m l0 l (SOME
       (h1,l3,l4))) rest /\
     abs_stack bs wstack (DROP n sstack) lens = SOME stack /\
     stack_rel_aux k (LENGTH sstack) wstack stack ==>
     (?ex payload.
       LASTN (handler + 1) stack = CONS (SOME ex,payload) (LASTN handler
         stack) /\
       3 <= LENGTH sstack /\ 3 <= handler_val (LASTN (handler + 1) stack)
         /\
       EL (LENGTH sstack - handler_val (LASTN (handler + 1) stack) + 1)
             sstack = word_Loc l3 l4 /\
       ((h1 < LENGTH rest /\
       is_handler_frame (EL (LENGTH rest - (h1 + 1)) rest) ==>
       EL (LENGTH sstack - handler_val (LASTN (handler + 1) stack) + 2)
         sstack =
           word_Word (n2w
             (LENGTH sstack - handler_val (LASTN (h1 + 1) (LASTN (handler
               + 1) stack)))))) /\
       stack_rel_aux k (LENGTH sstack)
         (CONS (StackFrame m l0
           (FST (env_to_list (fromAList l) (K I))) NONE) rest)
             (CONS (NONE,payload) (LASTN handler stack)) /\
       abs_stack bs
         (CONS (StackFrame m l0
           (FST (env_to_list (fromAList l) (K I))) NONE) rest)
         (DROP (LENGTH sstack - handler_val (LASTN (handler + 1) stack) +
           3)
            sstack) (LASTN (handler + 1) lens) = SOME (CONS
              (NONE,payload) (LASTN handler stack)))`),
  CHEAT_TAC);;

let insert_bitmap_isPREFIX = prove
 (`!bs bs' i.
   insert_bitmap bm bs = (bs',i) ==>
   append (FST bs) <<= append (FST bs')`,
  CHEAT_TAC);;

let wLive_isPREFIX = prove
 (`!a bs c q bs'. wLive a bs c = (q,bs') ==>
   append (FST bs) <<= append (FST bs')`,
  CHEAT_TAC);;

let comp_IMP_isPREFIX = prove
 (`!ac perf c1 bs r q1 bs'.
   word_to_stack_comp ac perf c1 bs r = (q1,bs') ==> append (FST bs) <<=
     append (FST bs')`,
  CHEAT_TAC);;

(* [local] *)
let compile_prog_isPREFIX = prove
 (`word_to_stack_compile_prog ac perf x y k bs = (prog,fs,bs1) ==>
   append (FST bs) <<= append (FST bs1)`,
  CHEAT_TAC);;

let compile_word_to_stack_isPREFIX = prove
 (`!code k bs progs1 fs1 bs1.
   compile_word_to_stack ac perf k code bs = (progs1,fs1,bs1) ==>
   append (FST bs) <<= append (FST bs1)`,
  CHEAT_TAC);;

let wMoveAux_thm = prove
 (`stackSem_evaluate (wMoveAux [] kf,s) = (NONE,s) /\
   stackSem_evaluate (wMoveAux (CONS x xs) kf,s) =
   stackSem_evaluate (stack_Seq (wMoveSingle x kf) (wMoveAux xs kf),s)`,
  CHEAT_TAC);;

let state_rel_get_var_imp = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\
   wordSem_get_var (2 * x) s = SOME v /\
   x < k ==>
   FLOOKUP (stackSem_state_regs t) x = SOME v`,
  CHEAT_TAC);;

let state_rel_get_var_imp' = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\
   wordSem_get_var n s = SOME v /\
   EVEN n /\
   (n DIV 2) < k ==>
   stackSem_get_var (n DIV 2) t = SOME v`,
  CHEAT_TAC);;

let state_rel_get_var_imp2 = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   wordSem_get_var (2 * x) s = SOME v /\
   ~(x < k) ==>
   (EL (stackSem_state_stack_space t + ((f + k) - (x + 1)))
     (stackSem_state_stack t) = v)`,
  CHEAT_TAC);;

let state_rel_set_var_k = prove
 (`(word_to_stackProof_state_rel ac k f f' s (stackSem_set_var (k + 1) v t)
  lens extra <=>
    word_to_stackProof_state_rel ac k f f' s t lens extra) /\
   (word_to_stackProof_state_rel ac k f f' s (stackSem_set_var k v t) lens
     extra <=>
    word_to_stackProof_state_rel ac k f f' s t lens extra)`,
  CHEAT_TAC);;
add_simp state_rel_set_var_k;;

(* state_rel_set_var *)
let word_to_stackProof_state_rel_set_var = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\
   x < k ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var (2 * x) v s)
     (stackSem_set_var x v t) lens extra`,
  CHEAT_TAC);;

let state_rel_set_var' = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\
   x < k /\ y = x * 2 ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var y v s)
     (stackSem_set_var x v t) lens extra`,
  CHEAT_TAC);;


let state_rel_set_var2 = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   ~(x < k) /\ x < f' + k /\ st = stackSem_state_stack t /\ sp =
     stackSem_state_stack_space t ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var (2 * x) v s)
     (stackSem_state_stack_fupd (K (LUPDATE v (sp + ((f + k) - (x + 1)))
       st)) t) lens 0`,
  CHEAT_TAC);;

let wMoveSingle_thm = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   (match x with NONE -> stackSem_get_var (k + 1) t = SOME v
    | SOME x -> wordSem_get_var (x * 2) s = SOME v) /\
   (match y with SOME x -> x < f' + k | _ -> T) ==>
   (?t'.
     stackSem_evaluate (wMoveSingle (format_var k y,format_var k x)
       (k,f,f'),t) = (NONE,t') /\
     word_to_stackProof_state_rel ac k f f' (match y with NONE -> s | SOME y
       -> wordSem_set_var (y * 2) v s) t' lens 0 /\
     (y = NONE ==> stackSem_get_var (k + 1) t' = SOME v) /\
     (~(y = NONE) ==> stackSem_get_var (k + 1) t' = stackSem_get_var (k + 1)
       t) /\
     LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
       /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;

let IS_SOME_get_vars_set_var = prove
 (`!ls s.
    IS_SOME (wordSem_get_vars ls s) ==>
    IS_SOME (wordSem_get_vars ls (wordSem_set_var k v s))`,
  CHEAT_TAC);;

let IS_SOME_get_vars_EVERY = prove
 (`!xs s.
     IS_SOME (wordSem_get_vars xs s) <=> ALL (\x. IS_SOME (wordSem_get_var
       x s)) xs`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:3127-3128: HOL4 computes this statement *)
(* with_same_locals *)
let word_to_stackProof_with_same_locals = prove
 (`wordSem_state_locals_fupd (K (wordSem_state_locals
  (s:('a,'b,'c)wordSem_state))) s = s`,
  CHEAT_TAC);;
add_simp word_to_stackProof_with_same_locals;;

let evaluate_wMoveAux_seqsem = prove
 (`!ms s t r.
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   (!i v. r (SOME i) = SOME v <=> wordSem_get_var (2 * i) s = SOME v) /\
   (!v. r NONE = SOME v ==> stackSem_get_var (k + 1) t = SOME v) /\
   IS_SOME (wordSem_get_vars (MAP ((*) 2 o THE) (FILTER IS_SOME (MAP SND
     ms))) s) /\
   (match find_index NONE (MAP SND ms) 0 with NONE -> T
    | SOME i ->
      (match find_index NONE (MAP FST ms) 0 with NONE -> IS_SOME (r NONE)
      | SOME j -> i <= j ==> IS_SOME (r NONE))) /\
   ALL (\(x,y). !a. (x = SOME a \/ y = SOME a) ==> a < f' + k) ms /\
   ALL_DISTINCT (FILTER IS_SOME (MAP FST ms)) ==>
   (?t'.
     stackSem_evaluate (wMoveAux (MAP (format_var k ## format_var k) ms)
       (k,f,f'),t) = (NONE,t') /\
     word_to_stackProof_state_rel ac k f f'
       (wordSem_set_vars
         (MAP ((*) 2 o THE) (FILTER IS_SOME (MAP FST (REVERSE ms))))
         (MAP THE (MAP (seqsem ms r) (FILTER IS_SOME (MAP FST (REVERSE
           ms)))))
         s) t' lens 0 /\
     LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
       /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;

(* evaluate_SeqStackFree *)
let word_to_stackProof_evaluate_SeqStackFree = prove
 (`stackSem_state_use_stack
      s /\ stackSem_state_stack_space s <= LENGTH (stackSem_state_stack s)
        ==>
       stackSem_evaluate (SeqStackFree n p,s) = stackSem_evaluate
         (stack_Seq (stack_StackFree n) p,s)`,
  CHEAT_TAC);;

(* get_vars_eq[local] *)
let word_to_stackProof_get_vars_eq = prove
 (`!ls z.
     wordSem_get_vars ls st = SOME z ==>
     (let lookups = MAP (\x. sptree_lookup x (wordSem_state_locals st)) ls
       in
       ALL IS_SOME lookups /\
       z = MAP THE lookups)`,
  CHEAT_TAC);;

(* [local] *)
let LAST_add_ret_loc = prove
 (`~(args' = []) ==>
     LAST (add_ret_loc ret args') = LAST args'`,
  CHEAT_TAC);;

(* [local] *)
let call_dest_lemma = prove
 (`~(bad_dest_args dest args) /\
   word_to_stackProof_state_rel ac k f f' (s:('a,num#'c,'ffi)wordSem_state)
     t lens 0 /\
   call_dest dest args (k,f,f') = (q0,dest') /\
   wordSem_get_vars args s = SOME args' ==>
   (?(t4:('a,'c,'ffi)stackSem_state).
     stackSem_evaluate (q0,t) = (NONE,t4) /\
     word_to_stackProof_state_rel ac k f f' s t4 lens 0 /\
     LENGTH (stackSem_state_stack t4) = LENGTH (stackSem_state_stack t)
       /\ stackSem_state_stack_space
     t4 = stackSem_state_stack_space t /\
     (!real_args prog ssize.
       wordSem_find_code dest
                 (add_ret_loc (ret:(num list#(1 spt#1 spt)#'a
                   word_prog#num#num) option)
                              args':('a word_loc) list) (wordSem_state_code
                 s) (wordSem_state_stack_size s) = SOME
                   (real_args,prog,ssize) ==>
       (?bs i bs2 i2 fs stack_prog.
         word_to_stack_compile_prog ac F prog (LENGTH real_args) k (bs,i) =
           (stack_prog,fs,(bs2,i2)) /\
         LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH
           (stackSem_state_bitmaps t) /\
         isPREFIX (append bs2) (DROP (i - LENGTH (append bs))
           (stackSem_state_bitmaps t)) /\
         the fs ssize = fs /\
         stackSem_find_code dest' (stackSem_state_regs t4)
           (stackSem_state_code t4) = SOME stack_prog)))`,
  CHEAT_TAC);;

(* [local] *)
let compile_result_NOT_2 = prove
 (`good_dimindex (:'a) ==> ~(compile_result x = stackSem_Halt (word_Word
  ((n2w 2):'a word)))`,
  CHEAT_TAC);;

let MAP_o_THE_FILTER_IS_SOME = prove
 (`MAP (f o THE) (FILTER IS_SOME ls) =
   MAP (THE o OPTION_MAP f) (FILTER IS_SOME ls)`,
  CHEAT_TAC);;

let MAP_OPTION_MAP_FILTER_IS_SOME = prove
 (`MAP (OPTION_MAP (f:'a->'a)) (FILTER IS_SOME ls) =
   FILTER IS_SOME (MAP (OPTION_MAP f) ls)`,
  CHEAT_TAC);;

let MAP_FILTER_IS_SOME = prove
 (`MAP f (FILTER IS_SOME ls) = MAP (f o SOME o THE) (FILTER IS_SOME ls)`,
  CHEAT_TAC);;

(* [local] *)
let TIMES2_DIV2_lemma = prove
 (`windmill moves /\
    ALL EVEN (MAP FST moves) /\
    ALL EVEN (MAP SND moves) ==>
    MAP ((*) 2 o THE) (FILTER IS_SOME (MAP FST (parmove (MAP (DIV2 ##
      DIV2) moves)))) = MAP THE (FILTER IS_SOME (MAP FST (parmove moves)))`,
  CHEAT_TAC);;

let PAIR_MAP_SOME_SWAP = prove
 (`(SOME ## SOME) o (f ## g) = (OPTION_MAP f ## OPTION_MAP g) o (SOME ##
  SOME)`,
  CHEAT_TAC);;

let IS_SOME_o_OPTION_MAP = prove
 (`IS_SOME o OPTION_MAP f = IS_SOME`,
  CHEAT_TAC);;

(* [local] *)
let parsem_parmove_DIV2_lemma = prove
 (`windmill moves /\
    ALL EVEN (MAP FST moves) /\
    ALL EVEN (MAP SND moves) ==>
    MAP (parsem (MAP (SOME ## SOME) (MAP (DIV2 ## DIV2) moves)) r)
       (FILTER IS_SOME (MAP FST (parmove (MAP (DIV2 ## DIV2) moves)))) =
    (MAP (parsem (MAP (SOME ## SOME) moves) (r o OPTION_MAP DIV2))
      (FILTER IS_SOME (MAP FST (parmove moves))))`,
  CHEAT_TAC);;

let ALOOKUP_MAP_any = prove
 (`!f k h ls a x.
   (INJ k (a INSERT (set_of_list (MAP FST ls))) UNIV) /\
   (!x y. MEM (x,y) ls ==> f (x,y) = (k x,h (k x) y)) /\ k a = x ==>
   ALOOKUP (MAP f ls) x = OPTION_MAP (h x) (ALOOKUP ls a)`,
  CHEAT_TAC);;

let wf_alist_insert = prove
 (`!xs ys z. sptree_wf z ==> sptree_wf (alist_insert xs ys z)`,
  CHEAT_TAC);;

let ALOOKUP_MAP_INJ_FST = prove
 (`!ls f x k.
   INJ (FST o f) (x INSERT set_of_list ls) UNIV /\
   FST (f x) = k ==>
   ALOOKUP (MAP f ls) k =
   ALOOKUP (MAP (\x. (x,SND (f x))) ls) x`,
  CHEAT_TAC);;

let ALOOKUP_ID_TABULATE = prove
 (`ALOOKUP (MAP (\x. (x,x)) ls) x =
   if MEM x ls then SOME x else NONE`,
  CHEAT_TAC);;

let alist_insert_get_vars = prove
 (`!moves s x ls.
   ALL_DISTINCT (MAP FST moves) /\
   wordSem_get_vars (MAP SND moves) s = SOME x /\
   ALL_DISTINCT (FILTER IS_SOME ls) /\
   sptree_wf (wordSem_state_locals s) /\
   (!x. MEM (SOME x) ls ==> MEM x (MAP FST moves)) /\
   (!x y. MEM (x,y) moves /\ ~(x = y) ==> MEM (SOME x) ls) ==>
   alist_insert
     (MAP THE (FILTER IS_SOME ls))
     (MAP (\x. THE (wordSem_get_var (THE (ALOOKUP moves (THE x))) s))
       (FILTER IS_SOME ls)) (wordSem_state_locals s) =
   alist_insert (MAP FST moves) x (wordSem_state_locals s)`,
  CHEAT_TAC);;

(* [local] *)
let wf_fromList2 = prove
 (`!ls. sptree_wf (fromList2 ls)`,
  CHEAT_TAC);;

let wStackLoad_append = prove
 (`wStackLoad (APPEND l1 l2) = wStackLoad l1 o (wStackLoad l2)`,
  CHEAT_TAC);;

let wRegWrite1_thm1 = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   m < f' + k /\
   (!n. n <= k ==>
     stackSem_evaluate (kont n,t) = (NONE,stackSem_set_var n v t)) ==>
   (?t'.
   stackSem_evaluate (wRegWrite1 kont (2 * m) (k,f,f'),t) = (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var (2 * m) v s) t'
     lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;

let wRegWrite1_thm1_weak = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   m < f' + k /\
   (!n. n <= k ==>
     stackSem_evaluate (kont n,t) = (NONE,stackSem_set_var n v t)) ==>
   (?t'.
   stackSem_evaluate (wRegWrite1 kont (2 * m) (k,f,f'),t) = (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var (2 * m) v s) t'
     lens 0)`,
  CHEAT_TAC);;

let wRegWrite1_thm2 = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   m < f' + k /\
   (!n. n <= k ==>
     stackSem_evaluate (kont n,t) = (NONE,stackSem_set_var 0 v'
       (stackSem_set_var n v t))) ==>
   (?t'.
   stackSem_evaluate (wRegWrite1 kont (2 * m) (k,f,f'),t) = (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var 0 v'
     (wordSem_set_var (2 * m) v s)) t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;
(*
Theorem wRegWrite1_thm3 =
  wRegWrite1_thm2
  |> Q.INST [`t`|-> `set_var v1 v2 t`]
  |> PURE_REWRITE_RULE[wordPropsTheory.set_var_const,set_var_const];

Theorem wRegWrite1_thm4 =
  wRegWrite1_thm1
  |> Q.INST [`t`|-> `set_var v1 v2 t`]
  |> PURE_REWRITE_RULE[wordPropsTheory.set_var_const,set_var_const];

Theorem wRegWrite1_thm5 =
  wRegWrite1_thm2
  |> Q.INST [`t`|-> `set_var v1 v2 (set_var v3 v4 t)`]
  |> PURE_REWRITE_RULE[wordPropsTheory.set_var_const,set_var_const];

Theorem wRegWrite1_thm6 =
  wRegWrite1_thm1
  |> Q.INST [`t`|-> `set_var v1 v2 (set_var v3 v4 t)`]
  |> PURE_REWRITE_RULE[wordPropsTheory.set_var_const,set_var_const];
*)
let wRegWrite2_thm1 = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   m < f' + k /\
   (!n. n <= k + 1 ==>
     stackSem_evaluate (kont n,t) = (NONE,stackSem_set_var n v t)) ==>
   (?t'.
   stackSem_evaluate (wRegWrite2 kont (2 * m) (k,f,f'),t) = (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var (2 * m) v s) t'
     lens 0)`,
  CHEAT_TAC);;

(* state_rel_mem_store *)
let word_to_stackProof_state_rel_mem_store = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\
   wordSem_mem_store a b s = SOME s' ==>
   (?t'.
     stackSem_mem_store a b t = SOME t' /\
     word_to_stackProof_state_rel ac k f f' s' t' lens extra)`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:3847-3890: code that the source has in
   a comment *)

(* HOL4 word_to_stackProofScript.sml:3892-3937: code that the source has in
   a comment *)
(* HOL4 word_to_stackProofScript.sml:3938-3970: code that the source has in
   a comment *)
(* HOL4 word_to_stackProofScript.sml:3971-3995: code that the source has in
   a comment *)
(* HOL4 word_to_stackProofScript.sml:3996-4023: code that the source has in
   a comment *)
(* HOL4 word_to_stackProofScript.sml:4024-4047: code that the source has in
   a comment *)
(*
Theorem wStackLoad_thm3 =
 wStackLoad_thm2
 |> Q.INST [`t`|->`set_var v1 v2 t`]
 |> PURE_REWRITE_RULE[wordPropsTheory.set_var_const,set_var_const]
*)
(* the termination relation that HOL4 gives is
     MEASURE (word_exp_size ARB o SND)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 word_to_stackProofScript.sml:4061-4066: the tactic that proves the
   termination *)
let map_var_def,map_var_ind = define_shaped_rec
  "nested"
  `(map_var f (word_Var num') = word_Var (f num')) /\
   (map_var f (word_Load exp) = word_Load (map_var f exp)) /\
   (map_var f (word_Op wop ls) = word_Op wop (MAP (map_var f) ls)) /\
   (map_var f (word_Shift sh e1 e2) = word_Shift sh (map_var f e1) (map_var
    f e2)) /\
   (map_var f (word_Const c) = word_Const c) /\
   (map_var f (word_Lookup v) = word_Lookup v)`;;
add_simp map_var_def;;

let the_words_EVERY_IS_SOME_Word = prove
 (`!ls x. the_words ls = SOME x ==> (!a. MEM a ls ==> (?w. a = SOME
  (word_Word w)))`,
  CHEAT_TAC);;

let the_words_SOME_eq = prove
 (`!ls x. the_words ls = SOME x ==> x = MAP (\x. match x with SOME (word_Word
  y) -> y) ls`,
  CHEAT_TAC);;

let the_words_MAP_exists = prove
 (`!ls x a f.
   the_words (MAP f ls) = SOME x /\
   MEM a ls ==>
   (?w. f a = SOME (word_Word w))`,
  CHEAT_TAC);;
(* HOL4 word_to_stackProofScript.sml:4089-4385: code that the source has in
   a comment *)

let state_rel_with_memory = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_state_memory_fupd (K m)
     s) (stackSem_state_memory_fupd (K m) t) lens extra`,
  CHEAT_TAC);;

let word_exp_Op_SOME_Word = prove
 (`wordSem_word_exp s (word_Op op wexps) = SOME x ==> (?w. x = word_Word w)`,
  CHEAT_TAC);;

(* state_rel_get_fp_var *)
let word_to_stackProof_state_rel_get_fp_var = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   wordSem_get_fp_var n s = stackSem_get_fp_var n t`,
  CHEAT_TAC);;

(* state_rel_set_fp_var *)
let word_to_stackProof_state_rel_set_fp_var = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_set_fp_var n v s)
     (stackSem_set_fp_var n v t) lens extra`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackLoad_wReg1 = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   wordSem_get_var r (s:('a,num#'c,'ffi)wordSem_state) = SOME c /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackLoad x stack_Skip,t) = (NONE,t')
     /\ stackSem_state_clock
   t = stackSem_state_clock t' /\
   word_to_stackProof_state_rel ac k f f' s t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t
     /\ stackSem_state_bitmaps
   t' = stackSem_state_bitmaps t /\
    (!r. ~(r = k) ==> stackSem_get_var r t' = stackSem_get_var r t) /\ ~(r'
      = k + 1) /\
   stackSem_get_var r' t' = SOME c)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackLoad_wReg1_with_const = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   wordSem_word_exp (s:('a,num#'c,'ffi)wordSem_state) (word_Op asm_Add
     [word_Var r; word_Const c]) = SOME (
   word_Word w) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackLoad x stack_Skip,t) = (NONE,t')
     /\ stackSem_state_clock
   t = stackSem_state_clock t' /\
   word_to_stackProof_state_rel ac k f f' s t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t /\ ~(r' =
     k + 1) /\
   (stackSem_word_exp t' (word_Op asm_Add [word_Var r'; word_Const c])) =
     SOME (w))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackLoad_clock = prove
 (`!x t.
   stackSem_evaluate (wStackLoad x stack_Skip,stackSem_state_clock_fupd (K
     clk) t) =
   (I ## (\s. stackSem_state_clock_fupd (K clk) s)) (stackSem_evaluate
     (wStackLoad x stack_Skip,t))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackLoad_wReg2 = prove
 (`wReg2 r (k,f,f') = (x,r') /\
   EVEN r /\
   wordSem_get_var r (s:('a,num#'c,'ffi)wordSem_state) = SOME c /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackLoad x stack_Skip,t) = (NONE,t')
     /\ stackSem_state_clock
   t = stackSem_state_clock t' /\ stackSem_state_bitmaps
   t = stackSem_state_bitmaps t' /\
   word_to_stackProof_state_rel ac k f f' s t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t /\
   (!r. ~(r = k + 1) ==> stackSem_get_var r t' = stackSem_get_var r t) /\
   (!r c. ~(r = k + 1) ==>
   stackSem_word_exp t' (word_Op asm_Add [word_Var r; word_Const c]) =
     stackSem_word_exp t (word_Op asm_Add [word_Var r; word_Const c])) /\
   stackSem_get_var r' t' = SOME c)`,
  CHEAT_TAC);;

let evaluate_wStackLoad_seq = prove
 (`!ls prog s.
   stackSem_evaluate (wStackLoad ls prog,s) =
   stackSem_evaluate (stack_Seq (wStackLoad ls stack_Skip) prog,s)`,
  CHEAT_TAC);;

(*The last two are weakened to allow easy irule
*)
(* [local] *)
let evaluate_wStackStore_wReg1 = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   r < 2 * f' + 2 * k /\
   word_to_stackProof_state_rel ac k f f' (s:('a,num#'c,'ffi)wordSem_state)
     (t:('a,'c,'ffi)stackSem_state) lens 0 /\
   LENGTH (stackSem_state_stack t) = LENGTH_t_stack
     /\ stackSem_state_stack_space
   t = t_stack_space ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackStore x stack_Skip,(stackSem_set_var r' c t)) =
     (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var r c s) t' lens 0
     /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackStore_wReg1_strong = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   r < 2 * f' + 2 * k /\
   word_to_stackProof_state_rel ac k f f' (s:('a,num#'c,'ffi)wordSem_state)
     (t:('a,'c,'ffi)stackSem_state) lens 0 ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackStore x stack_Skip,(stackSem_set_var r' c t)) =
     (NONE,stackSem_set_var r' c t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var r c s)
     (stackSem_set_var r' c t') lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;


(* [local] *)
let evaluate_wStackStore_wReg1_new = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   r < 2 * f' + 2 * k /\
   (?t'.
   stackSem_evaluate (kont,t) = (NONE,stackSem_set_var r' c t') /\
   word_to_stackProof_state_rel ac k f f' s t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space) ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (stack_Seq kont (wStackStore x stack_Skip),t) =
     (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var r c s) t' lens 0
     /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackStore_wReg2_new = prove
 (`wReg2 r (k,f,f') = (x,r') /\
   EVEN r /\
   r < 2 * f' + 2 * k /\
   (?t'.
   stackSem_evaluate (kont,t) = (NONE,stackSem_set_var r' c t') /\
   word_to_stackProof_state_rel ac k f f' s t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space) ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (stack_Seq kont (wStackStore x stack_Skip),t) =
     (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var r c s) t' lens 0
     /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wStackStore_wReg1_0 = prove
 (`wReg1 r (k,f,f') = (x,r') /\
   EVEN r /\
   r < 2 * f' + 2 * k /\
   word_to_stackProof_state_rel ac k f f' (s:('a,num#'c,'ffi)wordSem_state)
     (t:('a,'c,'ffi)stackSem_state) lens 0 /\
   LENGTH (stackSem_state_stack t) = LENGTH_t_stack
     /\ stackSem_state_stack_space
   t = t_stack_space ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (wStackStore x stack_Skip,(stackSem_set_var 0 c1
     (stackSem_set_var r' c t))) = (NONE,t') /\
   word_to_stackProof_state_rel ac k f f' (wordSem_set_var 0 c1
     (wordSem_set_var r c s)) t' lens 0 /\
   LENGTH (stackSem_state_stack t') = LENGTH_t_stack
     /\ stackSem_state_stack_space t' = t_stack_space)`,
  CHEAT_TAC);;

let evaluate_wRegWrite1_seq = prove
 (`stackSem_evaluate (wRegWrite1 g r (k,f,f'),t) =
   (let (l,n) = wReg1 r (k,f,f') in
   stackSem_evaluate ((stack_Seq (g n) (wStackStore l stack_Skip)),t))`,
  CHEAT_TAC);;

let evaluate_wRegWrite2_seq = prove
 (`stackSem_evaluate (wRegWrite2 g r (k,f,f'),t) =
   (let (l,n) = wReg2 r (k,f,f') in
   stackSem_evaluate ((stack_Seq (g n) (wStackStore l stack_Skip)),t))`,
  CHEAT_TAC);;

let evaluate_wInst = prove
 (`!i s t s'.
   wordSem_inst i s = SOME s' /\
   every_var_inst is_phy_var i /\
   max_var_inst i < 2 * f' + 2 * k /\
   inst_arg_convention i /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 ==>
   (?t'.
     stackSem_evaluate (wInst i (k,f,f'),t) = (NONE,t') /\
     word_to_stackProof_state_rel ac k f f' s' t' lens 0 /\
     LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
       /\ stackSem_state_stack_space t' = stackSem_state_stack_space t)`,
  CHEAT_TAC);;

let state_rel_set_store = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra /\ ~(v = Handler) ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_set_store v x s)
     (stackSem_set_store v x t) lens extra`,
  CHEAT_TAC);;

(*For calls*)
(* [local] *)
let get_vars_fromList2_eq = prove
 (`wordSem_get_vars (list_of_seq (\x. 2 * x) (LENGTH args)) s = SOME x /\
     sptree_lookup n (fromList2 x) = SOME y ==>
     sptree_lookup n (wordSem_state_locals s) = SOME y`,
  CHEAT_TAC);;

(*For returning calls*)
(* [local] *)
let get_vars_fromList2_eq_cons = prove
 (`wordSem_get_vars (list_of_seq (\x. 2 * (x + 1)) (LENGTH args)) s = SOME x /\
     sptree_lookup n (fromList2 (CONS (word_Loc x3 x4) x)) = SOME y /\ ~(n =
       0) ==>
     sptree_lookup n (wordSem_state_locals s) = SOME y`,
  CHEAT_TAC);;

(* [local] *)
let lookup_fromList2_prefix = prove
 (`!x z y.
   IS_PREFIX z x /\
   sptree_lookup n (fromList2 x) = SOME y ==>
   sptree_lookup n (fromList2 z) = SOME y`,
  CHEAT_TAC);;


(* HOL4 word_to_stackProofScript.sml:5203-5232: code that the source has in
   a comment *)

(* [local] *)
let evaluate_call_dest_clock = prove
 (`call_dest dest args (k,f,f') = (q0,dest') ==>
   stackSem_evaluate (q0,stackSem_state_clock_fupd (K clk) t) =
   (I ## (\t. stackSem_state_clock_fupd (K clk) t)) (stackSem_evaluate
     (q0,(t:('a,'c,'ffi)stackSem_state)))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_wLive_clock = prove
 (`!x t q bs bs'.
   wLive x bs kf = (q,bs') ==>
   stackSem_evaluate (q,stackSem_state_clock_fupd (K clk) t) =
   (FST (stackSem_evaluate (q,(t:('a,'c,'ffi)stackSem_state))),
    (stackSem_state_clock_fupd (K clk) (SND (stackSem_evaluate (q,t)))))`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_IMP_LENGTH = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   LENGTH lens = LENGTH (wordSem_state_stack s)`,
  CHEAT_TAC);;

(*NB this lemma can be slightly simpler with
EL (x + offset) stack' = EL (x) stack'*)
(* [local] *)
let evaluate_stack_move = prove
 (`!n tar t offset.
   stackSem_state_use_stack
   t /\ stackSem_state_stack_space
   t + tar + n + offset <= LENGTH (stackSem_state_stack t) /\
   n <= offset ==>
   (?t'.
   stackSem_evaluate (stack_move n tar offset k stack_Skip,t) = (NONE,t') /\
   (?t'_stack t'_regs.
   t' = stackSem_state_regs_fupd (K t'_regs) (stackSem_state_stack_fupd (K
     t'_stack) t) /\
   (
    // All regs fixed except k
    !i. ~(i = k) ==> stackSem_get_var i t' = stackSem_get_var i t) /\
   // Unnecessary
   LENGTH (stackSem_state_stack t) = LENGTH t'_stack
     /\ stackSem_state_stack_space
   t' = stackSem_state_stack_space t /\
   // Rest of stack is unchanged
   DROP (stackSem_state_stack_space t' + tar + n) t'_stack =
   DROP (stackSem_state_stack_space t + tar + n) (stackSem_state_stack t) /\
   // Copying the first frame
   (let stack' = DROP (stackSem_state_stack_space t' + tar) t'_stack in
   let stack'' = DROP (stackSem_state_stack_space t + tar)
     (stackSem_state_stack t) in
   !x. x < n ==>
    EL (x + offset) stack'' = EL (x) stack')))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_stack_move_seq = prove
 (`!a b c d prog (t:('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (stack_move a b c d prog,t) =
   stackSem_evaluate (stack_Seq prog (stack_move a b c d stack_Skip),t)`,
  CHEAT_TAC);;

let evaluate_stack_move_clock = prove
 (`!a b c d (t:('a,'c,'ffi)stackSem_state).
     let prog = stack_move a b c d stack_Skip in
     stackSem_evaluate (prog,stackSem_state_clock_fupd (K clk) t) =
     (FST (stackSem_evaluate (prog,(t:('a,'c,'ffi)stackSem_state))),
      (stackSem_state_clock_fupd (K clk) (SND (stackSem_evaluate
        (prog,t)))))`,
  CHEAT_TAC);;
  (*get_var_set_var?*)
(* HOL4 word_to_stackProofScript.sml:5359: a proof *)

(* [local] *)
let pop_env_ffi = prove
 (`wordSem_pop_env s = SOME s' ==> wordSem_state_ffi
   s = wordSem_state_ffi s'`,
  CHEAT_TAC);;

(* [local] *)
let stack_rel_DROP_NONE = prove
 (`word_to_stackProof_stack_rel k whandler (CONS (StackFrame n l0 l NONE)
  wstack) shandler sstack len bs (CONS f' lens) ==>
   word_to_stackProof_stack_rel k whandler wstack shandler (DROP (f' + 1)
     sstack) len bs lens`,
  CHEAT_TAC);;

(* [local] *)
let stack_rel_DROP_SOME = prove
 (`word_to_stackProof_stack_rel k whandler (CONS (StackFrame n l0 l (SOME
  (whandler',b,c))) wstack) shandler sstack len bs (CONS f' lens) ==>
   word_to_stackProof_stack_rel k whandler' wstack (SOME (EL 2 sstack))
     (DROP (f' + 4) sstack) len bs lens`,
  CHEAT_TAC);;

(* [local] *)
let LAST_GENLIST_evens = prove
 (`~(n = 0) ==>
     (let reg = LAST (list_of_seq (\x. 2 * (x + 1)) n) in ~(reg = 0)
       /\ EVEN reg)`,
  CHEAT_TAC);;

(* [local] *)
let stack_rel_cons_LEN_NONE = prove
 (`word_to_stackProof_stack_rel k whandler (CONS (StackFrame n l0 l NONE)
  wstack) shandler sstack len bs (CONS f' lens) ==>
   f' + 1 <= LENGTH sstack`,
  CHEAT_TAC);;

(* [local] *)
let stack_rel_cons_LEN_SOME = prove
 (`word_to_stackProof_stack_rel k whandler (CONS (StackFrame n l0 l (SOME
  (a,b,c))) wstack) shandler sstack len bs (CONS f' lens) ==>
   f' + 4 <= LENGTH sstack`,
  CHEAT_TAC);;

let stack_rel_cons_locals_size = prove
 (`word_to_stackProof_stack_rel k whandler (CONS (StackFrame n l0 l opt) t'')
     shandler rest_of_stack len
     bitmaps (CONS f' lens) ==>
   the (f' + 1) n = (f' + 1)`,
  CHEAT_TAC);;

let IS_SOME_OPTION_MAP2_EQ = prove
 (`IS_SOME (OPTION_MAP2 f A B) <=>
   (IS_SOME A /\ IS_SOME B)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_SUB = prove
 (`a <= LENGTH ls /\ b <= a ==>
   DROP (a - b) ls = APPEND (DROP (a - b) (TAKE a ls)) (DROP a ls)`,
  CHEAT_TAC);;

(* [local] *)
let DROP_SUB2 = prove
 (`!a ls b.
   b <= a /\
   a = LENGTH ls ==>
   (?rest.
   DROP (a - b) ls = rest /\ LENGTH rest = b)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_PushHandler = prove
 (`3 <= stackSem_state_stack_space t /\
   word_to_stackProof_state_rel ac k 0 0 (wordSem_state_locals_size_fupd (K
     (SOME 0)) (wordSem_state_locals_fupd (K LN) (wordSem_push_env x' NONE s)))
     t (CONS f' lens) 0 /\
   loc_check (stackSem_state_code t) (x''2,x''3) ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (PushHandler F (x''2:num) (x''3:num) (k,(f:num),f'),t)
     = (NONE,t') /\
   t' = stackSem_state_store_fupd (K (stackSem_state_store t'))
     (stackSem_state_stack_fupd (K (stackSem_state_stack t'))
     (stackSem_state_regs_fupd (K (stackSem_state_regs t'))
     (stackSem_state_stack_space_fupd (K (stackSem_state_stack_space t')) t)))
     /\
   (!n.
     n < LENGTH (stackSem_state_stack t) - stackSem_state_stack_space t ==>
     EL n (DROP (stackSem_state_stack_space t) (stackSem_state_stack t)) =
       EL (n + 3) (DROP (stackSem_state_stack_space t') (stackSem_state_stack
       t'))) /\
   (!i. ~(i = k) ==> stackSem_get_var i t' = stackSem_get_var i t)
     /\ stackSem_state_stack_space
   t' + 3 = stackSem_state_stack_space t /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t) /\
   word_to_stackProof_state_rel ac k 0 0 (wordSem_state_locals_size_fupd
     (K (SOME 0)) (wordSem_state_locals_fupd (K LN) (wordSem_push_env x'
     (SOME (x''0,(x''1:'a word_prog),x''2,x''3)) s))) t' (CONS f' lens) 0)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_PushHandler_clock = prove
 (`!(t:('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (PushHandler F a b
     (k,(f:num),(f':num)),stackSem_state_clock_fupd (K clk) t) =
   (FST (stackSem_evaluate (PushHandler F a b
     (k,(f:num),(f':num)),(t:('a,'c,'ffi)stackSem_state))),
    (stackSem_state_clock_fupd (K clk) (SND (stackSem_evaluate
      (PushHandler F a b (k,(f:num),(f':num)),t)))))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_PopHandler_clock = prove
 (`!(t:('a,'c,'ffi)stackSem_state).
   let prog = PopHandler F (k,(f:num),(f':num)) stack_Skip in
   stackSem_evaluate (prog,stackSem_state_clock_fupd (K clk) t) =
   (FST (stackSem_evaluate (prog,(t:('a,'c,'ffi)stackSem_state))),
    (stackSem_state_clock_fupd (K clk) (SND (stackSem_evaluate
      (prog,t)))))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_PopHandler_seq = prove
 (`!prog (t:('a,'c,'ffi)stackSem_state).
   stackSem_evaluate (PopHandler F (k,f,f') prog,t) =
   stackSem_evaluate (stack_Seq (PopHandler F (k,f,f') stack_Skip) prog,t)`,
  CHEAT_TAC);;

(* [local] *)
let ALL_DISTINCT_MEM_toAList_fromAList = prove
 (`ALL_DISTINCT (MAP FST ls) ==>
   (MEM x (toAList (fromAList ls)) <=>
   MEM x ls)`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_code_domain = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   sptree_domain (wordSem_state_code s) SUBSET sptree_domain
     (stackSem_state_code t)`,
  CHEAT_TAC);;

let get_labels_wStackLoad = prove
 (`!xs p. stackSem_get_labels (wStackLoad xs p) = stackSem_get_labels p`,
  CHEAT_TAC);;

let loc_check_SUBSET = prove
 (`subspt s t ==>
   loc_check s SUBSET loc_check t`,
  CHEAT_TAC);;

let MAP_FST_compile_word_to_stack = prove
 (`!ac perf k ps bm ps' bm'.
    compile_word_to_stack ac perf k ps bm = (ps',bm') ==> MAP FST ps' =
      MAP FST ps`,
  CHEAT_TAC);;

let wLive_LENGTH = prove
 (`!a bs c q bs'.
   wLive a bs c = (q,bs') /\
   LENGTH (append (FST bs)) <= SND bs ==>
   LENGTH (append (FST bs')) <= SND bs' /\
   SND bs - LENGTH (append (FST bs)) = SND bs' - LENGTH (append (FST bs'))`,
  CHEAT_TAC);;

let comp_IMP_LENGTH = prove
 (`!ac perf c1 bs r q1 bs'.
   word_to_stack_comp ac perf c1 bs r = (q1,bs') /\
   LENGTH (append (FST bs)) <= SND bs ==>
   LENGTH (append (FST bs')) <= SND bs' /\
   SND bs - LENGTH (append (FST bs)) = SND bs' - LENGTH (append (FST bs'))`,
  CHEAT_TAC);;

let compile_prog_LENGTH = prove
 (`word_to_stack_compile_prog ac perf prog arg reg (bm,i) = (prog',fs',bm',i')
  /\
   LENGTH (append bm) <= i ==>
   LENGTH (append bm') <= i' /\
   i - LENGTH (append bm) = i' - LENGTH (append bm')`,
  CHEAT_TAC);;

let compile_word_to_stack_IMP_LENGTH = prove
 (`!code k bm i progs fs bm' i'.
   compile_word_to_stack ac perf k code (bm,i) = (progs,fs,bm',i') /\
   LENGTH (append bm) <= i ==>
   LENGTH (append bm') <= i' /\
   i - LENGTH (append bm) = i' - LENGTH (append bm')`,
  CHEAT_TAC);;

(* Used in backendProof *)
let compile_word_to_stack_bitmaps = prove
 (`word_to_stack_compile c F p = (bitmaps,c2,prog1) ==>
    (match bitmaps with [] -> F | CONS h v1 -> (n2w 4) = h)
      /\ word_to_stack_config_bitmaps_length c2 = LENGTH bitmaps`,
  CHEAT_TAC);;

(* [local] *)
let compile_word_to_stack_IMP_ALOOKUP = prove
 (`!code k bs i progs fs bs' i' n arg_count word_prog x.
     compile_word_to_stack ac perf k code (bs,i) = (progs,fs,bs',i') /\
     ALOOKUP code n = SOME (arg_count,word_prog) /\
     LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH x /\
     isPREFIX (append bs') (DROP (i - LENGTH (append bs)) x) ==>
     (?bs i bs2 i2 f stack_prog.
       word_to_stack_compile_prog ac perf word_prog arg_count k (bs,i) =
         (stack_prog,f,(bs2,i2)) /\
       LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH x /\
       isPREFIX (append bs2) (DROP (i - LENGTH (append bs)) x) /\
       ALOOKUP progs n = SOME stack_prog)`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:5719-5752: the ML values that the
   definitions below antiquote *)

(* HOL4 word_to_stackProofScript.sml:5754: ML code, not ported *)

(* comp_correct *)
let word_to_stackProof_comp_correct = prove
 (`(!(prog:'a word_prog) (s:('a,num#'c,'ffi)wordSem_state).
      !k f f' res s1 t bs n bs' n' sprog lens.
      (wordSem_evaluate (prog,s) = (res,s1)) /\ ~(res = SOME wordSem_Error)
        /\
      word_to_stackProof_state_rel ac k f f' s t lens 0 /\
      post_alloc_conventions k prog /\
      flat_exp_conventions prog /\
      word_to_stack_comp ac F prog (bs,n) (k,f,f') = (sprog,(bs',n')) /\
      LENGTH (append bs) <= n /\ n - LENGTH (append bs) <= LENGTH
        (stackSem_state_bitmaps t) /\
      isPREFIX (append bs') (DROP (n - LENGTH (append bs))
        (stackSem_state_bitmaps t)) /\
      stackSem_get_labels sprog SUBSET loc_check (stackSem_state_code t) /\
      max_var prog < 2 * f' + 2 * k ==>
      (?ck (t1:('a,'c,'ffi)stackSem_state) res1.
        (stackSem_evaluate (sprog,stackSem_state_clock_fupd (K
          (stackSem_state_clock t + ck)) t) = (res1,t1)) /\
        (if ~(OPTION_MAP compile_result res = res1) then res1 = SOME
          (stackSem_Halt (word_Word (n2w 2))) /\ ffi_state_io_events
          (stackSem_state_ffi
             t1) <<= ffi_state_io_events (wordSem_state_ffi s1) /\
             the (wordSem_state_stack_limit s1 + 1) (wordSem_state_stack_max
               s1) > wordSem_state_stack_limit s1
        else match res with NONE -> word_to_stackProof_state_rel ac k f f'
          s1 t1 lens 0
          | SOME (wordSem_Result _ ys) ->
             word_to_stackProof_state_rel ac k 0 0 s1 t1 lens (LENGTH ys -
               (k - 1)) /\
             (!i. i < LENGTH ys ==> (if i + 1 < k then
               (FLOOKUP (stackSem_state_regs t1) (i + 1) = SOME (EL i ys))
                 else ((\l n. oEL n l) (DROP (stackSem_state_stack_space t1)
                 (stackSem_state_stack t1)) (LENGTH ys - (i + 1)) = SOME (EL i
                 ys))))
          | SOME (wordSem_Exception _ y) ->
            (?l0 l.
            word_to_stackProof_state_rel ac k 0 0 (push_locals l0 l s1) t1
              (LASTN (wordSem_state_handler s + 1) lens) 0
              /\ wordSem_state_locals
            s1 = sptree_union (fromAList l) (fromAList l0) /\
            FLOOKUP (stackSem_state_regs t1) 1 = SOME y)
          | SOME (wordSem_Break _) -> word_to_stackProof_state_rel ac k f f'
            s1 t1 lens 0
          | SOME (wordSem_Continue _) -> word_to_stackProof_state_rel ac k f
            f' s1 t1 lens 0
          | SOME _ -> wordSem_state_ffi s1 = stackSem_state_ffi t1
            /\ wordSem_state_clock s1 = stackSem_state_clock t1)))`,
  CHEAT_TAC);;


(* HOL4 word_to_stackProofScript.sml:5790-5796: a proof *)

(* HOL4 word_to_stackProofScript.sml:5798-5853: a proof *)

let chunk_to_bits_bound = prove
 (`!ws.
     LENGTH ws < dimindex (:'a) ==> FAPPLY
     (chunk_to_bits ws:'a word) (LENGTH ws) /\
     (!i. LENGTH ws < i /\ i < dimindex (:'a) ==> ~(FAPPLY (chunk_to_bits
       ws:'a word) i))`,
  CHEAT_TAC);;

let chunk_to_bits_0 = prove
 (`FAPPLY
     (chunk_to_bits (CONS (b,w) words)) 0 <=> b`,
  CHEAT_TAC);;

let copy_words_for_pattern_thm = prove
 (`!words xs a off ys dm m.
     LENGTH words < dimindex (:'a) /\ const_addresses a words dm ==>
     copy_words_for_pattern (chunk_to_bits words) (LENGTH xs) (a:'a word)
       off
       (APPEND (APPEND xs (MAP SND words)) ys) dm m =
     SOME (LENGTH xs + LENGTH words,
           a + bytes_in_word * n2w (LENGTH words),
           const_writes a off words m)`,
  CHEAT_TAC);;

let word_msb_chunk_to_bits = prove
 (`LENGTH words < dimindex (:'a) /\ good_dimindex (:'a) ==>
   word_msb (chunk_to_bits words:'a word) = (LENGTH words = dimindex (:'a)
     - 1)`,
  CHEAT_TAC);;

let copy_words = prove
 (`const_addresses a words dm /\ good_dimindex (:'a) /\
   LENGTH words < dimindex (:'a) ==>
   copy_words (LENGTH xs) a off (APPEND (APPEND xs (chunk_to_bitmap words))
     ys) dm m =
     (if LENGTH words = dimindex (:'a) - 1 then
       copy_words (LENGTH xs + (LENGTH words + 1))
             (a + bytes_in_word * n2w (LENGTH words)) off
             (APPEND (APPEND xs (chunk_to_bitmap words)) ys) dm
             (const_writes a off words m)
     else SOME (a + bytes_in_word * n2w (LENGTH words),
             const_writes (a:'a word) off words m))`,
  CHEAT_TAC);;

let const_writes_append = prove
 (`!h t a off m.
     const_writes a off (APPEND h t) m =
     const_writes (a + bytes_in_word * n2w (LENGTH h)) off t
       (const_writes a off h m)`,
  CHEAT_TAC);;

let const_addresses_append = prove
 (`!xs ys dm a.
     const_addresses a (APPEND xs ys) dm <=>
     const_addresses a xs dm /\
     const_addresses (a + bytes_in_word * n2w (LENGTH xs)) ys dm`,
  CHEAT_TAC);;

let copy_words_correct = prove
 (`!words xs ys a off dm m.
     const_addresses a words dm /\ good_dimindex (:'a) ==>
     copy_words (LENGTH xs) (a:'a word) off
       (APPEND (APPEND xs (const_words_to_bitmap words (LENGTH words))) ys)
         dm m =
     SOME (a + bytes_in_word * n2w (LENGTH words),const_writes a off words
       m)`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:6040-6051: code that the source has in
   a comment *)

(* HOL4 word_to_stackProofScript.sml:6053-6117: a proof *)

(* HOL4 word_to_stackProofScript.sml:6119-6130: code that the source has in
   a comment *)

(* HOL4 word_to_stackProofScript.sml:6315-6326: a proof *)

(* HOL4 word_to_stackProofScript.sml:6328-6331: a proof *)

(* HOL4 word_to_stackProofScript.sml:6333-6354: a proof *)

(* HOL4 word_to_stackProofScript.sml:6356-6374: a proof *)

(* HOL4 word_to_stackProofScript.sml:6376-6392: a proof *)
  (*TODO remove by changing word_exp_def*)
(* HOL4 word_to_stackProofScript.sml:6394: a proof *)
  (*TODO remove by changing get_store_def*)
(* HOL4 word_to_stackProofScript.sml:6396-6403: a proof *)

(* HOL4 word_to_stackProofScript.sml:6405-6408: a proof *)

(* HOL4 word_to_stackProofScript.sml:6410-6420: a proof *)

(* HOL4 word_to_stackProofScript.sml:6422-6427: a proof *)

(* HOL4 word_to_stackProofScript.sml:6429-6492: a proof *)

(* HOL4 word_to_stackProofScript.sml:6494-6579: a proof *)

let stack_rel_aux_stack_size = prove
 (`!len k frame bits.
   stack_rel_aux len k frame bits ==>
   the (handler_val bits) (stack_size frame) = handler_val bits`,
  CHEAT_TAC);;

let abs_stack_CONS_NIL = prove
 (`abs_stack bm (CONS x rest) [] l = NONE`,
  CHEAT_TAC);;

(* [local] *)
let SUB_ADD_EQ = prove
 (`a <= b ==> a + (b - (a:num)) = b`,
  CHEAT_TAC);;

let abs_stack_LENGTH = prove
 (`!bitmaps wstack tstack lens astack.
   abs_stack bitmaps wstack tstack lens = SOME astack ==>
   handler_val astack = LENGTH tstack`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let abs_stack_empty' = prove
 (cake_as_vars (fun () ->
    `abs_stack bs xs [] lens = SOME stack <=> F`),
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:6626-6741: a proof *)

(* [local] *)
let evaluate_const_inst = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   (?(t':('a,'c,'ffi)stackSem_state).
   stackSem_evaluate ((\r w. stack_Inst (asm_Const r w)) (k + 1) i,t) =
     (NONE,t') /\ stackSem_state_clock
   t = stackSem_state_clock t' /\
   word_to_stackProof_state_rel ac k f f' s t' lens extra /\
   LENGTH (stackSem_state_stack t') = LENGTH (stackSem_state_stack t)
     /\ stackSem_state_stack_space t' = stackSem_state_stack_space t /\
   stackSem_get_var (k + 1) t' = (SOME (word_Word i)))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_const_inst_clock = prove
 (`stackSem_evaluate ((\r w. stack_Inst (asm_Const r w)) k
  i,stackSem_state_clock_fupd (K clk) t) =
   (I ## (\t. stackSem_state_clock_fupd (K clk) t)) (stackSem_evaluate
     ((\r w. stack_Inst (asm_Const r w)) k i,t))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:6767-6773: a proof *)
  (* prevent splitting *)
(* HOL4 word_to_stackProofScript.sml:6775-6903: a proof *)

(* HOL4 word_to_stackProofScript.sml:6905-6923: a proof *)

let EXISTS_PULL_FORALL1 = prove
 (`((?x. !y. (Abbrev (y = P)) ==> Q x y) <=> (!y. (Abbrev (y = P)) ==> (?x. Q
  x y)))`,
  CHEAT_TAC);;

let EXISTS_PULL_FORALL2 = prove
 (`((?x. !y z. P = (y,z) ==> Q x y z) <=> (!y z. P = (y,z) ==> (?x. Q x y
  z)))`,
  CHEAT_TAC);;

let EXISTS_PULL_FORALL3 = prove
 (`((?x. !y z a. P = (y,z,a) ==> Q x y z a) <=> (!y z a. P = (y,z,a) ==> (?x.
  Q x y z a)))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:6943-7070: a proof *)

(* HOL4 word_to_stackProofScript.sml:7072-7096: a proof *)

(* HOL4 word_to_stackProofScript.sml:7098-7123: a proof *)

(* HOL4 word_to_stackProofScript.sml:7125-7164: a proof *)

let flat_exp_conventions_ShareInst_exp_simp = prove
 (`flat_exp_conventions (word_ShareInst op v exp) ==>
   (?ad. exp = word_Var ad) \/
   (?ad offset. exp = word_Op asm_Add [word_Var ad; word_Const offset])`,
  CHEAT_TAC);;

let word_exp_Op_Add_0 = prove
 (`wordSem_word_exp s exp = SOME (word_Word x) <=>
     wordSem_word_exp s (word_Op asm_Add [exp; word_Const (n2w 0)]) = SOME
       (word_Word x)`,
  CHEAT_TAC);;

let evaluate_ShareInst_Var_eq_Op_Add = prove
 (`wordSem_evaluate (word_ShareInst op v (word_Var ad),s) =
     wordSem_evaluate (word_ShareInst op v (word_Op asm_Add [word_Var ad;
       word_Const (n2w 0)]),s)`,
  CHEAT_TAC);;

let share_load_lemma1 = prove
 (`share_inst op (2 * v) ad' s = (res,s1) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < f' + k /\
   k <= v /\
   (op = asm_Load \/ op = asm_Load8 \/ op = asm_Load16 \/ op = asm_Load32)
     /\ ~(res = SOME wordSem_Error) ==>
   (?t1. sh_mem_op op k ad' t =
       (OPTION_MAP compile_result res,t1) /\
   (((?f. (res = SOME (wordSem_FinalFFI f)) /\
     (wordSem_state_ffi s1 = stackSem_state_ffi t1) /\ (wordSem_state_clock
       s1 = stackSem_state_clock t1))) \/
   (res = NONE /\
     word_to_stackProof_state_rel ac k f f' s1
       (stackSem_state_stack_fupd (K (LUPDATE (THE (FLOOKUP
         (stackSem_state_regs t1) k))
         (stackSem_state_stack_space t1 + ((f + k) - (v + 1)))
           (stackSem_state_stack t1))) t1) lens 0 /\
       (?x. FLOOKUP (stackSem_state_regs t1) k = SOME x) /\
       (stackSem_state_stack_space t1 = stackSem_state_stack_space t) /\
       (LENGTH (stackSem_state_stack t1) = LENGTH (stackSem_state_stack
         t)))))`,
  CHEAT_TAC);;

let share_load_lemma2 = prove
 (`share_inst op (2 * v) ad' s = (res,s1) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < k /\
   (op = asm_Load \/ op = asm_Load8 \/ op = asm_Load16 \/ op = asm_Load32)
     /\ ~(res = SOME wordSem_Error) ==>
   (?t1.
     sh_mem_op op v ad' t =
       (OPTION_MAP compile_result res,t1) /\
     ((?f. (res = SOME (wordSem_FinalFFI f)) /\
       (wordSem_state_ffi s1 = stackSem_state_ffi t1)
         /\ (wordSem_state_clock s1 = stackSem_state_clock t1)) \/
     (res = NONE /\
       word_to_stackProof_state_rel ac k f f' s1 t1 lens 0)))`,
  CHEAT_TAC);;

let share_store_lemma1 = prove
 (`share_inst op (2 * v) ad' s = (res,s1) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   ~(v < k) /\
   (op = asm_Store \/ op = asm_Store8 \/ op = asm_Store16 \/ op =
     asm_Store32) /\ ~(res = SOME wordSem_Error) ==>
   (?t1.
     sh_mem_op op (k + 1) ad'
       (stackSem_state_regs_fupd (K (stackSem_state_regs t |+
           (k + 1,EL (stackSem_state_stack_space t + ((f + k) - (v + 1)))
             (stackSem_state_stack
                 t)))) t) =
       (OPTION_MAP compile_result res,t1) /\
     ((?fv'. (res = SOME (wordSem_FinalFFI fv')) /\
       (wordSem_state_ffi s1 = stackSem_state_ffi t1)
         /\ (wordSem_state_clock s1 = stackSem_state_clock t1)) \/
     (res = NONE /\
       word_to_stackProof_state_rel ac k f f' s1 t1 lens 0)))`,
  CHEAT_TAC);;

let share_store_lemma2 = prove
 (`share_inst op (2 * v) ad' s = (res,s1) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < k /\
   (op = asm_Store \/ op = asm_Store8 \/ op = asm_Store16 \/ op =
     asm_Store32) /\ ~(res = SOME wordSem_Error) ==>
   (?t1.
     sh_mem_op op v ad' t =
       (OPTION_MAP compile_result res,t1) /\
     ((?fv'. (res = SOME (wordSem_FinalFFI fv')) /\
       (wordSem_state_ffi s1 = stackSem_state_ffi t1)
         /\ (wordSem_state_clock s1 = stackSem_state_clock t1)) \/
     (res = NONE /\
       word_to_stackProof_state_rel ac k f f' s1 t1 lens 0)))`,
  CHEAT_TAC);;

let evaluate_ShareInst_Load = prove
 (`wordSem_evaluate (word_ShareInst op (2 * v)
     (word_Op asm_Add [word_Var (2 * ad); word_Const offset]),s) = (res,s1)
       /\ ~(res = SOME wordSem_Error) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < f' + k /\
   ad < f' + k /\
   (op = asm_Load \/ op = asm_Load8 \/ op = asm_Load16 \/ op = asm_Load32)
     ==>
   (?ck t1.
     stackSem_evaluate
       (wShareInst op (2 * v) (Addr (2 * ad) offset)
         (k,f,f'),stackSem_state_clock_fupd (K (ck + stackSem_state_clock t))
         t) =
         (OPTION_MAP compile_result res,t1) /\
     ((?fv'. res = SOME (wordSem_FinalFFI fv') /\ wordSem_state_ffi
         s1 = stackSem_state_ffi t1 /\ wordSem_state_clock s1 =
           stackSem_state_clock t1) \/
     (res = NONE /\ word_to_stackProof_state_rel ac k f f' s1 t1 lens 0)))`,
  CHEAT_TAC);;

let evaluate_ShareInst_Store = prove
 (`wordSem_evaluate (word_ShareInst op (2 * v)
     (word_Op asm_Add [word_Var (2 * ad); word_Const offset]),s) = (res,s1)
       /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < f' + k /\
   ad < f' + k /\ ~(res = SOME wordSem_Error) /\
   (op = asm_Store \/ op = asm_Store8 \/ op = asm_Store16 \/ op =
     asm_Store32) ==>
   (?ck t1.
     stackSem_evaluate
       (wShareInst op (2 * v) (Addr (2 * ad) offset)
         (k,f,f'),stackSem_state_clock_fupd (K (ck + stackSem_state_clock t))
         t) =
         (OPTION_MAP compile_result res,t1) /\
     ((?fv'. res = SOME (wordSem_FinalFFI fv') /\ wordSem_state_ffi
         s1 = stackSem_state_ffi t1 /\ wordSem_state_clock s1 =
           stackSem_state_clock t1) \/
     (res = NONE /\ word_to_stackProof_state_rel ac k f f' s1 t1 lens 0)))`,
  CHEAT_TAC);;

let evaluate_ShareInst_correct_lemma = prove
 (`wordSem_evaluate (word_ShareInst op (2 * v)
     (word_Op asm_Add [word_Var (2 * ad); word_Const offset]),s) = (res,s1)
       /\ ~(res = SOME wordSem_Error) /\
   word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   v < f' + k /\
   ad < f' + k ==>
   (?ck t1.
     stackSem_evaluate
       (wShareInst op (2 * v) (Addr (2 * ad) offset)
         (k,f,f'),stackSem_state_clock_fupd (K (ck + stackSem_state_clock t))
         t) =
       (OPTION_MAP compile_result res,t1) /\
     ((res = NONE /\ word_to_stackProof_state_rel ac k f f' s1 t1 lens 0) \/
       (?fv'. res = SOME (wordSem_FinalFFI fv') /\ wordSem_state_ffi
         s1 = stackSem_state_ffi t1 /\ wordSem_state_clock s1 =
           stackSem_state_clock t1)))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:7528-7544: a proof *)

let compile_prog_stack_size = prove
 (`word_to_stack_compile_prog ac perf word_prog x k bs = (stack_prog,fs,bs2)
  ==>
   x - k <= fs`,
  CHEAT_TAC);;

(* TODO: clean up *)
(* HOL4 word_to_stackProofScript.sml:7554-7587: ML code, not ported *)

(* [local] *)
let SUB_SUB_SUB_MAX = prove
 (`a - b - (c - b) =
   a - MAX b c`,
  CHEAT_TAC);;

(* [local] *)
let MAX_LE = prove
 (`a <= b ==> MAX a b = b`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_thm = prove
 (`(copy_ret_aux k f 0 = stack_Skip) /\
   (copy_ret_aux k f (SUC n) =
   stack_list_Seq [stack_StackLoad k n; stack_StackStore k (n + f);
     copy_ret_aux k f n])`,
  CHEAT_TAC);;

let evaluate_copy_ret_Seq = prove
 (`stackSem_evaluate (copy_ret perf b kf vs k0,t) =
   stackSem_evaluate (stack_Seq (copy_ret perf b kf vs stack_Skip) k0,t)`,
  CHEAT_TAC);;

let evaluate_copy_ret_Seq' = prove
 (`stackSem_evaluate (copy_ret F is_handle (k,f,f') vs k0,t) =
   let n = num_stack_ret k vs in
   stackSem_evaluate (stack_Seq (copy_ret_aux k (if is_handle then f + 3
     else f) n) (SeqStackFree n k0),t)`,
  CHEAT_TAC);;

let get_labels_copy_ret = prove
 (`stackSem_get_labels (copy_ret perf is_handle kf vs q) =
  stackSem_get_labels q`,
  CHEAT_TAC);;

let evaluate_copy_ret_aux = prove
 (`!k f n t. stackSem_state_use_stack
   t /\ ~(f = 0) /\ f <= LENGTH (stackSem_state_stack t) -
     (stackSem_state_stack_space t + n) ==>
   (?t'.
   stackSem_evaluate (copy_ret_aux k f n,t) = (NONE,t') /\
   (?t'_stack t'_regs.
    t' = stackSem_state_regs_fupd (K t'_regs) (stackSem_state_stack_fupd (K
      t'_stack) t) /\
    LENGTH t'_stack = LENGTH (stackSem_state_stack t)
      /\ stackSem_state_stack_space
    t' = stackSem_state_stack_space t /\
    DROP (f + n + stackSem_state_stack_space t') t'_stack =
    DROP (f + n + stackSem_state_stack_space t) (stackSem_state_stack t) /\
    (!i. ~(i = k) ==> stackSem_get_var i t' = stackSem_get_var i t) /\
    (!m. m < f - n ==>
    EL m (DROP (n + stackSem_state_stack_space t') t'_stack) =
    EL m (DROP (n + stackSem_state_stack_space t) (stackSem_state_stack t)))
      /\
    (let
      stack' = DROP (stackSem_state_stack_space t') t'_stack in let
      stack'' = DROP (stackSem_state_stack_space t) (stackSem_state_stack t)
        in
      !x. x < n ==> EL (x + f) stack' = EL x stack'')))`,
  CHEAT_TAC);;

let evaluate_copy_ret_aux_clock = prove
 (`!t.
     stackSem_evaluate (copy_ret_aux k f n,stackSem_state_clock_fupd (K clk)
       t) =
     (I ## (\t. stackSem_state_clock_fupd (K clk) t)) (stackSem_evaluate
       (copy_ret_aux k f n,t))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:7717-7720: ML code, not ported *)

(* HOL4 word_to_stackProofScript.sml:7722: ML code, not ported *)

(* [local] *)
let evaluate_cont_loop_handler = prove
 (`wordSem_evaluate (c,s) = (res,s1) /\ wordSem_cont_loop res ==>
  wordSem_state_handler s1 = wordSem_state_handler s`,
  CHEAT_TAC);;

(* [local] *)
let get_labels_loc_check_subspt = prove
 (`stackSem_get_labels p SUBSET loc_check c1 /\ subspt c1 c2 ==>
  stackSem_get_labels p SUBSET loc_check c2`,
  CHEAT_TAC);;

(* state_rel_dec_clock[local] *)
let word_to_stackProof_state_rel_dec_clock = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens extra ==>
   word_to_stackProof_state_rel ac k f f' (wordSem_dec_clock s)
     (stackSem_dec_clock t) lens extra`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_cut_state = prove
 (`word_to_stackProof_state_rel ac k f f' s t lens 0 /\
   wordSem_cut_state (names,LN) s = SOME s' ==>
   word_to_stackProof_state_rel ac k f f' s' t lens 0`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:7767-7798: a proof *)
    (* stack-overflow sub-case *)
(* HOL4 word_to_stackProofScript.sml:7800-7828: a proof *)
  (* non-stack-overflow: res_b = OPTION_MAP compile_result q, so IH's "else"
     branch gives us state_rel-like facts about r and t1_b per q. *)
(* HOL4 word_to_stackProofScript.sml:7831-7832: a proof *)
    (* cont_loop q: either q = NONE or q = SOME (Continue 0) *)
(* HOL4 word_to_stackProofScript.sml:7834-7835: a proof *)
      (* TimeOut: s1 = flush_state T r, res = SOME TimeOut *)
(* HOL4 word_to_stackProofScript.sml:7837-7846: a proof *)
    (* recursive case: clock ≠ 0, recurse with dec_clock *)
(* HOL4 word_to_stackProofScript.sml:7848-7908: a proof *)
    (* passthrough: s1 = r, stack exit_loop matches *)
(* HOL4 word_to_stackProofScript.sml:7910-7916: a proof *)
  (* Break 0: s1 = cut_state (exit_names,LN) r *)
(* HOL4 word_to_stackProofScript.sml:7918-7921: a proof *)


(* HOL4 word_to_stackProofScript.sml:7924-7933: a proof *)

(* HOL4 word_to_stackProofScript.sml:7935-8010: a proof *)
    (*preconditions for negation rules*)
(* HOL4 word_to_stackProofScript.sml:8012-8164: a proof *)

(* HOL4 word_to_stackProofScript.sml:8166-8202: a proof *)
    (* Two subgoals *)
(* HOL4 word_to_stackProofScript.sml:8204-8247: a proof *)
    (*TODO shouldn't be unfolding here*)
(* HOL4 word_to_stackProofScript.sml:8249-8251: a proof *)
    (*Get through the eval of stack_move*)
(* HOL4 word_to_stackProofScript.sml:8253-8335: a proof *)
      (*TODO this is very slow*)
(* HOL4 word_to_stackProofScript.sml:8337-8449: a proof *)
    (*This looks hacky but it works*)
(* HOL4 word_to_stackProofScript.sml:8451-8615: a proof *)
    (*hit stack limit during function call*)
(* HOL4 word_to_stackProofScript.sml:8617-8665: a proof *)
    (*2 subgoals*)
(* HOL4 word_to_stackProofScript.sml:8667-8823: a proof *)
      (* GC cutset *)
(* HOL4 word_to_stackProofScript.sml:8825-8901: a proof *)
      (* NON-GC cutset *)
(* HOL4 word_to_stackProofScript.sml:8903-9010: a proof *)
      (*because it can't be the top frame of word_state, which is NONE*)
(* HOL4 word_to_stackProofScript.sml:9012-9027: a proof *)
  (*Space to store handler case*)
(* HOL4 word_to_stackProofScript.sml:9029-9070: a proof *)
  (* Needs to go in wordSem?*)
(* HOL4 word_to_stackProofScript.sml:9072-9104: a proof *)
  (*Space to store args*)
(* HOL4 word_to_stackProofScript.sml:9106-9169: a proof *)
    (*TODO this is very slow*)
(* HOL4 word_to_stackProofScript.sml:9171-9232: a proof *)
  (*space for the function local var*)
(* HOL4 word_to_stackProofScript.sml:9234-9279: a proof *)
  (*This looks hacky but it works*)
(* HOL4 word_to_stackProofScript.sml:9281-9444: a proof *)
  (*hit stack limit during function call*)
(* HOL4 word_to_stackProofScript.sml:9446-9494: a proof *)
  (*2 subgoals*)
(* HOL4 word_to_stackProofScript.sml:9496-9674: a proof *)
    (*GC cutset*)
(* HOL4 word_to_stackProofScript.sml:9676-9751: a proof *)
    (*NON-GC cutset*)
(* HOL4 word_to_stackProofScript.sml:9753-9921: a proof *)
      (*GC cutset *)
(* HOL4 word_to_stackProofScript.sml:9923-10047: a proof *)

(* HOL4 word_to_stackProofScript.sml:10049-10054: a proof *)

(* HOL4 word_to_stackProofScript.sml:10056-10061: a proof *)

(* HOL4 word_to_stackProofScript.sml:10063: a proof *)

(* match original comp_correct shape: n, sprog, bs', n' are free *)
(* HOL4 word_to_stackProofScript.sml:10066-10072: ML code, not ported *)

(* evaluate_Seq_Skip[local] *)
let word_to_stackProof_evaluate_Seq_Skip = prove
 (`stackSem_evaluate (stack_Seq stack_Skip p,s) = stackSem_evaluate (p,s)`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:10080-10088: ML code, not ported *)

(* [local] *)
let comp_Call = prove
 (`!start' (s:('a,num#'c,'ffi)wordSem_state) k res s1 t lens.
       wordSem_evaluate (word_Call NONE (SOME start') [0] NONE,s) = (res,s1)
         /\ ~(res = SOME wordSem_Error) /\ word_to_stackProof_state_rel ac k 0
         0 s t lens 0 ==>
       (?ck (t1:('a,'c,'ffi)stackSem_state) res1.
         stackSem_evaluate (stack_Call NONE (INL start')
           NONE,stackSem_state_clock_fupd (K (stackSem_state_clock t + ck)) t)
           =
         (res1,t1) /\ ~((n2w 1) = ((n2w 0):'a word)) /\ ~((n2w 2) = ((n2w
           0):'a word)) /\
         (if OPTION_MAP compile_result res = res1 then wordSem_state_ffi
           s1 = stackSem_state_ffi t1 /\ wordSem_state_clock s1 =
             stackSem_state_clock t1
         else res1 = SOME (stackSem_Halt (word_Word (n2w 2)))
           /\ ffi_state_io_events (stackSem_state_ffi
           t1) <<= ffi_state_io_events (wordSem_state_ffi s1) /\
           the (wordSem_state_stack_limit s1 + 1) (wordSem_state_stack_max
             s1) > wordSem_state_stack_limit s1))`,
  CHEAT_TAC);;

(* state_rel_with_clock *)
let word_to_stackProof_state_rel_with_clock = prove
 (`word_to_stackProof_state_rel ac a 0 0 s t lens extra ==>
   word_to_stackProof_state_rel ac a 0 0 (wordSem_state_clock_fupd (K k)
     s) (stackSem_state_clock_fupd (K k) t) lens extra`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:10123-10131: the ML values that the
   definitions below antiquote *)

(* HOL4 word_to_stackProofScript.sml:10133-10134: ML code, not ported *)

(* [local] *)
let word_Call_NONE_not_Break_Continue = prove
 (`wordSem_evaluate (word_Call NONE dest args handler,s) = (res,s') ==>
   (!n. ~(res = SOME (wordSem_Break n))) /\ (!n. ~(res = SOME
     (wordSem_Continue n)))`,
  CHEAT_TAC);;

(* [local] *)
let stack_Call_NONE_not_Break_Continue = prove
 (`stackSem_evaluate (stack_Call NONE dest handler,s) = (res,s') ==>
   (!n. ~(res = SOME (stackSem_Break n))) /\ (!n. ~(res = SOME
     (stackSem_Continue n)))`,
  CHEAT_TAC);;

let state_rel_IMP_semantics = prove
 (`word_to_stackProof_state_rel ac k 0 0 ((s:('a,num#'c,'ffi)wordSem_state))
  ((t:('a,'c,'ffi)stackSem_state)) lens 0 /\ ~(wordSem_semantics s (start:num)
  = ffi_Fail) ==>
   stackSem_semantics start t IN extend_with_resource_limit
     {wordSem_semantics s start}`,
  CHEAT_TAC);;

let init_state_ok_def = new_definition
  `init_state_ok ac k (t:('a,'c,'ffi)stackSem_state) coracle <=>
     4 < k /\ good_dimindex (:'a) /\ 8 <= dimindex (:'a)
       /\ stackSem_state_use_stack
     t /\ stackSem_state_use_store t /\ stackSem_state_use_alloc t
       /\ gc_fun_ok (stackSem_state_gc_fun t) /\ stackSem_state_stack_space
     t <= LENGTH (stackSem_state_stack t) /\
     FLOOKUP (stackSem_state_regs t) 0 = SOME (word_Loc 1 0) /\
     LENGTH (stackSem_state_bitmaps t) + 1 < dimword (:'a) /\
     [(n2w 4)] <<= stackSem_state_bitmaps t /\
     LENGTH (stackSem_state_stack t) < dimword (:'a) /\
     DROP (stackSem_state_stack_space t) (stackSem_state_stack t) =
       [word_Word (n2w 0)] /\
     Handler IN FDOM (stackSem_state_store t) /\
     LENGTH (stackSem_state_bitmaps t) + LENGTH (buffer_buffer
       (stackSem_state_data_buffer t)) + buffer_space_left
       (stackSem_state_data_buffer
        t) + 1 < dimword (:'a) /\ stackSem_state_compile_oracle
     t = (\n.
       let ((bm0,cfg),progs) = coracle n in
       let (progs,fs,bm) = compile_word_to_stack ac F k progs (misc_Nil,bm0)
         in
         (cfg,progs,append (FST bm))) /\
     (!n. let ((bm0,cfg),progs) = coracle n in
         ALL (post_alloc_conventions k o SND o SND) progs /\
         ALL (flat_exp_conventions o SND o SND) progs /\
         ALL ((\x y. ~(x = y)) raise_stub_location o FST) progs /\
         ALL ((\x y. ~(x = y)) word_store_consts_stub_location o FST) progs
           /\
         (n = 0 ==> bm0 = LENGTH (stackSem_state_bitmaps t)))`;;

let word_to_stackProof_make_init_def = new_definition
  `word_to_stackProof_make_init ac k (t:('a,'c,'ffi)stackSem_state) code
  coracle =
     mk_wordSem_state (sptree_insert 0 (word_Loc 1 0) LN) (SOME 0)
       (stackSem_state_fp_regs t) (stackSem_state_store t \\ Handler) []
       (LENGTH (stackSem_state_stack t)) (stack_size ([]:('a stack_frame)
       list)) (sptree_mapi (\n (arg_count,prog). FST (SND
       (word_to_stack_compile_prog ac F prog arg_count k (misc_Nil,0)))) code)
       (stackSem_state_memory t) (stackSem_state_mdomain t)
       (stackSem_state_sh_mdomain t) (K I) (\(bm0,cfg) progs.
       let (progs,fs,bm) = compile_word_to_stack ac F k progs (misc_Nil,bm0)
         in
       OPTION_MAP (\(bytes,cfg). (bytes,append (FST bm),(SND bm,cfg)))
         (stackSem_state_compile t cfg progs)) coracle
           (stackSem_state_code_buffer t) (stackSem_state_data_buffer t)
           (stackSem_state_gc_fun t) 0 (stackSem_state_clock t) 0 code
           (stackSem_state_be t) (stackSem_state_ffi t)
   // Not sure about Nil,0`;;

(* [local] *)
let init_state_ok_IMP_state_rel = prove
 (`sptree_lookup raise_stub_location (stackSem_state_code t) = SOME (raise_stub
  F k) /\
   sptree_lookup word_store_consts_stub_location (stackSem_state_code t) =
     SOME (store_consts_stub k) /\
    (!n word_prog arg_count.
       (sptree_lookup n code = SOME (arg_count,word_prog)) ==>
       post_alloc_conventions k word_prog /\
       flat_exp_conventions word_prog /\
       (?bs i bs2 i2 f stack_prog.
         word_to_stack_compile_prog ac F word_prog arg_count k (bs,i) =
           (stack_prog,f,(bs2,i2)) /\
         LENGTH (append bs) <= i /\ i - LENGTH (append bs) <= LENGTH
           (stackSem_state_bitmaps t) /\
         isPREFIX (append bs2) (DROP (i - LENGTH (append bs))
           (stackSem_state_bitmaps t)) /\
         (sptree_lookup n (stackSem_state_code t) = SOME stack_prog))) /\
    sptree_domain (stackSem_state_code t) =
      raise_stub_location INSERT word_store_consts_stub_location INSERT
        sptree_domain code /\
    init_state_ok ac k t coracle ==>
    word_to_stackProof_state_rel ac k 0 0 (word_to_stackProof_make_init ac
      k t code coracle) (t:('a,'c,'ffi)stackSem_state) [] 0`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:10467-10471: ML code, not ported *)

let state_rel_IMP_semantics' = prove
 (`word_to_stackProof_state_rel ac k 0 0 ((s:('a,num#'c,'ffi)wordSem_state))
  ((t:('a,'c,'ffi)stackSem_state)) lens 0 /\ ~(wordSem_semantics s (start:num)
  = ffi_Fail) /\
   word_lang_safe_for_space ((s:('a,num#'c,'ffi)wordSem_state)) start ==>
   stackSem_semantics start t = wordSem_semantics s start`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:10703-10707: ML code, not ported *)

(* compile_semantics *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_to_stackProof_compile_semantics = prove
 (cake_as_vars (fun () ->
    `stackSem_state_code
         ((t:('a,'c,'ffi)stackSem_state)) = fromAList (SND (SND (SND
           (word_to_stack_compile asm_conf F code)))) /\
         k = (asm_config_reg_count asm_conf - (5 + LENGTH
           (asm_config_avoid_regs asm_conf))) /\
         init_state_ok asm_conf k t coracle /\
         (ALOOKUP code raise_stub_location = NONE) /\
         (ALOOKUP code word_store_consts_stub_location = NONE) /\
         FST (word_to_stack_compile asm_conf F code) <<=
           stackSem_state_bitmaps t /\
         ALL (\(n,m,prog). flat_exp_conventions prog /\
         post_alloc_conventions (asm_config_reg_count asm_conf - (5 +
           LENGTH (asm_config_avoid_regs asm_conf))) prog) code
           /\ ~(wordSem_semantics (word_to_stackProof_make_init asm_conf k t
           (fromAList code) coracle) start = ffi_Fail) ==>
         stackSem_semantics start t IN
         extend_with_resource_limit' (word_lang_safe_for_space
                        (word_to_stackProof_make_init asm_conf k t
                          (fromAList code) coracle) start)
             {wordSem_semantics (word_to_stackProof_make_init asm_conf k
               t (fromAList code) coracle) start}`),
  CHEAT_TAC);;

(* [local] *)
let stack_move_no_labs = prove
 (`!n a b c p.
   stackProps_extract_labels p = [] ==>
   stackProps_extract_labels (stack_move n a b c p) = []`,
  CHEAT_TAC);;

(* [local] *)
let extract_labels_copy_ret_aux = prove
 (`!k f n. stackProps_extract_labels (copy_ret_aux k f n) = []`,
  CHEAT_TAC);;
add_simp extract_labels_copy_ret_aux;;

(* [local] *)
let extract_labels_copy_ret = prove
 (`stackProps_extract_labels (copy_ret perf b kf vs kont) =
  stackProps_extract_labels kont`,
  CHEAT_TAC);;
add_simp extract_labels_copy_ret;;

(* [local] *)
let extract_labels_wStackLoad_Skip = prove
 (`stackProps_extract_labels (wStackLoad xs stack_Skip) = []`,
  CHEAT_TAC);;
add_simp extract_labels_wStackLoad_Skip;;


(* [local] *)
let extract_labels_stack_move_StackAlloc = prove
 (`!n start' offset i.
     stackProps_extract_labels (stack_move n start' offset i
       (stack_StackAlloc k)) = []`,
  CHEAT_TAC);;
add_simp extract_labels_stack_move_StackAlloc;;

let word_to_stack_lab_pres = prove
 (`!ac perf p bs kf.
     wordConvs_extract_labels p = stackProps_extract_labels (FST
       (word_to_stack_comp ac perf p bs kf))`,
  CHEAT_TAC);;

let word_to_stack_compile_lab_pres = prove
 (`ALL (\(n,m,p).
   let labs = wordConvs_extract_labels p in
   ALL (\(l1,l2). l1 = n /\ ~(l2 = 0) /\ ~(l2 = 1)) labs /\
   ALL_DISTINCT labs) prog ==>
   (let (bytes,c,f,p) = word_to_stack_compile asm_conf F prog in
     MAP FST p = (CONS raise_stub_location (CONS
       word_store_consts_stub_location (MAP FST prog))) /\
     ALL (\(n,p).
       let labs = stackProps_extract_labels p in
       ALL (\(l1,l2). l1 = n /\ ~(l2 = 0) /\ ~(l2 = 1)) labs /\
       ALL_DISTINCT labs) p)`,
  CHEAT_TAC);;

let compile_word_to_stack_lab_pres = prove
 (`!p perf b q r.
   compile_word_to_stack ac perf k p b = (q,r) /\
   ALL (\(l,m,e).
     ALL (\(l1,l2). (l1 = l) /\ (~(l2 = 0)) /\ (~(l2 = 1)))
       (wordConvs_extract_labels e) /\
     ALL_DISTINCT (wordConvs_extract_labels e)) p ==>
   ALL (\(l,e).
     ALL (\(l1,l2). (l1 = l) /\ (~(l2 = 0)) /\ (~(l2 = 1)))
       (stackProps_extract_labels e) /\
     ALL_DISTINCT (stackProps_extract_labels e)) q`,
  CHEAT_TAC);;

(* [local] *)
let EVEN_DIV_2_props = prove
 (`a MOD 2 = 0 /\ b MOD 2 = 0 ==>
   (~(a = b) ==> ~(a DIV 2 = b DIV 2)) /\ (~(a = 0) ==> ~(a DIV 2 = 0))`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:10956: ML code, not ported *)

(* [local] *)
let call_dest_stack_asm_name = prove
 (`call_dest d a k = (q0,d') ==>
   stack_asm_name c q0 /\
   (match d' with
     INR r -> r <= (FST k) + 1
   | INL l -> T)`,
  CHEAT_TAC);;

(* [local] *)
let wLive_stack_asm_name = prove
 (`(FST kf) + 1 < asm_config_reg_count c - LENGTH (asm_config_avoid_regs c) /\
   wLive q bs kf = (q1,bs') ==>
   stack_asm_name c q1`,
  CHEAT_TAC);;

(* [local] *)
let stack_move_stack_asm_name = prove
 (`!n start' offset i p.
   stack_asm_name c (stack_move n start' offset i p) <=> stack_asm_name c
     p`,
  CHEAT_TAC);;
add_simp stack_move_stack_asm_name;;

(* [local] *)
let copy_ret_aux_stack_asm_name = prove
 (`!k f n. stack_asm_name c (copy_ret_aux k f n)`,
  CHEAT_TAC);;
add_simp copy_ret_aux_stack_asm_name;;

(* [local] *)
let copy_ret_stack_asm_name = prove
 (`stack_asm_name c (copy_ret perf b kf vs kont) <=> stack_asm_name c kont`,
  CHEAT_TAC);;
add_simp copy_ret_stack_asm_name;;

let word_to_stack_stack_asm_name_lem = prove
 (`!c perf p bs kf.
   perf = F /\
   post_alloc_conventions (FST kf) p /\
   full_inst_ok_less c p /\
   (asm_config_two_reg_arith c ==> every_inst two_reg_inst p) /\
   (no_share_inst p \/ ~(asm_config_ISA c = Ag32)) /\
   (FST kf) + 1 < asm_config_reg_count c - LENGTH (asm_config_avoid_regs c)
     /\
   4 < (FST kf) ==>
   stack_asm_name c (FST (word_to_stack_comp c perf p bs kf))`,
  CHEAT_TAC);;

(* [local] *)
let call_dest_stack_asm_remove = prove
 (`(FST k) + 1 < asm_config_reg_count c - LENGTH (asm_config_avoid_regs c) /\
   call_dest d a k = (q0,d') ==>
   stack_asm_remove c q0 /\
   (match d' with
     INR r -> r <= (FST k) + 1
   | INL l -> T)`,
  CHEAT_TAC);;

(* [local] *)
let wLive_stack_asm_remove = prove
 (`(FST kf) + 1 < asm_config_reg_count c - LENGTH (asm_config_avoid_regs c) /\
   wLive q bs kf = (q1,bs') ==>
   stack_asm_remove c q1`,
  CHEAT_TAC);;

(* [local] *)
let stack_move_stack_asm_remove = prove
 (`!n start' offset i p.
   reg_name i c ==>
   (stack_asm_remove c (stack_move n start' offset i p) <=>
     stack_asm_remove c p)`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_stack_asm_remove = prove
 (`!k f n.
   reg_name k c ==>
   stack_asm_remove c (copy_ret_aux k f n)`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_stack_asm_remove = prove
 (`reg_name (FST kf) c ==>
   (stack_asm_remove c (copy_ret F b kf vs kont) <=> stack_asm_remove c
     kont)`,
  CHEAT_TAC);;

let word_to_stack_stack_asm_remove_lem = prove
 (`!(c:'a asm_config) perf (p:'a word_prog) bs kf.
   (FST kf) + 1 < asm_config_reg_count c - LENGTH (asm_config_avoid_regs c)
     /\ perf = F ==>
   stack_asm_remove c (FST (word_to_stack_comp c perf p bs kf))`,
  CHEAT_TAC);;

let word_to_stack_stack_asm_convs = prove
 (`ALL (\(n,m,p).
     full_inst_ok_less c p /\
     (asm_config_two_reg_arith c ==> every_inst two_reg_inst p) /\
     (no_share_inst p \/ ~(asm_config_ISA c = Ag32)) /\
     post_alloc_conventions (asm_config_reg_count c - (LENGTH
       (asm_config_avoid_regs c) + 5)) p) progs /\
     4 < (asm_config_reg_count c - (LENGTH (asm_config_avoid_regs c) + 5))
       ==>
   ALL (\(n,p). stack_asm_name c p /\ stack_asm_remove c p) (SND (SND (SND
     (word_to_stack_compile c F progs))))`,
  CHEAT_TAC);;

let stack_move_alloc_arg = prove
 (`!n st off i p.
     alloc_arg p ==>
     alloc_arg (stack_move n st off i p)`,
  CHEAT_TAC);;

(* [local] *)
let alloc_arg_copy_ret_aux = prove
 (`!k f n.
   alloc_arg (copy_ret_aux k f n)`,
  CHEAT_TAC);;

(* [local] *)
let alloc_arg_copy_ret = prove
 (`(alloc_arg (copy_ret perf b kf vs kont) <=> alloc_arg kont)`,
  CHEAT_TAC);;
add_simp alloc_arg_copy_ret;;

let word_to_stack_alloc_arg = prove
 (`!c perf p n args.
     perf = F ==>
     alloc_arg (FST (word_to_stack_comp c perf p n args))`,
  CHEAT_TAC);;

let stack_move_reg_bound = prove
 (`!n st off i p k.
     i < k /\
     reg_bound p k ==>
     reg_bound (stack_move n st off i p) k`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_reg_bound = prove
 (`!k f n.
   reg_bound (copy_ret_aux k f n) (k + 2)`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_reg_bound = prove
 (`reg_bound kont (k + 2) ==>
   (reg_bound (copy_ret perf b (k,f,f') vs kont) (k + 2))`,
  CHEAT_TAC);;

let word_to_stack_reg_bound = prove
 (`!c perf p n args.
     post_alloc_conventions (FST args) p /\
     4 <= FST args /\ perf = F ==>
     reg_bound (FST (word_to_stack_comp c perf p n args)) (FST args + 2)`,
  CHEAT_TAC);;

let stack_move_call_args = prove
 (`!n st off i p.
     call_args p 1 2 3 4 0 ==>
     call_args (stack_move n st off i p) 1 2 3 4 0`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_call_args = prove
 (`!k f n.
   call_args (copy_ret_aux k f n) 1 2 3 4 0`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_call_args = prove
 (`call_args (copy_ret perf b kf vs kont) 1 2 3 4 0 <=>
   call_args kont 1 2 3 4 0`,
  CHEAT_TAC);;
add_simp copy_ret_call_args;;

let word_to_stack_call_args = prove
 (`!c perf p n args.
     post_alloc_conventions (FST args) p /\ perf = F ==>
     call_args (FST (word_to_stack_comp c perf p n args)) 1 2 3 4 0`,
  CHEAT_TAC);;

(* HOL4 word_to_stackProofScript.sml:11585-11587: ML code, not ported *)

let reg_bound_mono = prove
 (`!p k k'.
     reg_bound p k /\
     k <= k' ==>
     reg_bound p k'`,
  CHEAT_TAC);;

(* Gluing all the conventions together *)
let word_to_stack_stack_convs = prove
 (`word_to_stack_compile ac F p = (bytes,c',f',p') /\
   ALL (post_alloc_conventions k) (MAP (SND o SND) p) /\
   k = (asm_config_reg_count ac - (5 + LENGTH (asm_config_avoid_regs ac)))
     /\
   4 <= k ==>
   ALL alloc_arg (MAP SND p') /\
   ALL (\p. reg_bound p (k + 2)) (MAP SND p') /\
   ALL (\p. call_args p 1 2 3 4 0) (MAP SND p')`,
  CHEAT_TAC);;

let compile_word_to_stack_convs = prove
 (`!p bm q bm'.
    compile_word_to_stack c F k p bm = (q,bm') /\
    ALL (\(n,m,p).
      full_inst_ok_less c p /\
      (asm_config_two_reg_arith c ==> every_inst two_reg_inst p) /\
      (no_share_inst p \/ ~(asm_config_ISA c = Ag32)) /\
      post_alloc_conventions k p) p /\ 4 < k /\ k + 1 < asm_config_reg_count
        c - LENGTH (asm_config_avoid_regs c) ==>
    ALL (\(x,y).
      stack_asm_name c y /\
      stack_asm_remove c y /\
      alloc_arg y /\
      reg_bound y (k + 2) /\
      call_args y 1 2 3 4 0) q`,
  CHEAT_TAC);;

(* this is the only property needed of the wRegs  *)
(* HOL4 word_to_stackProofScript.sml:11698-11703: a theorem that HOL4 states
   as the value of an ML expression: get_code_labels_wReg *)

(* [local] *)
let get_code_handler_labels_wStackLoad = prove
 (`!ls.
   stackProps_get_code_labels (wStackLoad ls x) = stackProps_get_code_labels
     x /\
   stack_get_handler_labels n (wStackLoad ls x) = stack_get_handler_labels
     n x`,
  CHEAT_TAC);;

(* [local] *)
let wLive_code_labels = prove
 (`wLive q bs kf = (q',bs') ==>
   stackProps_get_code_labels q' = {}`,
  CHEAT_TAC);;

(* [local] *)
let stack_move_code_labels = prove
 (`!a b c d e.
   stackProps_get_code_labels (stack_move a b c d e) =
     stackProps_get_code_labels e`,
  CHEAT_TAC);;

(* [local] *)
let get_code_handler_labels_copy_ret_aux = prove
 (`!k f n.
   stackProps_get_code_labels (copy_ret_aux k f n) = {} /\
   stack_get_handler_labels m (copy_ret_aux k f n) = {}`,
  CHEAT_TAC);;

(* [local] *)
let get_code_handler_labels_copy_ret = prove
 (`stackProps_get_code_labels (copy_ret perf b kf vs kont) =
   stackProps_get_code_labels kont /\
   stack_get_handler_labels m (copy_ret perf b kf vs kont) =
   stack_get_handler_labels m kont`,
  CHEAT_TAC);;
add_simp get_code_handler_labels_copy_ret;;

let word_to_stack_comp_code_labels = prove
 (`!c perf prog bs kf n.
     good_handlers n prog /\ perf = F ==>
     stackProps_get_code_labels (FST (word_to_stack_comp c perf prog bs kf))
       SUBSET
     (raise_stub_location,0) INSERT
       (word_store_consts_stub_location,0) INSERT
         ((IMAGE (\n. (n,0)) (wordConvs_get_code_labels prog)) UNION
          stack_get_handler_labels n (FST (word_to_stack_comp c perf prog
            bs kf)))`,
  CHEAT_TAC);;

let compile_word_to_stack_code_labels = prove
 (`!ac perf k p bs p' bs'.
   ALL (\(n,m,pp). good_handlers n pp) p /\
   perf = F /\
   compile_word_to_stack ac perf k p bs = (p',bs') ==>
   // every label in the compiled code
   UNIONS (IMAGE stackProps_get_code_labels (set_of_list (MAP SND p')))
     SUBSET
   (raise_stub_location,0) INSERT
   (word_store_consts_stub_location,0) INSERT (
   // either came from wordLang
   IMAGE (\n. (n,0)) (UNIONS (set_of_list (MAP (\(n,m,pp).
     (wordConvs_get_code_labels pp)) p))) UNION
   // or has been introduced into the handler labels
   UNIONS (set_of_list (MAP (\(n,pp). (stack_get_handler_labels n pp))
     p')))`,
  CHEAT_TAC);;

let word_to_stack_good_code_labels = prove
 (`word_to_stack_compile asm_conf F progs = (bytes,bs,fs,prog') /\
   wordConvs_good_code_labels progs elabs ==>
   stack_good_code_labels prog' elabs`,
  CHEAT_TAC);;

let word_to_stack_good_code_labels_incr = prove
 (`raise_stub_location IN elabs /\
   word_store_consts_stub_location IN elabs /\
   compile_word_to_stack ac F k prog bs = (prog',fs',bs') ==>
   wordConvs_good_code_labels prog elabs ==>
   stack_good_code_labels prog' elabs`,
  CHEAT_TAC);;

(* [local] *)
let sub_union_lemma = prove
 (`x SUBSET y ==> x SUBSET y UNION z`,
  CHEAT_TAC);;

let word_to_stack_good_handler_labels = prove
 (`ALL (\(n,m,pp). good_handlers n pp) prog ==>
   word_to_stack_compile asm_conf F prog = (bytes,bs,fs,prog') ==>
   stack_good_handler_labels prog'`,
  CHEAT_TAC);;

let word_to_stack_good_handler_labels_incr = prove
 (`ALL (\(n,m,pp). good_handlers n pp) prog ==>
   compile_word_to_stack ac F k prog bs = (prog',fs',bs') ==>
   stack_good_handler_labels prog'`,
  CHEAT_TAC);;

(* no_install is preserved *)

let wMoveAux_no_install_lem = prove
 (`!xs kf. stackProps_no_install (wMoveAux xs kf)`,
  CHEAT_TAC);;

let wStackLoad_no_install_lem = prove
 (`!l prog. stackProps_no_install (wStackLoad l prog) = stackProps_no_install
  prog`,
  CHEAT_TAC);;

let wRegWrite1_no_install_lem = prove
 (`(!reg. stackProps_no_install (prog reg)) ==>
   stackProps_no_install (wRegWrite1 prog r kf)`,
  CHEAT_TAC);;

let wRegWrite2_no_install_lem = prove
 (`(!reg. stackProps_no_install (prog reg)) ==>
   stackProps_no_install (wRegWrite2 prog r kf)`,
  CHEAT_TAC);;

let wLive_no_install_lem = prove
 (`stackProps_no_install (FST (wLive live bs kf))`,
  CHEAT_TAC);;

let stack_move_no_install_lem = prove
 (`!n start' offset i p.
   stackProps_no_install (stack_move n start' offset i p) =
     stackProps_no_install p`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_no_install = prove
 (`!k f n.
   stackProps_no_install (copy_ret_aux k f n)`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_no_install = prove
 (`stackProps_no_install (copy_ret perf b kf vs kont) <=>
   stackProps_no_install kont`,
  CHEAT_TAC);;
add_simp copy_ret_no_install;;

let comp_no_install = prove
 (`!ac perf prog bs kf prog' bs'.
     wordConvs_no_install prog /\
     word_to_stack_comp ac perf prog bs kf = (prog',bs') /\ perf = F ==>
     stackProps_no_install prog'`,
  CHEAT_TAC);;

let compile_word_to_stack_no_install = prove
 (`!ac perf k prog bs prog' fs' bs'.
     ALL (\(n,m,pp). wordConvs_no_install pp) prog /\
     compile_word_to_stack ac perf k prog bs = (prog',fs',bs') /\
     perf = F ==>
     ALL (\(a,p). stackProps_no_install p) prog'`,
  CHEAT_TAC);;

(* no_share_mem is preserved *)
let wMoveAux_no_shmemop_lem = prove
 (`!xs kf. no_shmemop (wMoveAux xs kf)`,
  CHEAT_TAC);;

let wStackLoad_no_shmemop_lem = prove
 (`!l prog. no_shmemop (wStackLoad l prog) = no_shmemop prog`,
  CHEAT_TAC);;

let wRegWrite1_no_shmemop_lem = prove
 (`(!reg. no_shmemop (prog reg)) ==>
   no_shmemop (wRegWrite1 prog r kf)`,
  CHEAT_TAC);;

let wRegWrite2_no_shmemop_lem = prove
 (`(!reg. no_shmemop (prog reg)) ==>
   no_shmemop (wRegWrite2 prog r kf)`,
  CHEAT_TAC);;

let wLive_no_shmemop_lem = prove
 (`no_shmemop (FST (wLive live bs kf))`,
  CHEAT_TAC);;

let stack_move_no_shmemop_lem = prove
 (`!n start' offset i p.
   no_shmemop (stack_move n start' offset i p) = no_shmemop p`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_aux_no_shmemop = prove
 (`!k f n.
   no_shmemop (copy_ret_aux k f n)`,
  CHEAT_TAC);;

(* [local] *)
let copy_ret_no_shmemop = prove
 (`no_shmemop (copy_ret perf b kf vs kont) <=>
   no_shmemop kont`,
  CHEAT_TAC);;
add_simp copy_ret_no_shmemop;;

(* [local] *)
let perf_call_prefix_no_shmemop = prove
 (`no_shmemop (perf_call_prefix l1 l2 kf0)`,
  CHEAT_TAC);;

(* [local] *)
let perf_call_suffix_no_shmemop = prove
 (`no_shmemop perf_call_suffix`,
  CHEAT_TAC);;

(* [local] *)
let PushHandler_no_shmemop = prove
 (`no_shmemop (PushHandler perf l1 l2 kff)`,
  CHEAT_TAC);;

(* [local] *)
let PopHandler_no_shmemop = prove
 (`no_shmemop (PopHandler perf kff prog) <=>
     no_shmemop prog`,
  CHEAT_TAC);;

(* [local] *)
let StackHandlerArgs_no_shmemop = prove
 (`no_shmemop (StackHandlerArgs perf dest arg_count kff)`,
  CHEAT_TAC);;

let comp_no_shmemop = prove
 (`!ac perf prog bs kf prog' bs'.
     no_share_inst prog /\
     word_to_stack_comp ac perf prog bs kf = (prog',bs') ==>
     no_shmemop prog'`,
  CHEAT_TAC);;

let compile_word_to_stack_no_share_inst = prove
 (`!ac perf k prog bs prog' fs' bs'.
     ALL (\(n,m,pp). no_share_inst pp) prog /\
     compile_word_to_stack ac perf k prog bs = (prog',fs',bs') ==>
     ALL (\(a,p). no_shmemop p) prog'`,
  CHEAT_TAC);;

let compile_no_shmemop = prove
 (`word_to_stack_compile cf F prog = (bs,fs,ns,prog') /\
   ALL (\(n,m,pp). no_share_inst pp) prog ==>
   ALL (\(a,p). no_shmemop p) prog'`,
  CHEAT_TAC);;

let word_to_stack_compile_no_install = prove
 (`ALL_DISTINCT (MAP FST prog) /\
   no_install_code (fromAList prog) /\
   word_to_stack_compile ac F prog = (bm,c,fs,p) ==>
   ALL (\(n,x). stackProps_no_install x) p`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["GC";
   "cf";
   "concl";
   "every";
   "fv";
   "rand"];;

(* and the interface *)
let _ = unhide_overloads ();;
