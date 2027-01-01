(* ======================================================== *)
(*  data_to_word_gcProof: ported from HOL4's
    compiler/backend/proofs/data_to_word_gcProofScript.sml
    A proof theory, with 26 definitions and 400 theorems.  Needed by
    data_to_wordProof.ml, data_to_word_assignProof.ml,
    data_to_word_bignumProof.ml and stack_to_labProof.ml.  *)
(* ======================================================== *)

(*
  Part of the correctness proof for data_to_word
*)

needs "basis/pure/mllist.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/dataLang.ml";;
needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/gc/copying_gc.ml";;
needs "compiler/backend/gc/gc_combined.ml";;
needs "compiler/backend/gc/gc_shared.ml";;
needs "compiler/backend/gc/gen_gc.ml";;
needs "compiler/backend/gc/gen_gc_partial.ml";;
needs "compiler/backend/proofs/data_to_word_memoryProof.ml";;
needs "compiler/backend/proofs/word_bignumProof.ml";;
needs "compiler/backend/proofs/word_gcFunctions.ml";;
needs "compiler/backend/proofs/word_simpProof.ml";;
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/bvlSem.ml";;
needs "compiler/backend/semantics/dataProps.ml";;
needs "compiler/backend/semantics/dataSem.ml";;
needs "compiler/backend/semantics/wordProps.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/backend/word_bignum.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/alignment.ml";;
needs "lib/byte.ml";;
needs "lib/multiword.ml";;
needs "lib/set_sep.ml";;
needs "lib/sorting.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/proofs/semanticsProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "data_to_word_gcProof"
  ["backendProps"; "copying_gc"; "dataProps"; "dataSem"; "data_to_word";
   "data_to_word_memoryProof"; "gc_shared"; "gen_gc"; "gen_gc_partial";
   "mllist"; "semanticsProps"; "wordLang"; "wordProps"; "wordSem";
   "word_bignum"; "word_bignumProof"; "word_gcFunctions"];;

let _ = do_list hide_constant ["ABS"; "conf"; "db"; "stack_alloc"; "unit"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code";
   "code_buffer","code_buffer";
   "data_buffer","data_buffer";
   "vars","term_vars"];;
(* HOL4 ancestors outside the port: int_bitwise finite_map While *)

(* HOL4 data_to_word_gcProofScript.sml:19-23: ML code, not ported *)

(* HOL4 data_to_word_gcProofScript.sml:25: the overload lookup, which the
   port expands *)

(* TODO: move *)
(* HOL4 data_to_word_gcProofScript.sml:30: the type abbreviation state,
   which the port expands *)

(* HOL4 data_to_word_gcProofScript.sml:32-33: ML code, not ported *)

(* HOL4 data_to_word_gcProofScript.sml:35-36: a proof *)

let LESS_EQ_IMP_APPEND_ALT = prove
 (`!n xs. n <= LENGTH xs ==> (?ys zs. xs = APPEND ys zs /\ LENGTH zs = n)`,
  CHEAT_TAC);;

let word_asr_dimindex = prove
 (`!(w:'a word) n. dimindex (:'a) <= n ==> (w >> n = w >> (dimindex (:'a) -
  1))`,
  CHEAT_TAC);;

let WORD_MUL_BIT0 = prove
 (`!a b. FAPPLY (a * b) 0 <=> FAPPLY a 0 /\ FAPPLY b 0`,
  CHEAT_TAC);;

let word_lsl_index = prove
 (`i < dimindex (:'a) ==>
    (FAPPLY ((w:'a word) << n) i <=> n <= i /\ FAPPLY w (i - n))`,
  CHEAT_TAC);;

let word_lsr_index = prove
 (`i < dimindex (:'a) ==>
   (FAPPLY ((w:'a word) >>> n) i <=> i + n < dimindex (:'a) /\ FAPPLY w (i
     + n))`,
  CHEAT_TAC);;

let lsr_lsl = prove
 (`!w n. alignment_aligned n w ==> (w >>> n << n = w)`,
  CHEAT_TAC);;

let word_index_test = prove
 (`n < dimindex (:'a) ==> (FAPPLY w n <=> (~((w && n2w (2 EXP n)) = ((n2w
  0):'a word))))`,
  CHEAT_TAC);;

let word_and_one_eq_0_iff = prove
 (`// same in stack_alloc
   !w. ((w && (n2w 1)) = (n2w 0)) <=> ~(FAPPLY w 0)`,
  CHEAT_TAC);;

let word_index_0 = prove
 (`!w. FAPPLY w 0 <=> ~(((n2w 1) && w) = (n2w 0))`,
  CHEAT_TAC);;

let ABS_w2n = prove
 (`abs (&(w2n w)) = &(w2n w)`,
  CHEAT_TAC);;
add_simp ABS_w2n;;

let n2mw_w2n = prove
 (`!w. n2mw (w2n w) = if w = (n2w 0) then [] else [w]`,
  CHEAT_TAC);;

(* get_var_set_var *)
let data_to_word_gcProof_get_var_set_var = prove
 (`wordSem_get_var n (wordSem_set_var n w s) = SOME w`,
  CHEAT_TAC);;
add_simp data_to_word_gcProof_get_var_set_var;;

let set_var_set_var = prove
 (`wordSem_set_var n v (wordSem_set_var n w s) = wordSem_set_var n v s`,
  CHEAT_TAC);;
add_simp set_var_set_var;;

let toAList_LN = prove
 (`toAList LN = []`,
  CHEAT_TAC);;
add_simp toAList_LN;;

let adjust_set_LN = prove
 (`adjust_set LN = LN`,
  CHEAT_TAC);;
add_simp adjust_set_LN;;

let push_env_termdep = prove
 (`wordSem_state_termdep
      (wordSem_push_env y opt t) = wordSem_state_termdep t`,
  CHEAT_TAC);;

let ALOOKUP_SKIP_LEMMA = prove
 (`~(MEM n (MAP FST xs)) /\ d = e ==>
    ALOOKUP (APPEND (APPEND xs [(n,d)]) ys) n = SOME e`,
  CHEAT_TAC);;

let LAST_EQ = prove
 (`(LAST (CONS x xs) = (if xs = [] then x else LAST xs)) /\
    (BUTLAST (CONS x xs) = (if xs = [] then [] else CONS x (BUTLAST xs)))`,
  CHEAT_TAC);;

let LASTN_LIST_REL_LEMMA = prove
 (`!xs1 ys1 xs n y ys x P.
      LASTN n xs1 = CONS x xs /\ ALL2 P xs1 ys1 ==>
      (?y ys. LASTN n ys1 = CONS y ys /\ P x y /\ ALL2 P xs ys)`,
  CHEAT_TAC);;

let LASTN_CONS_IMP_LENGTH = prove
 (`!xs n y ys.
      n <= LENGTH xs ==>
      (LASTN n xs = CONS y ys) ==> LENGTH (CONS y ys) = n`,
  CHEAT_TAC);;

let LASTN_IMP_APPEND = prove
 (`!xs n ys.
      n <= LENGTH xs /\ (LASTN n xs = ys) ==>
      (?zs. xs = APPEND zs ys /\ LENGTH ys = n)`,
  CHEAT_TAC);;

let NOT_NIL_IMP_LAST = prove
 (`!xs x. ~(xs = []) ==> LAST (CONS x xs) = LAST xs`,
  CHEAT_TAC);;

let IS_SOME_IF = prove
 (`IS_SOME (if b then x else y) = if b then IS_SOME x else IS_SOME y`,
  CHEAT_TAC);;

let IS_SOME_ALOOKUP_EQ = prove
 (`!l x. IS_SOME (ALOOKUP l x) = MEM x (MAP FST l)`,
  CHEAT_TAC);;

let MEM_IMP_IS_SOME_ALOOKUP = prove
 (`!l x y. MEM (x,y) l ==> IS_SOME (ALOOKUP l x)`,
  CHEAT_TAC);;

let SUBSET_INSERT_EQ_SUBSET = prove
 (`~(x IN s) ==> (s SUBSET (x INSERT t) <=> s SUBSET t)`,
  CHEAT_TAC);;

let EVERY2_IMP_EL = prove
 (`!xs ys P n. ALL2 P xs ys /\ n < LENGTH ys ==> P (EL n xs) (EL n ys)`,
  CHEAT_TAC);;

let FST_PAIR_EQ = prove
 (`!x v. (FST x,v) = x <=> v = SND x`,
  CHEAT_TAC);;

let EVERY2_APPEND_IMP = prove
 (`!xs1 xs2 zs P.
      ALL2 P (APPEND xs1 xs2) zs ==>
      (?zs1 zs2. zs = APPEND zs1 zs2 /\ ALL2 P xs1 zs1 /\ ALL2 P xs2 zs2)`,
  CHEAT_TAC);;

let ZIP_ID = prove
 (`!xs. ZIP (MAP FST xs) (MAP SND xs) = xs`,
  CHEAT_TAC);;

let FOLDL_LENGTH_LEMMA = prove
 (`!xs k l d q r.
      FOLDL (\(i,t) a. (i + d,sptree_insert i a t)) (k,l) xs = (q,r) ==>
      q = LENGTH xs * d + k`,
  CHEAT_TAC);;

let fromList_SNOC = prove
 (`!xs y. sptree_fromList (SNOC y xs) = sptree_insert (LENGTH xs) y
  (sptree_fromList xs)`,
  CHEAT_TAC);;

let fromList2_SNOC = prove
 (`!xs y. fromList2 (SNOC y xs) = sptree_insert (2 * LENGTH xs) y (fromList2
  xs)`,
  CHEAT_TAC);;

(* -- *)

(* -------------------------------------------------------
    word_ml_inv: definition and lemmas
   ------------------------------------------------------- *)

let join_env_def = new_definition
  `join_env env vs =
     MAP (\(n,v). (THE (sptree_lookup ((n - 2) DIV 2) env),v))
       (FILTER (\(n,v). ~(n = 0) /\ EVEN n) vs)`;;

make_size "dataSem_stack";;
make_size "stack_frame";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let flat_def,flat_ind = define_wf
  `MEASURE (\(x0,x1).      list_size dataSem_stack_size x0 +      list_size
  (stack_frame_size (\x. 0)) x1)`
  `flat x1 x2 =
     match (x1,x2) with
       (CONS (dataSem_Env _ env) xs,CONS (StackFrame _ _ vs _) ys) -> APPEND
         (join_env env vs) (flat xs ys)
     | (CONS (dataSem_Exc _ env _) xs,CONS (StackFrame _ _ vs _) ys) ->
       APPEND (join_env env vs) (flat xs ys)
     | (_,_) -> []`;;

let flat_APPEND = prove
 (`!xs ys xs1 ys1.
      LENGTH xs = LENGTH ys ==>
      flat (APPEND xs xs1) (APPEND ys ys1) = APPEND (flat xs ys) (flat xs1
        ys1)`,
  CHEAT_TAC);;

let adjust_var_DIV_2 = prove
 (`(adjust_var n - 2) DIV 2 = n`,
  CHEAT_TAC);;

let adjust_var_DIV_2_ANY = prove
 (`(adjust_var n) DIV 2 = n + 1`,
  CHEAT_TAC);;

let EVEN_adjust_var = prove
 (`EVEN (adjust_var n)`,
  CHEAT_TAC);;

let adjust_var_eq_numeral = prove
 (`adjust_var n = NUMERAL k <=>
    EVEN (NUMERAL k) /\ ~(NUMERAL k = 0) /\ n = (NUMERAL k - 2) DIV 2`,
  CHEAT_TAC);;
add_simp adjust_var_eq_numeral;;

let adjust_var_NEQ_0 = prove
 (`~(adjust_var n = 0)`,
  CHEAT_TAC);;
add_simp adjust_var_NEQ_0;;

let adjust_var_NEQ_1 = prove
 (`~(adjust_var n = 1)`,
  CHEAT_TAC);;

let adjust_var_NEQ = prove
 (`~(adjust_var n = 0) /\ ~(adjust_var n = 1) /\ ~(adjust_var n = 3)
  /\ ~(adjust_var n = 5) /\ ~(adjust_var n = 7) /\ ~(adjust_var n = 9)
  /\ ~(adjust_var n = 11) /\ ~(adjust_var n = 13)`,
  CHEAT_TAC);;
add_simp adjust_var_NEQ;;

let unit_opt_eq = prove
 (`(x = (y:1 option)) <=> (IS_SOME x <=> IS_SOME y)`,
  CHEAT_TAC);;

let adjust_var_11 = prove
 (`(adjust_var n = adjust_var m) <=> n = m`,
  CHEAT_TAC);;

let lookup_adjust_var_adjust_set = prove
 (`sptree_lookup (adjust_var n) (adjust_set s) = sptree_lookup n s`,
  CHEAT_TAC);;

let adjust_var_IN_adjust_set = prove
 (`adjust_var n IN sptree_domain (adjust_set (s:1 spt)) <=> n IN
  sptree_domain s`,
  CHEAT_TAC);;

let none_opt_eq = prove
 (`((x = NONE) = (y = NONE)) <=> (IS_SOME x <=> IS_SOME y)`,
  CHEAT_TAC);;

let lookup_adjust_var_adjust_set_NONE = prove
 (`sptree_lookup (adjust_var n) (adjust_set s) = NONE <=> sptree_lookup n s =
  NONE`,
  CHEAT_TAC);;

let lookup_adjust_var_adjust_set_SOME_UNIT = prove
 (`sptree_lookup (adjust_var n) (adjust_set s) = SOME one <=> IS_SOME
  (sptree_lookup n s)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_lookup = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (APPEND ys (join_env l1 (toAList (inter l2 (adjust_set
          l1))))) xs) /\
      sptree_lookup n l1 = SOME x /\
      sptree_lookup (adjust_var n) l2 = SOME w ==>
      word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (APPEND (APPEND ys [(x,w)]) (join_env l1 (toAList (inter
          l2 (adjust_set l1))))) xs)`),
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_get_var_IMP_lemma = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (join_env ll (toAList (inter (wordSem_state_locals t)
          (adjust_set ll)))) envs) /\
      dataSem_get_var n ll = SOME x /\
      wordSem_get_var (adjust_var n) t = SOME w ==>
      word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (APPEND [(x,w)] (join_env ll
            (toAList (inter (wordSem_state_locals t) (adjust_set ll)))))
              envs)`),
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_get_var_IMP = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (join_env (dataSem_state_locals s) (toAList (inter
          (wordSem_state_locals t) (adjust_set (dataSem_state_locals s)))))
          envs) /\
      dataSem_get_var n (dataSem_state_locals s) = SOME x /\
      wordSem_get_var (adjust_var n) t = SOME w ==>
      word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (APPEND [(x,w)] (join_env (dataSem_state_locals s)
            (toAList (inter (wordSem_state_locals t) (adjust_set
              (dataSem_state_locals s)))))) envs)`),
  CHEAT_TAC);;

(* [allow_rebind] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_get_vars_IMP_lemma = prove
 (cake_as_vars (fun () ->
    `!n x w envs'.
           word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
             (APPEND (join_env ll
                (toAList (inter (wordSem_state_locals t) (adjust_set
                  ll)))) envs') /\
           dataSem_get_vars n ll = SOME x /\
           wordSem_get_vars (MAP adjust_var n) t = SOME w ==>
           word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
             (APPEND (APPEND (ZIP x w) (join_env ll
                (toAList (inter (wordSem_state_locals t) (adjust_set
                  ll))))) envs')`),
  CHEAT_TAC);;

(* [allow_rebind] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_get_vars_IMP = prove
 (cake_as_vars (fun () ->
    `!n x w envs'.
           word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
             (APPEND (join_env (dataSem_state_locals s)
                (toAList (inter (wordSem_state_locals t) (adjust_set
                  (dataSem_state_locals s))))) envs') /\
           dataSem_get_vars n (dataSem_state_locals s) = SOME x /\
           wordSem_get_vars (MAP adjust_var n) t = SOME w ==>
           word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
             (APPEND (APPEND (ZIP x w) (join_env (dataSem_state_locals s)
                (toAList (inter (wordSem_state_locals t) (adjust_set
                  (dataSem_state_locals s)))))) envs')`),
  CHEAT_TAC);;

let IMP_adjust_var = prove
 (`~(n = 0) /\ EVEN n ==> adjust_var ((n - 2) DIV 2) = n`,
  CHEAT_TAC);;

let unit_some_eq_IS_SOME = prove
 (`!x. (x = SOME one) <=> IS_SOME x`,
  CHEAT_TAC);;

let IS_SOME_lookup_domain = prove
 (`IS_SOME (sptree_lookup k m) <=> k IN sptree_domain m`,
  CHEAT_TAC);;


(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_insert = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (APPEND [(x,w)] (join_env d (toAList (inter l (adjust_set
          d))))) xs) ==>
      word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs
        (APPEND (join_env (sptree_insert dest x d)
          (toAList (inter (sptree_insert (adjust_var dest) w l)
                             (adjust_set (sptree_insert dest x d)))))
                               xs)`),
  CHEAT_TAC);;

let one_and_or_1 = prove
 (`((n2w 1) && (w || (n2w 1))) = (n2w 1)`,
  CHEAT_TAC);;

let one_and_or_3 = prove
 (`((n2w 3) && (w || (n2w 3))) = (n2w 3)`,
  CHEAT_TAC);;

let ODD_not_zero = prove
 (`ODD n ==> ~(n2w n = (n2w 0))`,
  CHEAT_TAC);;

let three_not_0 = prove
 (`~((n2w 3) = (n2w 0))`,
  CHEAT_TAC);;
add_simp three_not_0;;

(* HOL4 data_to_word_gcProofScript.sml:583: the ML values that the
   definitions below antiquote *)

let three_and_shift_2 = prove
 (`((n2w 3) && (w << 2)) = (n2w 0)`,
  CHEAT_TAC);;

let shift_to_zero = prove
 (`(n2w 3) >>> 2 = (n2w 0)`,
  CHEAT_TAC);;

let shift_around_under_big_shift = prove
 (`!w n k. n <= k ==> (w << n >>> n << k = w << k)`,
  CHEAT_TAC);;

let select_shift_out = prove
 (`~(n = 0) /\ n <= m ==> ((word_bits (n - 1) 0) (w || v << m) = (word_bits
  (n - 1) 0) w)`,
  CHEAT_TAC);;

let shift_length_NOT_ZERO = prove
 (`~(shift_length conf = 0)`,
  CHEAT_TAC);;
add_simp shift_length_NOT_ZERO;;

let get_addr_and_1_not_0 = prove
 (`~(((n2w 1) && get_addr conf k a) = (n2w 0))`,
  CHEAT_TAC);;

let one_lsr_shift_length = prove
 (`(n2w 1) >>> shift_length conf = (n2w 0)`,
  CHEAT_TAC);;

let ptr_to_addr_get_addr = prove
 (`k * 2 EXP shift_length conf < dimword (:'a) ==>
    ptr_to_addr conf curr (get_addr conf k a) =
    curr + n2w k * (bytes_in_word:'a word)`,
  CHEAT_TAC);;

let is_fws_ptr_OR_3 = prove
 (`is_fwd_ptr (word_Word (w << 2)) /\ ~(is_fwd_ptr (word_Word (w || (n2w
  3))))`,
  CHEAT_TAC);;

let is_fws_ptr_OR_15 = prove
 (`~(is_fwd_ptr (word_Word (w || (n2w 15))))`,
  CHEAT_TAC);;

let is_fws_ptr_OR_10111 = prove
 (`~(is_fwd_ptr (word_Word (w || (n2w 0b10111))))`,
  CHEAT_TAC);;

let is_fws_ptr_OR_7 = prove
 (`~(is_fwd_ptr (word_Word (w || (n2w 7))))`,
  CHEAT_TAC);;

let select_get_lowerbits = prove
 (`(word_bits (shift_length conf - 1) 0) (get_lowerbits conf a) =
   get_lowerbits conf a /\
   (word_bits (small_shift_length conf - 1) 0) (get_lowerbits conf a) =
   get_lowerbits conf a`,
  CHEAT_TAC);;

let LE_DIV_LT_IMP = prove
 (`n <= l DIV 2 EXP m /\ k < n ==> k * 2 EXP m < l`,
  CHEAT_TAC);;

let word_bits_eq_slice_shift = prove
 (`((word_bits k n) w) = (((word_slice k n) w) >>> n)`,
  CHEAT_TAC);;

let word_slice_or = prove
 (`(word_slice k n) (w || v) = ((word_slice k n) w || (word_slice k n) v)`,
  CHEAT_TAC);;

let word_slice_lsl_eq_0 = prove
 (`(word_slice k n) (w << (k + 1)) = (n2w 0)`,
  CHEAT_TAC);;

let word_slice_2_3_eq_0 = prove
 (`(word_slice n 2) (n2w 3) = (n2w 0)`,
  CHEAT_TAC);;

let can_select_def = new_definition
  `can_select k n w <=> ((word_bits (k - 1) n) (w << n) = w)`;;

let read_length_lemma = prove
 (`can_select (n + 2) 2 (n2w k:'a word) ==>
    (((word_bits (n + 1) 2) (h << (2 + n) || n2w k << 2 || (n2w 3))) =
      (n2w k:'a word))`,
  CHEAT_TAC);;

let memcpy_thm = prove
 (`!xs (a:'a word) c b m m1 dm b1 ys frame.
      memcpy (n2w (LENGTH xs):'a word) a b m dm = (b1,m1,c) /\
      (LENGTH ys = LENGTH xs) /\ LENGTH xs < dimword (:'a) /\
      (frame * misc_word_list a xs * misc_word_list b ys) (fun2set (m,dm))
        ==>
      (frame * misc_word_list a xs * misc_word_list b xs) (fun2set (m1,dm))
        /\
      b1 = b + n2w (LENGTH xs) * bytes_in_word /\ c`,
  CHEAT_TAC);;

let LESS_EQ_IMP_APPEND = prove
 (`!n xs. n <= LENGTH xs ==> (?ys zs. xs = APPEND ys zs /\ LENGTH ys = n)`,
  CHEAT_TAC);;

let NOT_is_fwd_ptr = prove
 (`word_payload addrs ll tag tt1 conf = (h,ts,c5) ==> ~(is_fwd_ptr (word_Word
  h))`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_gc_move_thm = prove
 (cake_as_vars (fun () ->
    `(copying_gc_gc_move (x,[],a,n,heap,T,limit) = (x1,h1,a1,n1,heap1,T)) /\
      heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
      (word_heap curr heap conf * misc_word_list pa xs * frame) (fun2set
        (m,dm)) /\
      (word_gc_move conf (word_addr conf x,n2w a,pa,curr,m,dm) =
        ((w:'a word_loc),i1,pa1,m1,c1)) /\
      LENGTH xs = n ==>
      (?xs1.
        (word_heap curr heap1 conf *
         word_heap pa h1 conf *
         misc_word_list pa1 xs1 * frame) (fun2set (m1,dm)) /\
        (w = word_addr conf x1) /\
        heap_length heap1 = heap_length heap /\
        c1 /\ (i1 = n2w a1) /\ n1 = LENGTH xs1 /\
        pa1 = pa + bytes_in_word * n2w (heap_length h1))`),
  CHEAT_TAC);;

let word_gc_move_roots_thm = prove
 (`!x a n heap limit' pa x1 h1 a1 n1 heap1 pa1 m m1 xs i1 c1 w frame.
      (copying_gc_gc_move_list (x,[],a,n,heap,T,limit') =
        (x1,h1,a1,n1,heap1,T)) /\
      heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
      (word_heap curr heap conf * misc_word_list pa xs * frame) (fun2set
        (m,dm)) /\
      (word_gc_move_roots conf (MAP (word_addr conf) x,n2w a,pa,curr,m,dm) =
        ((w:('a word_loc) list),i1,pa1,m1,c1)) /\
      LENGTH xs = n ==>
      (?xs1.
        (word_heap curr heap1 conf *
         word_heap pa h1 conf *
         misc_word_list pa1 xs1 * frame) (fun2set (m1,dm)) /\
        (w = MAP (word_addr conf) x1) /\
        heap_length heap1 = heap_length heap /\
        c1 /\ (i1 = n2w a1) /\ n1 = LENGTH xs1 /\
        pa1 = pa + n2w (heap_length h1) * bytes_in_word)`,
  CHEAT_TAC);;

let word_gc_move_list_thm = prove
 (`!x a n heap limit' pa x1 h1 a1 n1 heap1 pa1 m m1 xs i1 c1 frame k k1.
      (copying_gc_gc_move_list (x,[],a,n,heap,T,limit') =
        (x1,h1,a1,n1,heap1,T)) /\
      heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
      (word_gc_move_list conf (k,n2w (LENGTH x),n2w a,pa,curr,m,dm) =
        (k1,i1,pa1,m1,c1)) /\
      (word_heap curr heap conf * misc_word_list pa xs *
       misc_word_list k (MAP (word_addr conf) x) * frame) (fun2set (m,dm))
         /\
      LENGTH xs = n /\ LENGTH x < dimword (:'a) ==>
      (?xs1.
        (word_heap curr heap1 conf *
         word_heap (pa:'a word) h1 conf *
         misc_word_list pa1 xs1 *
         misc_word_list k (MAP (word_addr conf) x1) * frame) (fun2set
           (m1,dm)) /\
        heap_length heap1 = heap_length heap /\
        c1 /\ (i1 = n2w a1) /\ n1 = LENGTH xs1 /\
        k1 = k + n2w (LENGTH x) * bytes_in_word /\
        pa1 = pa + n2w (heap_length h1) * bytes_in_word)`,
  CHEAT_TAC);;

let word_payload_swap = prove
 (`word_payload l5 (LENGTH l5) tag r conf = (h,MAP (word_addr conf) l5,T) /\
    LENGTH xs' = LENGTH l5 ==>
    word_payload xs' (LENGTH l5) tag r conf = (h,MAP (word_addr conf)
      xs',T)`,
  CHEAT_TAC);;

let word_gc_move_loop_thm = prove
 (`!h1 h2 a n heap c0 limit' h11 a1 n1 heap1 i1 pa1 m1 c1 xs frame m k.
      (copying_gc_gc_move_loop (h1,h2,a,n,heap,c0,limit') =
        (h11,a1,n1,heap1,T)) /\ c0 /\
      heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
      heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
        /\ data_to_word_config_len_size
      conf + 2 < dimindex (:'a) /\
      (word_heap curr heap conf *
       word_heap new (APPEND h1 h2) conf *
       misc_word_list (new + n2w (heap_length (APPEND h1 h2)) *
         bytes_in_word) xs * frame)
         (fun2set (m,dm)) /\
      limit' - heap_length h1 <= k /\
      limit' = heap_length heap /\ good_dimindex (:'a) /\
      (word_gc_move_loop k conf (new + n2w (heap_length h1) *
        bytes_in_word,n2w a,
           new + n2w (heap_length (APPEND h1 h2)) *
             bytes_in_word,curr,m,dm,T) =
         (i1,pa1,m1,c1)) /\ LENGTH xs = n ==>
      (?xs1.
        (word_heap curr heap1 conf *
         word_heap (new:'a word) h11 conf *
         misc_word_list pa1 xs1 * frame) (fun2set (m1,dm)) /\
        heap_length heap1 = heap_length heap /\
        c1 /\ (i1 = n2w a1) /\ n1 = LENGTH xs1 /\
        pa1 = new + bytes_in_word * n2w (heap_length h11))`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_full_gc_thm = prove
 (cake_as_vars (fun () ->
    `(full_gc (roots,heap,limit) = (roots1,heap1,a1,T)) /\
      heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
      heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
        /\ data_to_word_config_len_size
      conf + 2 < dimindex (:'a) /\
      (word_heap (curr:'a word) heap conf *
       word_heap new (heap_expand limit) conf * frame) (fun2set (m,dm)) /\
      limit = heap_length heap /\ good_dimindex (:'a) /\
      (word_full_gc conf (MAP (word_addr conf) roots,new,curr,m,dm) =
         (rs1,i1,pa1,m1,c1)) ==>
      (word_heap new (APPEND heap1 (heap_expand (limit - a1))) conf *
       word_heap curr (heap_expand limit) conf * frame) (fun2set (m1,dm))
         /\
      c1 /\ i1 = n2w a1 /\
      rs1 = MAP (word_addr conf) roots1 /\
      pa1 = new + bytes_in_word * n2w a1`),
  CHEAT_TAC);;

let LIST_REL_EQ_MAP = prove
 (`!vs ws f. ALL2 (\v w. f v = w) vs ws <=> ws = MAP f vs`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let full_gc_IMP = prove
 (cake_as_vars (fun () ->
    `full_gc (xs,heap,limit) = (t,heap2,n,T) ==>
      n <= limit /\ limit = heap_length heap`),
  CHEAT_TAC);;

let is_ref_header_alt = prove
 (`good_dimindex (:'a) ==>
    (is_ref_header (w:'a word) <=> ~(FAPPLY w 2) /\ (FAPPLY w 3))`,
  CHEAT_TAC);;

let is_ref_header_thm = prove
 (`(word_payload addrs ll tt0 tt1 conf = (h,ts,c5)) /\ good_dimindex (:'a)
  /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) ==>
    (is_ref_header (h:'a word) <=> isMutTag tt0)`,
  CHEAT_TAC);;

let is_Ref_def = new_definition
  `is_Ref is_ref_tag x2' =
   match x2' with
     DataElement xs l r -> is_ref_tag r
   | _ -> F`;;

let len_inv_def = new_definition
  `len_inv s <=>
     heap_length (gc_state_heap s) =
     heap_length (APPEND (gc_state_h1 s) (gc_state_h2 s)) + gc_state_n s
       + heap_length (APPEND (APPEND (APPEND (gc_state_r4 s) (gc_state_r3
       s)) (gc_state_r2 s)) (gc_state_r1 s))`;;

let word_gen_gc_move_thm = prove
 (`(gen_gc_gc_move gen_conf s x = (x1,s1)) /\ gc_state_ok s1 /\ gc_state_h2 s =
  [] /\ gc_state_r4 s = [] /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    (word_heap curr (gc_state_heap s) conf *
     misc_word_list pa xs * frame) (fun2set (m,dm)) /\
    (word_gen_gc_move conf (word_addr conf x,n2w (gc_state_a s),pa,
        n2w (gc_state_a s + gc_state_n s),pa + bytes_in_word * n2w
          (gc_state_n s),curr,m,dm) =
      ((w:'a word_loc),i1,pa1,ib1,pb1,m1,c1)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) /\
    ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
      (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap pa (gc_state_h2 s1) conf *
       word_heap pb1 (gc_state_r4 s1) conf *
       misc_word_list pa1 xs1 *
       frame) (fun2set (m1,dm)) /\
      (w = word_addr conf x1) /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\ c1
        /\
      (i1 = n2w (gc_state_a s1)) /\
      (ib1 = n2w (gc_state_a s1 + gc_state_n s1)) /\ gc_state_n
      s1 = LENGTH xs1 /\ gc_state_n
      s = heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
      pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 s1)) /\
      pb1 = pa1 + bytes_in_word * n2w (gc_state_n s1) /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
        (gc_state_r4 s1) (gc_state_r3 s1)) (gc_state_r2 s1)) (gc_state_r1
        s1)))`,
  CHEAT_TAC);;

let gc_move_with_NIL = prove
 (`!x s y t.
      gen_gc_gc_move gen_conf s x = (y,t) /\ gc_state_ok t ==>
      (let (y,s1) = gen_gc_gc_move gen_conf (gc_state_r4_fupd (K [])
        (gc_state_h2_fupd (K []) s)) x in
        (y,gc_state_r4_fupd (K (APPEND (gc_state_r4 s1) (gc_state_r4 s)))
          (gc_state_h2_fupd (K (APPEND (gc_state_h2 s) (gc_state_h2 s1)))
          s1))) = (y,t)`,
  CHEAT_TAC);;

let gc_move_with_NIL_LEMMA = prove
 (`!x s y t h2 r4 y1 t1.
      gen_gc_gc_move gen_conf s x = (y1,t1) /\ gc_state_ok t1 ==>
      (?x1 x2. gc_state_h2
        t1 = APPEND (gc_state_h2 s) x1 /\ gc_state_r4
        t1 = APPEND x2 (gc_state_r4 s) /\
        gen_gc_gc_move gen_conf (gc_state_r4_fupd (K []) (gc_state_h2_fupd
          (K []) s)) x =
          (y1,gc_state_r4_fupd (K x2) (gc_state_h2_fupd (K x1) t1)))`,
  CHEAT_TAC);;

(* [local] *)
let gc_move_list_ok_irr0 = prove
 (`!x s y1 y2 t1 t2 h2 r4.
     gen_gc_gc_move gen_conf s x = (y1,t1) /\
     gen_gc_gc_move gen_conf (gc_state_r4_fupd (K r4) (gc_state_h2_fupd (K
       h2) s)) x = (y2,t2) ==>
     y1 = y2 /\ (?x1 x2. t2 = gc_state_r4_fupd (K x2) (gc_state_h2_fupd (K
       x1) t1))`,
  CHEAT_TAC);;

let gc_move_list_ok_irr = prove
 (`!x s y1 y2 t1 t2 h2 r4.
      gen_gc_gc_move_list gen_conf s x = (y1,t1) /\ gc_state_ok t1 /\
      gen_gc_gc_move_list gen_conf (gc_state_r4_fupd (K r4)
        (gc_state_h2_fupd (K h2) s)) x = (y2,t2) ==> gc_state_ok
      t2`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:1485-1505: HOL4 computes this
   statement *)
let gc_move_list_with_NIL_LEMMA = prove
 (`!(x:('a heap_address) list) (s:('a,'b)gc_state) (y1:('a heap_address)
  list) (t1:('a,'b)gc_state). gen_gc_gc_move_list (gen_conf:'b gen_gc_conf) s
  x = (y1,t1) /\ gc_state_ok t1 ==> (?(x1:(('a,'b)heap_element) list)
  (x2:(('a,'b)heap_element) list). gc_state_h2 t1 = APPEND (gc_state_h2 s) x1
  /\ gc_state_r4 t1 = APPEND x2 (gc_state_r4 s) /\ gen_gc_gc_move_list
  gen_conf (gc_state_h2_fupd (K []) (gc_state_r4_fupd (K []) s)) x =
  (y1,gc_state_h2_fupd (K x1) (gc_state_r4_fupd (K x2) t1)))`,
  CHEAT_TAC);;

let gc_move_list_with_NIL = prove
 (`!x s y t.
      gen_gc_gc_move_list gen_conf s x = (y,t) /\ gc_state_ok t ==>
      (let (y,s1) = gen_gc_gc_move_list gen_conf (gc_state_r4_fupd (K [])
        (gc_state_h2_fupd (K []) s)) x in
        (y,gc_state_r4_fupd (K (APPEND (gc_state_r4 s1) (gc_state_r4 s)))
          (gc_state_h2_fupd (K (APPEND (gc_state_h2 s) (gc_state_h2 s1)))
          s1))) = (y,t)`,
  CHEAT_TAC);;

let word_gen_gc_move_roots_thm = prove
 (`!x xs x1 w s1 s pb1 pa1 pa m1 m ib1 i1 frame dm curr c1.
    (gen_gc_gc_move_list gen_conf s x = (x1,s1)) /\ gc_state_ok s1
      /\ gc_state_h2 s = [] /\ gc_state_r4 s = [] /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    (word_heap curr (gc_state_heap s) conf *
     misc_word_list pa xs * frame) (fun2set (m,dm)) /\
    (word_gen_gc_move_roots conf (MAP (word_addr conf) x,n2w (gc_state_a
      s),pa,
        n2w (gc_state_a s + gc_state_n s),pa + bytes_in_word * n2w
          (gc_state_n s),curr,m,dm) =
      ((w:('a word_loc) list),i1,pa1,ib1,pb1,m1,c1)) /\
    ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
      (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap pa (gc_state_h2 s1) conf *
       word_heap pb1 (gc_state_r4 s1) conf *
       misc_word_list pa1 xs1 *
       frame) (fun2set (m1,dm)) /\
      (w = MAP (word_addr conf) x1) /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ (ib1 = n2w (gc_state_a s1 +
        gc_state_n s1)) /\ gc_state_n s1 = LENGTH xs1 /\ gc_state_n
      s = heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
      pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 s1)) /\
      pb1 = pa1 + bytes_in_word * n2w (gc_state_n s1) /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
        (gc_state_r4 s1) (gc_state_r3 s1)) (gc_state_r2 s1)) (gc_state_r1
        s1)))`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:1571-1631: HOL4 computes this
   statement *)
let word_gen_gc_move_list_thm = prove
 (`!(x:(('a word_loc) heap_address) list) (xs:('a word_loc) list) (x1:(('a
  word_loc) heap_address) list) (s1:('a
  word_loc,data_to_word_memoryProof_tag#('a word_loc) list)gc_state) (s:('a
  word_loc,data_to_word_memoryProof_tag#('a word_loc) list)gc_state) (pb1:'a
  word) (pa1:'a word) (pa:'a word) (m1:'a word->'a word_loc) (m:'a word->'a
  word_loc) (ib1:'a word) (i1:'a word) (frame:('a word#'a
  word_loc->bool)->bool) (dm:'a word->bool) (curr:'a word) (c1:bool) (k:'a
  word) (k1:'a word). gen_gc_gc_move_list
  (gen_conf:(data_to_word_memoryProof_tag#('a word_loc) list) gen_gc_conf) s
  x = (x1,s1) /\ gc_state_ok s1 /\ gc_state_h2 s = [] /\ gc_state_r4 s = []
  /\ heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
  (conf:data_to_word_config) /\ (!(t:data_to_word_memoryProof_tag) (r:('a
  word_loc) list). gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t)
  /\ data_to_word_config_len_size conf + 5 <= dimindex (:'a) /\ (word_heap
  curr (gc_state_heap s) conf * misc_word_list pa xs * misc_word_list k (MAP
  (word_addr conf) x) * frame) (fun2set (m,dm)) /\ word_gen_gc_move_list conf
  (k,n2w (LENGTH x),n2w (gc_state_a s),pa,n2w (gc_state_a s + gc_state_n
  s),pa + bytes_in_word * n2w (gc_state_n s),curr,m,dm) =
  (k1,i1,pa1,ib1,pb1,m1,c1) /\ ALL (is_Ref (gen_gc_conf_isRef gen_conf))
  (APPEND (APPEND (APPEND (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s))
  (gc_state_r1 s)) /\ LENGTH xs = gc_state_n s /\ good_dimindex (:'a)
  /\ LENGTH x < dimword (:'a) ==> (?(xs1:('a word_loc) list). (word_heap curr
  (gc_state_heap s1) conf * word_heap pa (gc_state_h2 s1) conf * word_heap
  pb1 (gc_state_r4 s1) conf * misc_word_list pa1 xs1 * misc_word_list k (MAP
  (word_addr conf) x1) * frame) (fun2set (m1,dm)) /\ heap_length
  (gc_state_heap s1) = heap_length (gc_state_heap s) /\ c1 /\ i1 = n2w
  (gc_state_a s1) /\ ib1 = n2w (gc_state_a s1 + gc_state_n s1) /\ gc_state_n
  s1 = LENGTH xs1 /\ gc_state_n s = heap_length (gc_state_h2 s1) + gc_state_n
  s1 + heap_length (gc_state_r4 s1) /\ k1 = k + n2w (LENGTH x) *
  bytes_in_word /\ pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2
  s1)) /\ pb1 = pa1 + bytes_in_word * n2w (gc_state_n s1) /\ ALL (is_Ref
  (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND (gc_state_r4 s1)
  (gc_state_r3 s1)) (gc_state_r2 s1)) (gc_state_r1 s1)))`,
  CHEAT_TAC);;

let word_heap_parts_def = assume_definition
  "the port cannot make this definition"
  `word_heap_parts conf p s xs =
     word_heap p (APPEND (gc_state_h1 s) (gc_state_h2 s)) conf *
     misc_word_list (p + bytes_in_word * n2w (heap_length (APPEND
       (gc_state_h1 s) (gc_state_h2 s)))) xs *
     word_heap (p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
       (gc_state_h2 s)) + LENGTH xs))
       (APPEND (APPEND (APPEND (gc_state_r4 s) (gc_state_r3 s))
         (gc_state_r2 s)) (gc_state_r1 s)) conf`;;

let gc_move_const = prove
 (`!l s xs' s'.
      gen_gc_gc_move gen_conf s l = (xs',s') ==> gc_state_h1
      s' = gc_state_h1 s /\ gc_state_r1 s' = gc_state_r1 s /\ gc_state_r2
        s' = gc_state_r2 s /\ gc_state_r3 s' = gc_state_r3 s`,
  CHEAT_TAC);;

let gc_move_list_const = prove
 (`!l s xs' s'.
      gen_gc_gc_move_list gen_conf s l = (xs',s') ==> gc_state_h1
      s' = gc_state_h1 s /\ gc_state_r1 s' = gc_state_r1 s /\ gc_state_r2
        s' = gc_state_r2 s /\ gc_state_r3 s' = gc_state_r3 s`,
  CHEAT_TAC);;

let gc_move_data_const = prove
 (`!gen_conf s s'.
      gen_gc_gc_move_data gen_conf s = s' ==> gc_state_r1
      s' = gc_state_r1 s /\ gc_state_r2 s' = gc_state_r2 s /\ gc_state_r3
        s' = gc_state_r3 s`,
  CHEAT_TAC);;

let gc_move_refs_const = prove
 (`!gen_conf s s'.
      gc_move_refs gen_conf s = s' ==> gc_state_h1
      s' = gc_state_h1 s`,
  CHEAT_TAC);;

let heap_length_gc_forward_ptr = prove
 (`!hs n k a ok heap.
      gc_forward_ptr n hs k a ok = (heap,T) ==>
      heap_length heap = heap_length hs /\ ok`,
  CHEAT_TAC);;

(* gc_move_thm *)
let data_to_word_gcProof_gc_move_thm = prove
 (`!l s l1 s1.
      gen_gc_gc_move gen_conf s l = (l1,s1) /\ gc_state_ok s1 /\ len_inv s
        ==>
      len_inv s1`,
  CHEAT_TAC);;

(* gc_move_list_thm *)
let data_to_word_gcProof_gc_move_list_thm = prove
 (`!l s l1 s1.
      gen_gc_gc_move_list gen_conf s l = (l1,s1) /\ gc_state_ok s1
        /\ len_inv s ==>
      len_inv s1`,
  CHEAT_TAC);;

let word_list_IMP_limit = prove
 (`(misc_word_list (curr:'a word) hs * frame) (fun2set (m,dm)) /\
    good_dimindex (:'a) ==>
    LENGTH hs <= dimword (:'a) DIV (dimindex (:'a) DIV 8)`,
  CHEAT_TAC);;

let word_el_eq_word_list = prove
 (`!hs curr frame.
      (word_el (curr:'a word) hs conf * frame) (fun2set (m,dm)) ==>
      (?xs. (misc_word_list curr xs * frame) (fun2set (m,dm)) /\
           el_length hs = LENGTH xs /\
           (!frame1 curr1 m1. (misc_word_list curr1 xs * frame1) (fun2set
             (m1,dm)) ==>
            (word_el curr1 hs conf * frame1) (fun2set (m1,dm))))`,
  CHEAT_TAC);;

let word_heap_eq_word_list_strong = prove
 (`!(hs:(('a word_loc,data_to_word_memoryProof_tag#('a word_loc)
  list)heap_element) list) curr frame.
      (word_heap (curr:'a word) (hs:(('a
        word_loc,data_to_word_memoryProof_tag#('a word_loc) list)heap_element)
        list) conf * frame) (fun2set (m,dm)) ==>
      (?xs. (misc_word_list curr xs * frame) (fun2set (m,dm)) /\
            heap_length hs = LENGTH xs /\
            (!curr1 frame1 m1.
              (misc_word_list curr1 xs * frame1) (fun2set (m1,dm)) ==>
                (word_heap curr1 hs conf * frame1) (fun2set (m1,dm))))`,
  CHEAT_TAC);;

let word_heap_eq_word_list = prove
 (`!(hs:(('a word_loc,data_to_word_memoryProof_tag#('a word_loc)
  list)heap_element) list) curr frame.
      (word_heap (curr:'a word) (hs:(('a
        word_loc,data_to_word_memoryProof_tag#('a word_loc) list)heap_element)
        list) conf * frame) (fun2set (m,dm)) ==>
      (?xs. (misc_word_list curr xs * frame) (fun2set (m,dm)) /\
            heap_length hs = LENGTH xs)`,
  CHEAT_TAC);;

let word_heap_IMP_limit = prove
 (`(word_heap (curr:'a word) (hs:(('a word_loc,data_to_word_memoryProof_tag#('a
  word_loc) list)heap_element) list) conf * frame) (fun2set (m,dm)) /\
    good_dimindex (:'a) ==>
    heap_length hs <= dimword (:'a) DIV (dimindex (:'a) DIV 8)`,
  CHEAT_TAC);;

let muttag_header_def = assume_definition
  "the port cannot make this definition"
  `muttag_header x1' =
   match x1' with
     ThunkTag e -> (thunk_tag_to_bits e << 3 || (n2w 6))
   | _ -> (n2w 2)`;;

let isMutTag_word_payload_IMP = prove
 (`!x1 x2 x3.
     word_payload ys l t qs conf = (x1,x2,x3) /\
     isMutTag t ==>
     x1 = make_header conf (muttag_header t) (LENGTH ys) /\
     x2 = MAP (word_addr conf) ys /\
     x3 = (qs = [] /\ LENGTH ys = l /\ (~(t = RefTag) ==> l = 1))`,
  CHEAT_TAC);;

let word_gen_gc_move_refs_thm = prove
 (`!k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1 p1.
    (gc_move_refs gen_conf s = s1) /\ gc_state_ok s1 /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    (word_gen_gc_move_refs conf k
       (
         // r2a
         p + bytes_in_word *
          n2w (heap_length (APPEND (APPEND (APPEND (gc_state_h1 s)
            (gc_state_h2 s)) (gc_state_r4 s)) (gc_state_r3 s)) + LENGTH xs),
         // r1a
         p + bytes_in_word *
          n2w (heap_length (APPEND (APPEND (APPEND (APPEND (gc_state_h1 s)
            (gc_state_h2 s)) (gc_state_r4 s)) (gc_state_r3 s)) (gc_state_r2 s))
            + LENGTH xs),
        n2w (gc_state_a s),
         // pa
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s))),
        n2w (gc_state_a s + gc_state_n s),
         // pb
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s)) + gc_state_n s),
        (curr:'a word),m,dm) =
      (p1,i1,pa1,ib1,pb1,m1,c1)) /\
    LENGTH (gc_state_r2 s) <= k /\ len_inv s /\
    (word_heap curr (gc_state_heap s) conf *
     word_heap_parts conf p s xs *
     frame) (fun2set (m,dm)) /\
    ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
      (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap_parts conf p s1 xs1 *
       frame) (fun2set (m1,dm)) /\ gc_state_r3 s1 = [] /\ gc_state_r2 s1 =
         [] /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ (ib1 = n2w (gc_state_a s1 +
        gc_state_n s1)) /\ gc_state_n s1 = LENGTH xs1 /\
      heap_length (gc_state_h2 s) + gc_state_n s + heap_length (gc_state_r4
        s) =
      heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
      pa1 = p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s1)
        (gc_state_h2 s1))) /\
      pb1 = p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s1)
        (gc_state_h2 s1)) + gc_state_n s1) /\
      p1 = p + bytes_in_word * n2w (heap_length
              (APPEND (APPEND (APPEND (APPEND (gc_state_h1 s) (gc_state_h2
                s)) (gc_state_r4 s)) (gc_state_r3 s)) (gc_state_r2 s)) + LENGTH
                xs) /\ len_inv s1 /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
        (gc_state_r4 s1) (gc_state_r3 s1)) (gc_state_r2 s1)) (gc_state_r1
        s1)))`,
  CHEAT_TAC);;

let word_gen_gc_move_data_thm = prove
 (`!k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1.
    (gen_gc_gc_move_data gen_conf s = s1) /\ gc_state_ok s1 /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\ data_to_word_config_len_size
    conf + 2 < dimindex (:'a) /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    (word_gen_gc_move_data conf k
       (
         // h2a
         p + bytes_in_word * n2w (heap_length (gc_state_h1 s)),
        n2w (gc_state_a s),
         // pa
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s))),
        n2w (gc_state_a s + gc_state_n s),
         // pb
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s)) + gc_state_n s),
        (curr:'a word),m,dm) =
      (i1,pa1,ib1,pb1,m1,c1)) /\
    heap_length (gc_state_h2 s) + gc_state_n s + heap_length (gc_state_r4 s)
      <= k /\ len_inv s /\
    (word_heap curr (gc_state_heap s) conf *
     word_heap_parts conf p s xs *
     frame) (fun2set (m,dm)) /\
    ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
      (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap_parts conf p s1 xs1 *
       frame) (fun2set (m1,dm)) /\ gc_state_h2 s1 = [] /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ (ib1 = n2w (gc_state_a s1 +
        gc_state_n s1)) /\ gc_state_n
      s1 = LENGTH xs1 /\ len_inv s1 /\
      heap_length (APPEND (APPEND (gc_state_h1 s1) (gc_state_h2 s1))
        (gc_state_r4 s1)) + gc_state_n s1 =
      heap_length (APPEND (APPEND (gc_state_h1 s) (gc_state_h2 s))
        (gc_state_r4 s)) + gc_state_n s /\
      pa1 = p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s1)
        (gc_state_h2 s1))) /\
      pb1 = p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s1)
        (gc_state_h2 s1)) + gc_state_n s1) /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
        (gc_state_r4 s1) (gc_state_r3 s1)) (gc_state_r2 s1)) (gc_state_r1
        s1)))`,
  CHEAT_TAC);;

let LENGTH_LESS_EQ_SUM_el_length = prove
 (`!t. LENGTH t <= SUM (MAP el_length t)`,
  CHEAT_TAC);;

let word_gen_gc_move_loop_thm = prove
 (`!k s m dm curr xs s1 pb1 pa1 m1 ib1 i1 frame c1.
    (gen_gc_gc_move_loop gen_conf s k = s1) /\ gc_state_ok s1 /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\ data_to_word_config_len_size
    conf + 2 < dimindex (:'a) /\ gc_state_r3 s = [] /\ gc_state_r2 s = [] /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    (word_gen_gc_move_loop conf k
       (
         // pax
         p + bytes_in_word * n2w (heap_length (gc_state_h1 s)),
        n2w (gc_state_a s),
         // pa
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s))),
        n2w (gc_state_a s + gc_state_n s),
         // pb
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s)) + gc_state_n s),
         // pbx
         p + bytes_in_word * n2w (heap_length (APPEND (APPEND (gc_state_h1
           s) (gc_state_h2 s)) (gc_state_r4 s)) + gc_state_n s),
        (curr:'a word),m,dm) =
      (i1,pa1,ib1,pb1,m1,c1)) /\ len_inv s /\
    (word_heap curr (gc_state_heap s) conf *
     word_heap_parts conf p s xs *
     frame) (fun2set (m,dm)) /\
    ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (APPEND (APPEND (APPEND
      (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap_parts conf p s1 xs1 *
       frame) (fun2set (m1,dm)) /\ gc_state_h2
      s1 = [] /\ gc_state_r4 s1 = [] /\ gc_state_r3 s1 = [] /\ gc_state_r2
        s1 = [] /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ gc_state_n s1 = LENGTH xs1
        /\ len_inv s1 /\
      pa1 = p + bytes_in_word * n2w (heap_length (gc_state_h1 s1)) /\
      pb1 = p + bytes_in_word * n2w (heap_length (gc_state_h1 s1) +
        gc_state_n s1) /\
      (ib1 = n2w (gc_state_a s1 + gc_state_n s1)) /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (gc_state_r1 s1))`,
  CHEAT_TAC);;

let word_gen_gc_thm = prove
 (`!m dm curr s1 pb1 pa1 m1 ib1 i1 frame c1 roots heap roots1 roots1' new.
    (gen_gc gen_conf (roots,heap) = (roots1,s1)) /\ gc_state_ok s1 /\
    (word_gen_gc conf (MAP (word_addr conf) roots,curr,new,
          bytes_in_word * n2w (heap_length heap),m,dm) =
      (roots1',i1,(pa1:'a word),ib1,pb1,m1,c1)) /\
    heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
    heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\ data_to_word_config_len_size
    conf + 2 < dimindex (:'a) /\
    (!t r. (gen_gc_conf_isRef gen_conf (t,r) <=> isMutTag t))
      /\ data_to_word_config_len_size
    conf + 5 <= dimindex (:'a) /\
    good_dimindex (:'a) /\
    (word_heap curr heap conf *
     word_list_exists new (heap_length heap) *
     frame) (fun2set (m,dm)) /\ good_dimindex (:'a) ==>
    (?xs1.
      (word_heap curr (gc_state_heap s1) conf *
       word_heap_parts conf new s1 xs1 *
       frame) (fun2set (m1,dm)) /\ gc_state_h2
      s1 = [] /\ gc_state_r4 s1 = [] /\ gc_state_r3 s1 = [] /\ gc_state_r2
        s1 = [] /\
      roots1' = MAP (word_addr conf) roots1 /\
      heap_length (gc_state_heap s1) = heap_length heap /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ (ib1 = n2w (gc_state_a s1 +
        gc_state_n s1)) /\
      pa1 = new + bytes_in_word * n2w (heap_length (gc_state_h1 s1)) /\
      pb1 = new + bytes_in_word * n2w (heap_length (gc_state_h1 s1) +
        gc_state_n s1) /\
      roots1' = MAP (word_addr conf) roots1 /\ gc_state_n
      s1 = LENGTH xs1 /\ len_inv s1 /\
      ALL (is_Ref (gen_gc_conf_isRef gen_conf)) (gc_state_r1 s1))`,
  CHEAT_TAC);;

(* gc_forward_ptr_APPEND *)
let data_to_word_gcProof_gc_forward_ptr_APPEND = prove
 (`!h1 n h2 a b ok.
   gc_forward_ptr n (APPEND h1 h2) a b ok =
   if n < heap_length h1 then
   (\(h,ok). (APPEND h h2,ok)) (gc_forward_ptr n h1 a b ok)
   else (\(h,ok). (APPEND h1 h,ok)) (gc_forward_ptr (n - heap_length h1)
     h2 a b ok)`,
  CHEAT_TAC);;

let heap_split_APPEND = prove
 (`heap_split (heap_length h1) (APPEND h1 h2) = SOME (h1,h2)`,
  CHEAT_TAC);;

let heap_split_APPEND' = prove
 (`heap_split (SUM (MAP el_length h1)) (APPEND h1 h2) = SOME (h1,h2)`,
  CHEAT_TAC);;

let heap_drop_APPEND = prove
 (`heap_drop (heap_length h1) (APPEND h1 h2) = h2`,
  CHEAT_TAC);;

let heap_take_APPEND = prove
 (`heap_take (heap_length h1) (APPEND h1 h2) = h1`,
  CHEAT_TAC);;

let heap_drop_0 = prove
 (`heap_drop 0 h = h`,
  CHEAT_TAC);;

let gc_forward_ptr_heap_split = prove
 (`!h1 h2 n h3 l n' b ok ok1 heap a b'.
   (heap_lookup n (APPEND (APPEND h1 h2) h3) = SOME (DataElement l n' b)) /\
   (gc_forward_ptr n (APPEND (APPEND h1 h2) h3) a b' ok = (heap,ok1)) /\
   n >= heap_length h1 /\ n < heap_length (APPEND h1 h2) ==> heap = APPEND
     (APPEND h1 (heap_take (heap_length h2) (heap_drop (heap_length h1)
     heap))) h3`,
  CHEAT_TAC);;

let partial_gc_move_heap_split = prove
 (`(gen_gc_partial_gc_move conf s x = (x1,s1)) /\
   heap_segment (gen_gc_partial_conf_gen_start
     conf,gen_gc_partial_conf_refs_start conf) (gc_state_heap s) = SOME
     (h1,h2,h3) /\ gen_gc_partial_conf_gen_start conf <=
     gen_gc_partial_conf_refs_start conf ==> gc_state_heap s1 = APPEND
     (APPEND h1 (heap_take (heap_length h2) (heap_drop (heap_length h1)
     (gc_state_heap s1)))) h3`,
  CHEAT_TAC);;

let partial_gc_move_list_heap_split = prove
 (`!x conf s x1 s1 h1 h2 h3.
   (gen_gc_partial_gc_move_list conf s x = (x1,s1)) /\
   heap_segment (gen_gc_partial_conf_gen_start
     conf,gen_gc_partial_conf_refs_start conf) (gc_state_heap s) = SOME
     (h1,h2,h3) /\ gen_gc_partial_conf_gen_start conf <=
     gen_gc_partial_conf_refs_start conf ==> gc_state_heap s1 = APPEND
     (APPEND h1 (heap_take (heap_length h2) (heap_drop (heap_length h1)
     (gc_state_heap s1)))) h3`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_thm = prove
 (`(gen_gc_partial_gc_move gc_conf gcstate x = (x1,gcstate1)) /\ gc_state_h2
    gcstate = [] /\ gc_state_r4 gcstate = [] /\ gc_state_ok gcstate1
      /\ gen_gc_partial_conf_limit
    gc_conf = heap_length (gc_state_heap gcstate) /\
    good_dimindex (:'a) /\
    heap_length (gc_state_heap gcstate) <= dimword (:'a) DIV 2 EXP
      shift_length conf /\ gen_gc_partial_conf_gen_start
    gc_conf <= gen_gc_partial_conf_refs_start gc_conf
      /\ gen_gc_partial_conf_refs_start
    gc_conf <= heap_length (gc_state_heap gcstate) /\
    (heap_segment (gen_gc_partial_conf_gen_start
      gc_conf,gen_gc_partial_conf_refs_start gc_conf) (gc_state_heap gcstate) =
      SOME (old,current,refs)) /\
    heap_length (gc_state_heap gcstate) * (dimindex (:'a) DIV 8) < dimword
      (:'a) /\
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf *
      misc_word_list pa xs * frame) (fun2set (m,dm)) /\
    (!t r. (gen_gc_partial_conf_isRef gc_conf (t,r) <=> isMutTag t)) /\
    (word_gen_gc_partial_move conf (word_addr conf x,n2w (gc_state_a
      gcstate),pa,curr,m,dm,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gc_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gc_conf)) =
      ((w:'a word_loc),i1,pa1,m1,c1)) /\
    LENGTH xs = gc_state_n gcstate ==>
    (?xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1
        conf *
       word_heap pa (gc_state_h2 gcstate1) conf *
       misc_word_list pa1 xs1 * frame) (fun2set (m1,dm)) /\
      (w = word_addr conf x1) /\
      heap_length (gc_state_heap gcstate1) = heap_length (gc_state_heap
        gcstate) /\
      (heap_segment (gen_gc_partial_conf_gen_start
        gc_conf,gen_gc_partial_conf_refs_start gc_conf) (gc_state_heap
        gcstate1) = SOME (old,current1,refs)) /\
      c1 /\ (i1 = n2w (gc_state_a gcstate1)) /\ gc_state_n gcstate1 = LENGTH
        xs1 /\ gc_state_n
      gcstate = heap_length (gc_state_h2 gcstate1) + gc_state_n gcstate1 +
        heap_length (gc_state_r4 gcstate1) /\
      pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 gcstate1)))`,
  CHEAT_TAC);;

let gc_partial_move_ok_irr = prove
 (`!x s y1 y2 t1 t2 h2 r4.
      gen_gc_partial_gc_move gen_conf s x = (y1,t1) /\
      gen_gc_partial_gc_move gen_conf (gc_state_r4_fupd (K r4)
        (gc_state_h2_fupd (K h2) s)) x = (y2,t2) ==>
      y1 = y2 /\ (?x1 x2. t2 = gc_state_r4_fupd (K x2) (gc_state_h2_fupd
        (K x1) t1))`,
  CHEAT_TAC);;

let gc_partial_move_ok_before = prove
 (`gen_gc_partial_gc_move gen_conf s x = (x1,s1) /\ gc_state_ok s1 ==>
  gc_state_ok s`,
  CHEAT_TAC);;

let gc_partial_move_list_ok_before = prove
 (`!x s x1 s1. gen_gc_partial_gc_move_list gen_conf s x = (x1,s1)
  /\ gc_state_ok s1 ==> gc_state_ok s`,
  CHEAT_TAC);;

let gc_partial_move_ref_list_ok_before = prove
 (`!x s x1 s1. gc_move_ref_list gen_conf s x = (x1,s1) /\ gc_state_ok s1 ==>
  gc_state_ok s`,
  CHEAT_TAC);;

let gc_partial_move_data_ok_before = prove
 (`!gen_conf s s1. gen_gc_partial_gc_move_data gen_conf s = s1 /\ gc_state_ok
  s1 ==> gc_state_ok s`,
  CHEAT_TAC);;

let gc_partial_move_list_ok_irr = prove
 (`!x s y1 y2 t1 t2 h2 r4.
      gen_gc_partial_gc_move_list gen_conf s x = (y1,t1) /\ gc_state_ok t1
        /\
      gen_gc_partial_gc_move_list gen_conf (gc_state_r4_fupd (K r4)
        (gc_state_h2_fupd (K h2) s)) x = (y2,t2) ==> gc_state_ok
      t2`,
  CHEAT_TAC);;

let gc_partial_move_list_ok_irr' = prove
 (`!x s y1 y2 t1 t2 h2 r4.
      gen_gc_partial_gc_move_list gen_conf s x = (y1,t1) /\
      gen_gc_partial_gc_move_list gen_conf (gc_state_r4_fupd (K r4)
        (gc_state_h2_fupd (K h2) s)) x = (y2,t2) ==>
      y1 = y2 /\ (?x1 x2. t2 = gc_state_r4_fupd (K x2) (gc_state_h2_fupd
        (K x1) t1))`,
  CHEAT_TAC);;

let gc_partial_move_ref_list_ok_irr = prove
 (`!x s y1 y2 t1 t2 h2 r4.
      gc_move_ref_list gen_conf s x = (y1,t1) /\ gc_state_ok t1 /\
      gc_move_ref_list gen_conf (gc_state_r4_fupd (K r4) (gc_state_h2_fupd
        (K h2) s)) x = (y2,t2) ==> gc_state_ok
      t2`,
  CHEAT_TAC);;

let gc_partial_move_with_NIL = prove
 (`!x s y t.
      gen_gc_partial_gc_move gen_conf s x = (y,t) /\ gc_state_ok t ==>
      (let (y,s1) = gen_gc_partial_gc_move gen_conf (gc_state_r4_fupd (K [])
        (gc_state_h2_fupd (K []) s)) x in
        (y,gc_state_r4_fupd (K (APPEND (gc_state_r4 s1) (gc_state_r4 s)))
          (gc_state_h2_fupd (K (APPEND (gc_state_h2 s) (gc_state_h2 s1)))
          s1))) = (y,t)`,
  CHEAT_TAC);;

let gc_partial_move_with_NIL_LEMMA = prove
 (`!x s y t h2 r4 y1 t1.
      gen_gc_partial_gc_move gen_conf s x = (y1,t1) /\ gc_state_ok t1 ==>
      (?x1 x2. gc_state_h2
        t1 = APPEND (gc_state_h2 s) x1 /\ gc_state_r4
        t1 = APPEND x2 (gc_state_r4 s) /\
        gen_gc_partial_gc_move gen_conf (gc_state_r4_fupd (K [])
          (gc_state_h2_fupd (K []) s)) x =
          (y1,gc_state_r4_fupd (K x2) (gc_state_h2_fupd (K x1) t1)))`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:2935-2955: HOL4 computes this
   statement *)
let gc_partial_move_list_with_NIL_LEMMA = prove
 (`!(x:('a heap_address) list) (s:('a,'b)gc_state) (y1:('a heap_address)
  list) (t1:('a,'b)gc_state). gen_gc_partial_gc_move_list (gen_conf:'b
  gen_gc_partial_conf) s x = (y1,t1) /\ gc_state_ok t1 ==>
  (?(x1:(('a,'b)heap_element) list) (x2:(('a,'b)heap_element) list).
  gc_state_h2 t1 = APPEND (gc_state_h2 s) x1 /\ gc_state_r4 t1 = APPEND x2
  (gc_state_r4 s) /\ gen_gc_partial_gc_move_list gen_conf (gc_state_h2_fupd
  (K []) (gc_state_r4_fupd (K []) s)) x = (y1,gc_state_h2_fupd (K x1)
  (gc_state_r4_fupd (K x2) t1)))`,
  CHEAT_TAC);;

let gc_partial_move_list_with_NIL = prove
 (`!x s y t.
      gen_gc_partial_gc_move_list gen_conf s x = (y,t) /\ gc_state_ok t ==>
      (let (y,s1) = gen_gc_partial_gc_move_list gen_conf (gc_state_r4_fupd
        (K []) (gc_state_h2_fupd (K []) s)) x in
       (y,gc_state_r4_fupd (K (APPEND (gc_state_r4 s1) (gc_state_r4 s)))
         (gc_state_h2_fupd (K (APPEND (gc_state_h2 s) (gc_state_h2 s1)))
         s1))) = (y,t)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:2967-2989: HOL4 computes this
   statement *)
let gc_partial_move_ref_list_with_NIL_LEMMA = prove
 (`!(x:(('a,'b)heap_element) list) (s:('a,'c)gc_state)
  (y1:(('a,'b)heap_element) list) (t1:('a,'c)gc_state). gc_move_ref_list
  (gen_conf:'c gen_gc_partial_conf) s x = (y1,t1) /\ gc_state_ok t1 ==>
  (?(x1:(('a,'c)heap_element) list) (x2:(('a,'c)heap_element) list).
  gc_state_h2 t1 = APPEND (gc_state_h2 s) x1 /\ gc_state_r4 t1 = APPEND x2
  (gc_state_r4 s) /\ gc_move_ref_list gen_conf (gc_state_h2_fupd (K [])
  (gc_state_r4_fupd (K []) s)) x = (y1,gc_state_h2_fupd (K x1)
  (gc_state_r4_fupd (K x2) t1)))`,
  CHEAT_TAC);;

let gc_partial_move_ref_list_with_NIL = prove
 (`!x s y t.
      gc_move_ref_list gen_conf s x = (y,t) /\ gc_state_ok t ==>
      (let (y,s1) = gc_move_ref_list gen_conf (gc_state_r4_fupd (K [])
        (gc_state_h2_fupd (K []) s)) x in
       (y,gc_state_r4_fupd (K (APPEND (gc_state_r4 s1) (gc_state_r4 s)))
         (gc_state_h2_fupd (K (APPEND (gc_state_h2 s) (gc_state_h2 s1)))
         s1))) = (y,t)`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_roots_thm = prove
 (`!x xs x1 w s1 s pa1 pa m1 m i1 frame dm curr c1 old current refs.
    (gen_gc_partial_gc_move_list gen_conf s x = (x1,s1)) /\ gc_state_ok s1
      /\ gc_state_h2 s = [] /\ gc_state_r4 s = [] /\ gen_gc_partial_conf_limit
    gen_conf = heap_length (gc_state_heap s) /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\ gen_gc_partial_conf_gen_start
    gen_conf <= gen_gc_partial_conf_refs_start gen_conf
      /\ gen_gc_partial_conf_refs_start
    gen_conf <= heap_length (gc_state_heap s) /\
    (heap_segment (gen_gc_partial_conf_gen_start
      gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s) =
      SOME (old,current,refs)) /\
    (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf *
      misc_word_list pa xs * frame) (fun2set (m,dm)) /\
    (word_gen_gc_partial_move_roots conf (MAP (word_addr conf) x,n2w
      (gc_state_a s),pa,
                              (curr:'a word),m,dm,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gen_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gen_conf)) =
      ((w:('a word_loc) list),i1,pa1,m1,c1)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1
        conf *
       word_heap pa (gc_state_h2 s1) conf *
       misc_word_list pa1 xs1 * frame) (fun2set (m1,dm)) /\
      (w = MAP (word_addr conf) x1) /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      (heap_segment (gen_gc_partial_conf_gen_start
        gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
        SOME (old,current1,refs)) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ gc_state_n s1 = LENGTH xs1
        /\ gc_state_n
      s = heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
      pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 s1)))`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_list_thm = prove
 (`!x xs x1 s1 s pa1 pa m1 m i1 frame dm curr c1 k old current refs.
    (gen_gc_partial_gc_move_list gen_conf s x = (x1,s1)) /\ gc_state_ok s1
      /\ gc_state_h2 s = [] /\ gc_state_r4 s = [] /\ gen_gc_partial_conf_limit
    gen_conf = heap_length (gc_state_heap s) /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\ gen_gc_partial_conf_gen_start
    gen_conf <= gen_gc_partial_conf_refs_start gen_conf
      /\ gen_gc_partial_conf_refs_start
    gen_conf <= heap_length (gc_state_heap s) /\
    (heap_segment (gen_gc_partial_conf_gen_start
      gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s) =
      SOME (old,current,refs)) /\
    (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf *
      misc_word_list pa xs *
     misc_word_list k (MAP (word_addr conf) x) * frame) (fun2set (m,dm)) /\
    (word_gen_gc_partial_move_list conf (k,n2w (LENGTH x),n2w (gc_state_a
      s),pa,
                              (curr:'a word),m,dm,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gen_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gen_conf)) =
      (k1,i1,pa1,m1,c1)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) /\ LENGTH x < dimword
      (:'a) ==>
    (?xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1
        conf *
       word_heap pa (gc_state_h2 s1) conf *
       misc_word_list pa1 xs1 *
       misc_word_list k (MAP (word_addr conf) x1) *
       frame) (fun2set (m1,dm)) /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      (heap_segment (gen_gc_partial_conf_gen_start
        gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
        SOME (old,current1,refs)) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ gc_state_n s1 = LENGTH xs1
        /\ gc_state_n
      s = heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
      k1 = k + n2w (LENGTH x) * bytes_in_word /\
      pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 s1)))`,
  CHEAT_TAC);;

let gc_partial_move_heap_lengths = prove
 (`gen_gc_partial_gc_move gen_conf s x = (x1,s1) /\ gc_state_ok s1 ==>
  gc_state_n
    s + heap_length (gc_state_h2 s) = gc_state_n s1 + heap_length
      (gc_state_h2 s1)`,
  CHEAT_TAC);;

let gc_partial_move_list_heap_lengths = prove
 (`!x gen_conf s x1 s1. gen_gc_partial_gc_move_list gen_conf s x = (x1,s1)
  /\ gc_state_ok s1 ==> gc_state_n
     s + heap_length (gc_state_h2 s) = gc_state_n s1 + heap_length
       (gc_state_h2 s1)`,
  CHEAT_TAC);;

let partial_len_inv_def = new_definition
  `partial_len_inv s <=>
     heap_length (gc_state_heap s) =
     heap_length (APPEND (gc_state_h1 s) (gc_state_h2 s)) + gc_state_n s
       + heap_length (APPEND (APPEND (APPEND (APPEND (gc_state_r4 s)
       (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1 s)) (gc_state_old s))`;;

let word_gen_gc_partial_move_data_thm = prove
 (`!k s m dm curr xs s1 pa1 m1 i1 frame c1 old current refs.
    (gen_gc_partial_gc_move_data gen_conf s = s1) /\ gc_state_ok s1
      /\ gen_gc_partial_conf_limit
    gen_conf = heap_length (gc_state_heap s) /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\ gen_gc_partial_conf_gen_start
    gen_conf <= gen_gc_partial_conf_refs_start gen_conf
      /\ gen_gc_partial_conf_refs_start
    gen_conf <= heap_length (gc_state_heap s) /\
    (heap_segment (gen_gc_partial_conf_gen_start
      gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s) =
      SOME (old,current,refs)) /\ data_to_word_config_len_size
    conf + 2 < dimindex (:'a) /\
    (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
    (word_gen_gc_partial_move_data conf k
       (
         // h2a
         p + bytes_in_word * n2w (heap_length (gc_state_h1 s)),
        n2w (gc_state_a s),
         // pa
         p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s)
           (gc_state_h2 s))),
        (curr:'a word),m,dm,
        bytes_in_word * n2w (gen_gc_partial_conf_gen_start gen_conf),
        bytes_in_word * n2w (gen_gc_partial_conf_refs_start gen_conf)) =
      (i1,pa1,m1,c1)) /\
    heap_length (gc_state_h2 s) + gc_state_n s <= k /\ partial_len_inv s /\
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf *
     word_heap p (APPEND (gc_state_h1 s) (gc_state_h2 s)) conf *
     misc_word_list (p + bytes_in_word * n2w (heap_length (APPEND
       (gc_state_h1 s) (gc_state_h2 s)))) xs *
     frame) (fun2set (m,dm)) /\
    ALL (is_Ref (gen_gc_partial_conf_isRef gen_conf)) (APPEND (APPEND
      (APPEND (gc_state_r4 s) (gc_state_r3 s)) (gc_state_r2 s)) (gc_state_r1
      s)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) ==>
    (?xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1
        conf *
       word_heap p (APPEND (gc_state_h1 s1) (gc_state_h2 s1)) conf *
       misc_word_list (p + bytes_in_word * n2w (heap_length (APPEND
         (gc_state_h1 s1) (gc_state_h2 s1)))) xs1 *
       frame) (fun2set (m1,dm)) /\ gc_state_h2 s1 = [] /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      (heap_segment (gen_gc_partial_conf_gen_start
        gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
        SOME (old,current1,refs)) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ gc_state_n
      s1 = LENGTH xs1 /\ partial_len_inv s1 /\
      heap_length (APPEND (APPEND (gc_state_h1 s1) (gc_state_h2 s1))
        (gc_state_r4 s1)) + gc_state_n s1 =
      heap_length (APPEND (APPEND (gc_state_h1 s) (gc_state_h2 s))
        (gc_state_r4 s)) + gc_state_n s /\
      pa1 = p + bytes_in_word * n2w (heap_length (APPEND (gc_state_h1 s1)
        (gc_state_h2 s1))) /\
      ALL (is_Ref (gen_gc_partial_conf_isRef gen_conf)) (APPEND (APPEND
        (APPEND (gc_state_r4 s1) (gc_state_r3 s1)) (gc_state_r2 s1))
        (gc_state_r1 s1)))`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_ref_list_thm = prove
 (`!x ck xs x1 s1 s pa1 pa m1 m i1 frame dm curr c1 k old current refs.
    (gc_move_ref_list gen_conf s x = (x1,s1)) /\ gc_state_ok s1
      /\ gc_state_h2 s = [] /\ gc_state_r4 s = [] /\
    heap_length x <= ck /\ gen_gc_partial_conf_limit
    gen_conf = heap_length (gc_state_heap s) /\
    heap_length (gc_state_heap s) <= dimword (:'a) DIV 2 EXP shift_length
      conf /\ gen_gc_partial_conf_gen_start
    gen_conf <= gen_gc_partial_conf_refs_start gen_conf
      /\ gen_gc_partial_conf_refs_start
    gen_conf <= heap_length (gc_state_heap s) /\
    heap_segment (gen_gc_partial_conf_gen_start
      gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s) =
      SOME (old,current,refs) /\
    heap_length x <= heap_length (gc_state_heap s) /\
    ALL data_to_word_memoryProof_isRef x /\
    (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
    heap_length (gc_state_heap s) * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\
    (word_heap (curr + bytes_in_word * n2w (heap_length old)) current conf *
      misc_word_list pa xs *
     word_heap k x conf * frame) (fun2set (m,dm)) /\
    (word_gen_gc_partial_move_ref_list ck conf (k,n2w (gc_state_a s),pa,
                              (curr:'a word),m,dm,T,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gen_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gen_conf),
                              k + bytes_in_word * n2w (heap_length x)) =
      (i1,pa1,m1,c1)) /\
    LENGTH xs = gc_state_n s /\ good_dimindex (:'a) /\ LENGTH x < dimword
      (:'a) ==>
    (?xs1 current1.
      (word_heap (curr + bytes_in_word * n2w (heap_length old)) current1
        conf *
       word_heap pa (gc_state_h2 s1) conf *
       misc_word_list pa1 xs1 *
       word_heap k x1 conf *
       frame) (fun2set (m1,dm)) /\
      heap_segment (gen_gc_partial_conf_gen_start
        gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
        SOME (old,current1,refs) /\
      heap_length (gc_state_heap s1) = heap_length (gc_state_heap s) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ gc_state_n s1 = LENGTH xs1 /\
      ALL data_to_word_memoryProof_isRef x1 /\ gc_state_n
      s = heap_length (gc_state_h2 s1) + gc_state_n s1 + heap_length
        (gc_state_r4 s1) /\
   pa1 = pa + bytes_in_word * n2w (heap_length (gc_state_h2 s1)))`,
  CHEAT_TAC);;

(* gc_move_ref_list_IMP[local] *)
let data_to_word_gcProof_gc_move_ref_list_IMP = prove
 (`!conf state refs state1 refs1.
   (gc_move_ref_list conf state refs = (refs1,state1)) ==>
   (gc_state_old state1 = gc_state_old state) /\
   (gc_state_h1 state1 = gc_state_h1 state) /\
   (gc_state_r1 state1 = gc_state_r1 state) /\
   (gc_state_r2 state1 = gc_state_r2 state) /\
   (gc_state_r3 state1 = gc_state_r3 state) /\
   (gc_state_r4 state1 = gc_state_r4 state) /\
   (heap_length refs = heap_length refs1) /\
   (!ptr.
      isSomeDataElement (heap_lookup ptr refs) ==>
      isSomeDataElement (heap_lookup ptr refs1))`,
  CHEAT_TAC);;

let heap_length_LENGTH = prove
 (`LENGTH x <= heap_length x`,
  CHEAT_TAC);;

let partial_gc_move_ref_list_isRef = prove
 (`!refs s refs' state'.
   gc_move_ref_list gen_conf s refs = (refs',state') ==> ALL (is_Ref
     (gen_gc_partial_conf_isRef gen_conf)) refs' = ALL (is_Ref
     (gen_gc_partial_conf_isRef gen_conf)) refs`,
  CHEAT_TAC);;

let EVERY_is_Ref_isRef = prove
 (`(!t r. f (t,r) <=> isMutTag t) ==> ALL (is_Ref f) refs = ALL
  data_to_word_memoryProof_isRef refs`,
  CHEAT_TAC);;

let ends_with_refs_def = new_definition
  `ends_with_refs rs heap =
     (?h1 h2. heap_split rs heap = SOME (h1,h2) /\ ALL
       data_to_word_memoryProof_isRef h2)`;;

let word_gen_gc_partial_thm = prove
 (`!m dm curr s1 pa1 m1 i1 frame c1 roots heap roots1 roots1' new.
     (partial_gc gen_conf (roots,heap) = (roots1,s1)) /\ gc_state_ok s1 /\
     heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
     heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
       /\ gen_gc_partial_conf_limit
     gen_conf = heap_length heap /\ gen_gc_partial_conf_gen_start
     gen_conf <= gen_gc_partial_conf_refs_start gen_conf
       /\ gen_gc_partial_conf_refs_start
     gen_conf <= heap_length heap /\
     ends_with_refs (gen_gc_partial_conf_refs_start gen_conf) heap /\
     heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
       /\ data_to_word_config_len_size
     conf + 2 < dimindex (:'a) /\
     (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
     (word_gen_gc_partial conf (MAP (word_addr conf) roots,curr,new,
                              bytes_in_word * n2w (heap_length heap),m,dm,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gen_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gen_conf)) =
                                (roots1',i1,(pa1:'a word),m1,c1)) /\
     (word_heap curr heap conf *
      word_list_exists new (gen_gc_partial_conf_refs_start gen_conf -
        gen_gc_partial_conf_gen_start gen_conf) *
      frame) (fun2set (m,dm)) /\ good_dimindex (:'a) ==>
     (?xs1 current1 refs1.
      (word_heap curr (APPEND (APPEND (gc_state_old s1) current1)
        (gc_state_r1 s1)) conf *
        word_heap new (gc_state_h1 s1) conf *
        misc_word_list (new + bytes_in_word * n2w (heap_length (gc_state_h1
          s1))) xs1 *
        frame) (fun2set (m1,dm)) /\ gc_state_h2
       s1 = [] /\ gc_state_r4 s1 = [] /\ gc_state_r3 s1 = [] /\ gc_state_r2
         s1 = [] /\
       roots1' = MAP (word_addr conf) roots1 /\
       heap_length (gc_state_heap s1) = heap_length heap /\
       heap_segment (gen_gc_partial_conf_gen_start
         gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
         SOME (gc_state_old s1,current1,refs1) /\
       c1 /\ (i1 = n2w (gc_state_a s1)) /\ pa1 = new + bytes_in_word * n2w
         (heap_length (gc_state_h1 s1)) /\ gc_state_n
       s1 = LENGTH xs1 /\ partial_len_inv s1 /\ heap_length (gc_state_h1 s1)
         <= heap_length current1 /\
       heap_length (gc_state_h1 s1) + LENGTH xs1 +
         gen_gc_partial_conf_gen_start gen_conf =
         gen_gc_partial_conf_refs_start gen_conf /\
       ALL (is_Ref (gen_gc_partial_conf_isRef gen_conf)) (gc_state_r1 s1))`,
  CHEAT_TAC);;

let word_gen_gc_partial_full_thm = prove
 (`!m dm curr s1 pa1 m1 i1 frame c1 roots heap roots1 roots1' new.
    (partial_gc gen_conf (roots,heap) = (roots1,s1)) /\ gc_state_ok s1 /\
    heap_length heap <= dimword (:'a) DIV 2 EXP shift_length conf /\
    heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a) /\
    ends_with_refs (gen_gc_partial_conf_refs_start gen_conf) heap
      /\ gen_gc_partial_conf_limit
    gen_conf = heap_length heap /\ gen_gc_partial_conf_gen_start
    gen_conf <= gen_gc_partial_conf_refs_start gen_conf
      /\ gen_gc_partial_conf_refs_start
    gen_conf <= heap_length heap /\
    heap_length heap * (dimindex (:'a) DIV 8) < dimword (:'a)
      /\ data_to_word_config_len_size
    conf + 2 < dimindex (:'a) /\
    (!t r. (gen_gc_partial_conf_isRef gen_conf (t,r) <=> isMutTag t)) /\
    (word_gen_gc_partial_full conf (MAP (word_addr conf) roots,curr,new,
                              bytes_in_word * n2w (heap_length heap),m,dm,
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_gen_start gen_conf),
                              bytes_in_word * n2w
                                (gen_gc_partial_conf_refs_start gen_conf)) =
                                (roots1',i1,(pa1:'a word),m1,c1)) /\
    (word_heap curr heap conf *
     word_list_exists new (heap_length heap) *
     frame) (fun2set (m,dm)) /\ good_dimindex (:'a) ==>
    (?current1 refs1.
      (word_heap curr (gc_state_old s1) conf *
       word_heap (curr + bytes_in_word * n2w (heap_length (gc_state_old
         s1))) (gc_state_h1 s1) conf *
       word_list_exists pa1 (gc_state_n s1) *
       word_heap (pa1 + bytes_in_word * n2w (gc_state_n s1)) (gc_state_r1
         s1) conf *
       word_list_exists new (heap_length heap) *
       frame) (fun2set (m1,dm)) /\ gc_state_h2
      s1 = [] /\ gc_state_r4 s1 = [] /\ gc_state_r3 s1 = [] /\ gc_state_r2
        s1 = [] /\
      roots1' = MAP (word_addr conf) roots1 /\
      heap_length (gc_state_heap s1) = heap_length heap /\
      heap_segment (gen_gc_partial_conf_gen_start
        gen_conf,gen_gc_partial_conf_refs_start gen_conf) (gc_state_heap s1) =
        SOME (gc_state_old s1,current1,refs1) /\
      c1 /\ (i1 = n2w (gc_state_a s1)) /\ pa1 = curr + bytes_in_word * n2w
        (heap_length (APPEND (gc_state_old s1) (gc_state_h1 s1))) /\
      partial_len_inv s1 /\
      ALL (is_Ref (gen_gc_partial_conf_isRef gen_conf)) (gc_state_r1 s1))`,
  CHEAT_TAC);;

let gen_starts_in_store_IMP_SOME_Word = prove
 (`gen_starts_in_store c gens x ==> (?w. x = SOME (word_Word w))`,
  CHEAT_TAC);;

let glob_real_inv = prove
 (`glob_real_inv c other (SOME w) (SOME (glob_real c other w)) <=> isWord w`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:3819-3873: HOL4 computes this
   statement *)
let word_gc_fun_lemma_Simple = prove
 (`abs_ml_inv (c:data_to_word_config) (CONS (v1:dataSem_v) (MAP FST
  (stack':(dataSem_v#'a word_loc) list))) (refs:(dataSem_v bvlSem_ref) spt)
  (CONS (v':('a word_loc) heap_address) (xs:(('a word_loc) heap_address)
  list),(heap:(('a word_loc,data_to_word_memoryProof_tag#('a word_loc)
  list)heap_element)
  list),(be':bool),(a:num),(sp:num),(sp1:num),(gens:gen_state)) (limit':num)
  (ts:num) /\ good_dimindex (:'a) /\ heap_in_memory_store heap a sp sp1 gens
  c (s:(store_name,'a word_loc)fmap) (m:'a word->'a word_loc) (dm:'a
  word->bool) limit' /\ word_addr c v' = FAPPLY s Globals /\ ALL2 (\(v:('a
  word_loc) heap_address) (w:'a word_loc). word_addr c v = w) xs (MAP SND
  stack') /\ full_gc (CONS v' xs,heap,limit') = ((roots2:(('a word_loc)
  heap_address) list),(heap2:(('a word_loc,data_to_word_memoryProof_tag#('a
  word_loc) list)heap_element) list),heap_length heap2,T)
  /\ data_to_word_config_gc_kind c = data_to_word_Simple ==> (?(stack1:('a
  word_loc) list) (m1:'a word->'a word_loc) (s1:(store_name,'a word_loc)fmap)
  (v:('a word_loc) heap_address) (xs:(('a word_loc) heap_address) list).
  word_gc_fun c (MAP SND stack',m,dm,s) = SOME (stack1,m1,s1)
  /\ heap_in_memory_store (APPEND heap2 (heap_expand (limit' - heap_length
  heap2))) (heap_length heap2) (limit' - heap_length heap2) 0 gens c s1 m1 dm
  limit' /\ roots2 = CONS v xs /\ word_addr c v = FAPPLY s1 Globals /\ ALL2
  (\(v:('a word_loc) heap_address) (w:'a word_loc). word_addr c v = w) xs
  (MAP SND (ZIP (MAP FST stack') stack1)) /\ LENGTH stack1 = LENGTH stack')`,
  CHEAT_TAC);;

let do_partial_def = new_definition
  `do_partial c s =
     match data_to_word_config_gc_kind c with data_to_word_Generational l ->
       word_gen_gc_can_do_partial l s
     | _ -> F`;;

let heap_segment_IMP_split = prove
 (`heap_segment (m,n) heap = SOME (x1,x2,x3) ==>
    heap_split m heap = SOME (x1,APPEND x2 x3) /\
    heap_split n heap = SOME (APPEND x1 x2,x3)`,
  CHEAT_TAC);;

let heap_split_IMP_heap_length = prove
 (`!heap n h1 h2.
      heap_split n heap = SOME (h1,h2) ==>
      heap_length h1 = n`,
  CHEAT_TAC);;

let heap_split_APPEND_EQ = prove
 (`!h1 h2 a.
      heap_split a (APPEND h1 h2) = SOME (h1,h2) <=>
      a = heap_length h1`,
  CHEAT_TAC);;

let heap_split_IMP_APPEND = prove
 (`!heap n h1 h2. heap_split n heap = SOME (h1,h2) ==> heap = APPEND h1 h2`,
  CHEAT_TAC);;

let heap_length_nil = prove
 (`heap_length m = 0 <=> m = []`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let abs_ml_inv_GenState_IMP_heap_length_FILTER = prove
 (cake_as_vars (fun () ->
    `abs_ml_inv c stack refs
          (xs,heap,be,a,sp,sp1,GenState n (CONS t ts))
          (heap_length heap) tss /\ data_to_word_config_gc_kind
      c = data_to_word_Generational (CONS y ys) /\
      heap_split (a + sp + sp1) heap = SOME (h1,h2) ==>
      ALL isDataElement h2 /\
      heap_length (FILTER isDataElement heap) = a + heap_length h2`),
  CHEAT_TAC);;

(* [local] *)
let new_trig_ok = prove
 (`a <=+ (bytes_in_word * n2w n) /\ good_dimindex (:'a) ==>
   a <=+ new_trig (bytes_in_word * ((n2w n):'a word)) a x`,
  CHEAT_TAC);;

let byte_aligned_IMP_bytes_in_word = prove
 (`byte_aligned w /\ good_dimindex (:'a) ==> (?v. w = bytes_in_word * (v:'a
  word))`,
  CHEAT_TAC);;

let MULT_bytes_in_word_LESS_EQ_IMP = prove
 (`w2n (k * (bytes_in_word:'a word)) <= w2n (bytes_in_word * (n2w n:'a word))
  /\
    good_dimindex (:'a) ==>
    (?l. k * bytes_in_word = n2w l * bytes_in_word /\ l <= n)`,
  CHEAT_TAC);;

(* [local] *)
let new_trig_LESS_EQ = prove
 (`good_dimindex (:'a) ==>
   (?k. new_trig (bytes_in_word * ((n2w n):'a word)) a22 a33 =
       bytes_in_word * n2w k /\ k <= n)`,
  CHEAT_TAC);;

let alloc_size_def = new_definition
  `alloc_size k = ((if k * (dimindex (:'a) DIV 8) < dimword (:'a) then
                     n2w (k * (dimindex (:'a) DIV 8))
                   else (--(n2w 1))):'a word)`;;

(* HOL4 data_to_word_gcProofScript.sml:4045-4319: HOL4 computes this
   statement *)
let word_gc_fun_lemma = prove
 (`abs_ml_inv (c:data_to_word_config) (CONS (v1:dataSem_v) (MAP FST
  (stack':(dataSem_v#'a word_loc) list))) (refs:(dataSem_v bvlSem_ref) spt)
  (CONS (v':('a word_loc) heap_address) (xs:(('a word_loc) heap_address)
  list),(heap:(('a word_loc,data_to_word_memoryProof_tag#('a word_loc)
  list)heap_element)
  list),(be':bool),(a:num),(sp:num),(sp1:num),(gens:gen_state)) (limit':num)
  (ts:num) /\ good_dimindex (:'a) /\ heap_in_memory_store heap a sp sp1 gens
  c (s:(store_name,'a word_loc)fmap) (m:'a word->'a word_loc) (dm:'a
  word->bool) limit' /\ word_addr c v' = FAPPLY s Globals /\ ALL2 (\(v:('a
  word_loc) heap_address) (w:'a word_loc). word_addr c v = w) xs (MAP SND
  stack') /\ gc_combined (make_gc_conf limit') (data_to_word_config_gc_kind
  c) (CONS v' xs,heap,gens,a + sp + sp1,do_partial c s) = ((roots2:(('a
  word_loc) heap_address) list),(heap2:(('a
  word_loc,data_to_word_memoryProof_tag#('a word_loc) list)heap_element)
  list),(a2:num),(n2:num),(gens2:gen_state),T) ==> (?(stack1:('a word_loc)
  list) (m1:'a word->'a word_loc) (s1:(store_name,'a word_loc)fmap) (k2:num)
  (k3:num) (v:('a word_loc) heap_address) (xs:(('a word_loc) heap_address)
  list). word_gc_fun c (MAP SND stack',m,dm,s) = SOME (stack1,m1,s1)
  /\ heap_in_memory_store heap2 a2 k2 k3 gens2 c s1 m1 dm limit' /\ k2 + k3 =
  n2 /\ (!(l:num list). FLOOKUP s AllocSize = SOME (word_Word (alloc_size
  (k:num))) /\ data_to_word_config_gc_kind c = data_to_word_Generational l
  /\ word_gen_gc_can_do_partial l s ==> wordSem_has_space (word_Word
  (alloc_size k)) (wordSem_state_store_fupd (K s1) ARB) = SOME T)
  /\ (data_to_word_config_gc_kind c = data_to_word_None \/
  data_to_word_config_gc_kind c = data_to_word_Simple ==> k3 = 0) /\ (!(l:num
  list) (k:num). FLOOKUP s AllocSize = SOME (word_Word (alloc_size k))
  /\ data_to_word_config_gc_kind c = data_to_word_Generational l
  /\ ~(word_gen_gc_can_do_partial l s) /\ k <= n2 ==> k <= k2) /\ roots2 =
  CONS v xs /\ word_addr c v = FAPPLY s1 Globals /\ ALL2 (\(v:('a word_loc)
  heap_address) (w:'a word_loc). word_addr c v = w) xs (MAP SND (ZIP (MAP FST
  stack') stack1)) /\ LENGTH stack1 = LENGTH stack')`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let abs_ml_inv_ADD = prove
 (cake_as_vars (fun () ->
    `abs_ml_inv c xs refs (ys,heap2,be,a2,k2 + k3,0,gens2) limit ts
  /\ data_to_word_config_gc_kind
     c = data_to_word_Generational l ==>
     abs_ml_inv c xs refs (ys,heap2,be,a2,k2,k3,gens2) limit ts`),
  CHEAT_TAC);;

let alloc_size_check = prove
 (`w2n (bytes_in_word * (n2w k2:'a word)) < w2n (alloc_size k:'a word) ==>
   k2 * (dimindex (:'a) DIV 8) < dimword (:'a) /\ good_dimindex (:'a) ==>
   k2 < k`,
  CHEAT_TAC);;

let alloc_size_LEQ_IMP = prove
 (`alloc_size k <=+ bytes_in_word * (n2w sp1:'a word) /\
   sp1 * (dimindex (:'a) DIV 8) < dimword (:'a) /\
   good_dimindex (:'a) ==> k <= sp1`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_gc_fun_correct = prove
 (cake_as_vars (fun () ->
    `good_dimindex (:'a) /\
      heap_in_memory_store heap a sp sp1 gens c s m dm limit /\
      word_ml_inv ((heap:(('a word_loc,data_to_word_memoryProof_tag#('a
        word_loc) list)heap_element) list),be,a,sp,sp1,gens) limit ts c refs
        (CONS (v,FAPPLY s Globals) stack) ==>
      (?stack1 m1 s1 heap1 a1 sp1 sp2 gens2 v1 xs.
        word_gc_fun c (MAP SND stack,m,dm,s) = SOME (stack1,m1,s1) /\
        heap_in_memory_store heap1 a1 sp1 sp2 gens2 c s1 m1 dm limit /\
        abs_ml_inv c (CONS v (MAP FST (ZIP (MAP FST stack) stack1))) refs
          (CONS v1 xs,heap1,be,a1,sp1,sp2,gens2) limit ts /\
        word_addr c v1 = FAPPLY s1 Globals /\
        ALL2 (\v w. word_addr c v = w) xs
          (MAP SND (ZIP (MAP FST stack) stack1)) /\
        (FLOOKUP s AllocSize = SOME (word_Word (alloc_size k)) /\
         wordSem_has_space (word_Word ((alloc_size k):'a word))
           (wordSem_state_store_fupd (K s1) t) = SOME F
           /\ ~(data_to_word_config_gc_kind
         c = data_to_word_None) ==>
           sp1 + sp2 < k /\
           all_reachable_from_roots (CONS v1 xs) heap1 /\
           heap_length heap1 = data_length heap1 + sp1 + sp2))`),
  CHEAT_TAC);;

(* -------------------------------------------------------
    definition of state relation
   ------------------------------------------------------- *)

let data_to_word_gcProof_code_rel_def = new_definition
  `data_to_word_gcProof_code_rel c s_code (t_code:(num#'a word_prog) spt) <=>
     sptree_domain t_code = sptree_domain s_code UNION set_of_list (MAP FST
       (data_to_word_stubs (:'a) c)) /\
     ALL (\(n,x). sptree_lookup n t_code = SOME x) (data_to_word_stubs (:'a)
       c) /\
     (!n arg_count prog.
       (sptree_lookup n s_code = SOME ((arg_count:num),prog)) ==>
       (sptree_lookup n t_code = SOME (arg_count + 1,FST
         (data_to_word_comp c n 2 prog))))`;;

let stack_rel_def,stack_rel_ind = define_guess
  `data_to_word_gcProof_stack_rel x1'' x2'' =
     match (x1'',x2'') with
       (dataSem_Env s1 env,StackFrame s2 ws vs NONE) ->
        ALL (\(x1,x2). ~(x1 = 0) /\ EVEN x1) vs /\ s1 = s2 /\
        ALL (\(x1,x2). x1 = 0) ws /\
        ALL_DISTINCT (MAP FST vs) /\
        (!n. IS_SOME (sptree_lookup n env) <=>
            IS_SOME (sptree_lookup (adjust_var n) (fromAList vs)))
     | (dataSem_Exc s1 env n,StackFrame s2 ws vs (SOME (x1,x2,x3))) ->
        data_to_word_gcProof_stack_rel (dataSem_Env s1 env) (StackFrame s2
          ws vs NONE) /\ (x1 = n)
     | (_,_) -> F`;;

let the_global_def = new_definition
  `the_global g = the (dataSem_Number (&0)) (OPTION_MAP (dataSem_RefPtr T)
  g)`;;

let contains_loc_def = define_general
  `contains_loc (StackFrame _ vs _ _) (l1,l2) = (ALOOKUP vs 0 = SOME
  (word_Loc l1 l2))`;;

let code_oracle_rel_def = new_definition
  `code_oracle_rel c (s_compile:'c->(num#num#data_prog) list->(word8
  list#word64 list#'c) option)
       s_compile_oracle t_store (t_compile:'c->(num#num#'a word_prog)
         list->(word8 list#('a word) list#'c) option)
       t_compile_oracle t_code_buffer t_data_buffer <=> buffer_buffer
     t_code_buffer = [] /\ buffer_buffer
     t_data_buffer = [] /\
     FLOOKUP t_store CodeBuffer = SOME (word_Word (buffer_position
       t_code_buffer)) /\
     FLOOKUP t_store CodeBufferEnd =
       SOME (word_Word (buffer_position t_code_buffer + n2w
         (buffer_space_left t_code_buffer))) /\
     FLOOKUP t_store BitmapBuffer = SOME (word_Word (buffer_position
       t_data_buffer)) /\
     FLOOKUP t_store BitmapBufferEnd =
       SOME (word_Word (buffer_position t_data_buffer +
                   bytes_in_word * n2w (buffer_space_left t_data_buffer)))
                     /\
     s_compile = (\cfg. OPTION_MAP (I ## MAP upper_w2w ## I) o t_compile cfg
       o
                        MAP (data_to_word_compile_part c)) /\
     t_compile_oracle = (I ## MAP (data_to_word_compile_part c)) o
       s_compile_oracle /\
     (!n. ALL (\(n,_). data_num_stubs <= n) (SND (s_compile_oracle n)))`;;

let code_oracle_rel_NextFree = prove
 (`code_oracle_rel c scc sco (ts |+ (NextFree,x)) tcc tco cb db <=>
   code_oracle_rel c scc sco ts tcc tco cb db`,
  CHEAT_TAC);;
add_simp code_oracle_rel_NextFree;;

let limits_inv_def = new_definition
  `limits_inv (lims:limits) heaplength t_stack_limit c_len_size c_has_fp_ops
  c_has_fp_tern <=> limits_stack_limit
     lims = t_stack_limit /\ limits_length_limit
     lims = c_len_size /\ limits_arch_64_bit
     lims = (dimindex (:'a) = 64) /\
     heaplength = SOME (word_Word (bytes_in_word * (n2w (limits_heap_limit
       lims):'a word))) /\ limits_heap_limit
     lims * w2n (bytes_in_word:'a word) < dimword (:'a) /\ limits_has_fp_ops
     lims = c_has_fp_ops /\ limits_has_fp_tops
     lims = c_has_fp_tern`;;

(* HOL4 data_to_word_gcProofScript.sml:4501: the ML values that the
   definitions below antiquote *)

let state_rel_thm = assume_definition
  "the port cannot make this definition"
  `data_to_word_gcProof_state_rel c l1 l2 (s:('c,'ffi)dataSem_state)
  (t:('a,'c,'ffi)wordSem_state) v1 locs <=>
     (wordSem_state_ffi
      // I/O, clock and handler are the same, GC is fixed, code is compiled
      t = dataSem_state_ffi s) /\
     (wordSem_state_clock t = dataSem_state_clock s) /\
     (wordSem_state_handler t = dataSem_state_handler s) /\
     (wordSem_state_gc_fun t = word_gc_fun c) /\
     data_to_word_gcProof_code_rel c (dataSem_state_code s)
       (wordSem_state_code t) /\
     code_oracle_rel c (dataSem_state_compile s)
       (dataSem_state_compile_oracle s) (wordSem_state_store t)
       (wordSem_state_compile
       t) (wordSem_state_compile_oracle t) (wordSem_state_code_buffer t)
         (wordSem_state_data_buffer t) /\
     good_dimindex (:'a) /\
     shift_length c < dimindex (:'a) /\
     IS_SOME (dataSem_state_tstamps s) /\
     // the store
     ALL (\n. n IN FDOM (wordSem_state_store t)) [Globals] /\
     (
      // every local is represented in word lang
      v1 = NONE ==> sptree_lookup 0 (wordSem_state_locals t) = SOME
        (word_Loc l1 l2)) /\
     (!n. IS_SOME (sptree_lookup n (dataSem_state_locals s)) ==>
          IS_SOME (sptree_lookup (adjust_var n) (wordSem_state_locals t)))
            /\
     // the stacks contain the same names, have same shape
     ALL2 data_to_word_gcProof_stack_rel (dataSem_state_stack s)
       (wordSem_state_stack t) /\
     ALL2 contains_loc (wordSem_state_stack t) locs /\
     option_le (OPTION_MAP2 (+) (stack_size (wordSem_state_stack t))
       (wordSem_state_locals_size t)) (wordSem_state_stack_max t) /\
     option_le (wordSem_state_stack_max t) (dataSem_state_stack_max s)
       /\ wordSem_state_stack_size
     t = dataSem_state_stack_frame_sizes s /\ wordSem_state_locals_size
     t = dataSem_state_locals_size s /\
     limits_inv (dataSem_state_limits s) (FLOOKUP (wordSem_state_store t)
       HeapLength) (wordSem_state_stack_limit t) (data_to_word_config_len_size
       c) (data_to_word_config_has_fp_ops c) (data_to_word_config_has_fp_tern
       c) /\
     // there exists some GC-compatible abstraction
     memory_rel c (wordSem_state_be t) (THE (dataSem_state_tstamps s))
       (dataSem_state_refs s) (dataSem_state_space s) (wordSem_state_store t)
       (wordSem_state_memory t) (wordSem_state_mdomain t)
       (APPEND (APPEND (APPEND (match v1 with NONE -> [] | SOME vs -> vs)
        (join_env (dataSem_state_locals s) (toAList (inter
          (wordSem_state_locals t) (adjust_set (dataSem_state_locals s))))))
        [(the_global (dataSem_state_global s),FAPPLY (wordSem_state_store t)
          Globals)])
        (flat (dataSem_state_stack s) (wordSem_state_stack t)))`;;

(* [allow_rebind] *)
let data_to_word_gcProof_state_rel_thm = state_rel_thm;;

(* [allow_rebind,compute] *)
let data_to_word_gcProof_state_rel_def =
  REWRITE_RULE [memory_rel_def] data_to_word_gcProof_state_rel_thm;;

(* state_rel_with_clock *)
let data_to_word_gcProof_state_rel_with_clock = prove
 (`data_to_word_gcProof_state_rel a b c s1 s2 d e ==>
   data_to_word_gcProof_state_rel a b c (dataSem_state_clock_fupd (K k)
     s1) (wordSem_state_clock_fupd (K k) s2) d e`,
  CHEAT_TAC);;

(* the relation places no constraint on the FP registers *)
let state_rel_with_fp_regs = prove
 (`data_to_word_gcProof_state_rel a b c s1 (s2:('a,'c,'ffi)wordSem_state) d e
  ==>
   data_to_word_gcProof_state_rel a b c s1 (wordSem_state_fp_regs_fupd (K
     f) s2) d e`,
  CHEAT_TAC);;

(* -------------------------------------------------------
    init
   ------------------------------------------------------- *)

let flat_NIL = prove
 (`flat [] xs = []`,
  CHEAT_TAC);;

let init_store_ok_def = new_definition
  `init_store_ok c store m (dm:'a word->bool) code_buffer' data_buffer' <=>
     (?limit' curr.
       limit' <= max_heap_limit (:'a) c /\
       FLOOKUP store Globals = SOME (word_Word (n2w 0)) /\
       FLOOKUP store GlobReal = SOME (word_Word curr) /\
       FLOOKUP store GenStart = SOME (word_Word (n2w 0)) /\
       FLOOKUP store CurrHeap = SOME (word_Word curr) /\
       FLOOKUP store OtherHeap = FLOOKUP store EndOfHeap /\
       FLOOKUP store NextFree = SOME (word_Word curr) /\
       FLOOKUP store EndOfHeap =
         SOME (word_Word (curr + bytes_in_word * n2w limit')) /\
       FLOOKUP store TriggerGC =
         SOME (word_Word (match data_to_word_config_gc_kind c with
           data_to_word_Generational _ -> curr
                     | _ -> curr + bytes_in_word * n2w limit')) /\
       FLOOKUP store HeapLength =
         SOME (word_Word (bytes_in_word * n2w limit')) /\
       FLOOKUP store CodeBuffer = SOME (word_Word (buffer_position
         code_buffer')) /\
       FLOOKUP store CodeBufferEnd =
         SOME (word_Word (buffer_position code_buffer' + n2w
           (buffer_space_left code_buffer'))) /\
       FLOOKUP store BitmapBuffer = SOME (word_Word (buffer_position
         data_buffer')) /\
       FLOOKUP store BitmapBufferEnd = SOME
         (word_Word (buffer_position data_buffer' +
                bytes_in_word * n2w (buffer_space_left data_buffer')))
                  /\ buffer_buffer
       code_buffer' = [] /\ buffer_buffer
       data_buffer' = [] /\
       (word_list_exists curr (limit' + limit')) (fun2set (m,dm)) /\
       byte_aligned curr)`;;

(* [local] *)
let blocks_unique_empty = prove
 (`blocks_unique v (all_vs LN [])`,
  CHEAT_TAC);;

let state_rel_init = prove
 (`wordSem_state_ffi
       t = ffi /\ wordSem_state_handler t = 0 /\ wordSem_state_gc_fun t =
         word_gc_fun c /\
       data_to_word_gcProof_code_rel c code (wordSem_state_code t) /\
       code_oracle_rel c cc co (wordSem_state_store t)
         (wordSem_state_compile
         t) (wordSem_state_compile_oracle t) (wordSem_state_code_buffer t)
           (wordSem_state_data_buffer t) /\
       good_dimindex (:'a) /\
       sptree_lookup 0 (wordSem_state_locals t) = SOME (word_Loc l1 l2)
         /\ wordSem_state_stack
       t = [] /\ wordSem_state_stack_max
       t = SOME 1 /\ wordSem_state_locals_size
       t = SOME 0 /\ wordSem_state_stack_limit
       t = limits_stack_limit lim /\ data_to_word_config_len_size
       c = limits_length_limit lim /\ data_to_word_config_be
       c = wordSem_state_be t /\
       (limits_arch_64_bit lim <=> dimindex (:'a) = 64) /\ limits_heap_limit
       lim * w2n (bytes_in_word:'a word) < dimword (:'a) /\ FAPPLY
         (wordSem_state_store
       t) HeapLength = word_Word (bytes_in_word * n2w (limits_heap_limit
         lim)) /\ limits_has_fp_ops
       lim = data_to_word_config_has_fp_ops c /\ limits_has_fp_tops
       lim = data_to_word_config_has_fp_tern c /\
       conf_ok (:'a) c /\
       init_store_ok c (wordSem_state_store t) (wordSem_state_memory t)
         (wordSem_state_mdomain t) (wordSem_state_code_buffer t)
         (wordSem_state_data_buffer t) ==>
       data_to_word_gcProof_state_rel c l1 l2 (dataSem_initial_state ffi
         code co cc T lim (wordSem_state_stack_size t) (wordSem_state_clock t))
                         (t:('a,'c,'ffi)wordSem_state) NONE []`,
  CHEAT_TAC);;

(* -------------------------------------------------------
    compiler proof
   ------------------------------------------------------- *)

let adjust_var_NOT_0 = prove
 (`~(adjust_var n = 0)`,
  CHEAT_TAC);;
add_simp adjust_var_NOT_0;;

let state_rel_get_var_IMP = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state)) t v1
  locs ==>
    (dataSem_get_var n (dataSem_state_locals s) = SOME x) ==>
    (?w. wordSem_get_var (adjust_var n) t = SOME w)`,
  CHEAT_TAC);;

let state_rel_get_vars_IMP = prove
 (`!n xs.
      data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state)) t
        NONE locs ==>
      (dataSem_get_vars n (dataSem_state_locals s) = SOME xs) ==>
      (?ws. wordSem_get_vars (MAP adjust_var n) t = SOME ws /\ (LENGTH xs
        = LENGTH ws))`,
  CHEAT_TAC);;

let state_rel_0_get_vars_IMP = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state)) t NONE
  locs ==>
    (dataSem_get_vars n (dataSem_state_locals s) = SOME xs) ==>
    (?ws. wordSem_get_vars (CONS 0 (MAP adjust_var n)) t = SOME (CONS
      (word_Loc l1 l2) ws) /\
         (LENGTH xs = LENGTH ws))`,
  CHEAT_TAC);;

let get_var_T_OR_F = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state))
  (t:('a,'c,'ffi)wordSem_state) NONE locs /\
    dataSem_get_var n (dataSem_state_locals s) = SOME x /\
    wordSem_get_var (adjust_var n) t = SOME w ==> ~(18 MOD dimword (:'a) = 2
      MOD dimword (:'a)) /\
    ((x = dataSem_Boolv T) ==> (w = word_Word (n2w 18))) /\
    ((x = dataSem_Boolv F) ==> (w = word_Word (n2w 2)))`,
  CHEAT_TAC);;

let get_var_isT_OR_isF = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state))
  (t:('a,'c,'ffi)wordSem_state) NONE locs /\
     dataSem_get_var n (dataSem_state_locals s) = SOME x /\
     wordSem_get_var (adjust_var n) t = SOME w ==> ~(18 MOD dimword (:'a) =
       2 MOD dimword (:'a)) /\
     ((isBool T x) ==> (w = word_Word (n2w 18))) /\
     ((isBool F x) ==> (w = word_Word (n2w 2)))`,
  CHEAT_TAC);;

let mk_loc_def = define_general
  `mk_loc (SOME (t1,d1,d2)) = word_Loc d1 d2`;;

let cut_env_IMP_cut_env = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state)) t NONE
  locs /\
    dataSem_cut_env r (dataSem_state_locals s) = SOME x ==>
    (?y. wordSem_cut_env (adjust_sets r) (wordSem_state_locals t) = SOME
      y)`,
  CHEAT_TAC);;

let cut_env_IMP_cut_envs = prove
 (`wordSem_cut_env t l = SOME y ==>
   (?y1 y2. cut_envs t l = SOME (y1,y2) /\ y = sptree_union y2 y1)`,
  CHEAT_TAC);;

let set_vars_sing = prove
 (`wordSem_set_vars [q] [w] s = wordSem_set_var q w s`,
  CHEAT_TAC);;

let jump_exc_call_env = prove
 (`wordSem_jump_exc (wordSem_call_env x y s) =
   wordSem_jump_exc (wordSem_state_stack_max_fupd (K
               (OPTION_MAP2 MAX (wordSem_state_stack_max s)
                 (OPTION_MAP2 (+) (dataSem_stack_size (wordSem_state_stack
                   s)) y))) s)`,
  CHEAT_TAC);;

let jump_exc_dec_clock = prove
 (`mk_loc (wordSem_jump_exc (wordSem_dec_clock s)) = mk_loc (wordSem_jump_exc
  s)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:4836-4838: HOL4 computes this
   statement *)
(* [allow_rebind] *)
let LASTN_ADD1 = prove
 (`LASTN (LENGTH (xs:'a list) + 1) (CONS (x:'a) xs) = CONS x xs`,
  CHEAT_TAC);;

let jump_exc_push_env_NONE = prove
 (`mk_loc (wordSem_jump_exc (wordSem_dec_clock s)) =
   mk_loc (wordSem_jump_exc s) /\
   mk_loc (wordSem_jump_exc (wordSem_push_env y NONE s)) =
   mk_loc (wordSem_jump_exc (s:('a,'c,'ffi)wordSem_state)) /\
   mk_loc (wordSem_jump_exc (wordSem_state_stack_max_fupd (K m)
     (wordSem_push_env y NONE s))) =
   mk_loc (wordSem_jump_exc (s:('a,'c,'ffi)wordSem_state))`,
  CHEAT_TAC);;

let option_le_stack_size_cons = prove
 (`option_le (dataSem_stack_size ys) (dataSem_stack_size (CONS y ys))`,
  CHEAT_TAC);;

let option_le_stack_size_append = prove
 (`!xs ys. option_le (dataSem_stack_size ys) (dataSem_stack_size (APPEND xs
  ys))`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:4878: ML code, not ported *)

(* [local] *)
let is_some_lookup_union = prove
 (`IS_SOME (sptree_lookup n (sptree_union t1 t2)) <=>
   IS_SOME (sptree_lookup n t1) \/ IS_SOME (sptree_lookup n t2)`,
  CHEAT_TAC);;

let option_le_tl = prove
 (`option_le (OPTION_MAP2 (+) (dataSem_stack_size (CONS (StackFrame opt ws vs
  x) ys)) s) t ==>
   option_le (OPTION_MAP2 (+) (dataSem_stack_size ys) opt) t`,
  CHEAT_TAC);;

let inter_union_lemma = prove
 (`ALL (\(x1,x2). x1 = 0) ws ==>
   inter (sptree_union t (fromAList ws)) (adjust_set s) =
   inter t (adjust_set s)`,
  CHEAT_TAC);;

let state_rel_pop_env_IMP = prove
 (`data_to_word_gcProof_state_rel c q l ((s1:('c,'ffi)dataSem_state)) t1 xs
  locs /\
    dataSem_pop_env s1 = SOME s2 ==>
    (?t2 l8 l9 ll.
      wordSem_pop_env t1 = SOME t2 /\ locs = CONS (l8,l9) ll /\
      data_to_word_gcProof_state_rel c l8 l9 s2 t2 xs ll)`,
  CHEAT_TAC);;

let inter_insert_union = prove
 (`inter (sptree_insert n x (sptree_union t1 t2)) s = inter (sptree_union
  (sptree_insert n x t1) t2) s`,
  CHEAT_TAC);;

let state_rel_pop_env_set_var_IMP = prove
 (`data_to_word_gcProof_state_rel c q l ((s1:('c,'ffi)dataSem_state)) t1 (SOME
  [(a,w)]) locs /\
    dataSem_pop_env s1 = SOME s2 ==>
    (?t2 l8 l9 ll.
      wordSem_pop_env t1 = SOME t2 /\ locs = CONS (l8,l9) ll /\
      data_to_word_gcProof_state_rel c l8 l9 (dataSem_set_var q1 a s2)
        (wordSem_set_var (adjust_var q1) w t2) NONE ll)`,
  CHEAT_TAC);;

let BUTLASTN_APPEND_LASTN = prove
 (`!n l. APPEND (BUTLASTN n l) (LASTN n l) = l`,
  CHEAT_TAC);;

let state_rel_jump_exc = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state))
  (t:('a,'c,'ffi)wordSem_state) NONE locs /\
    dataSem_get_var n (dataSem_state_locals s) = SOME x /\
    wordSem_get_var (adjust_var n) t = SOME w /\
    dataSem_jump_exc s = SOME s1 ==>
    (?t1 d1 d2 l5 l6 ll.
      wordSem_jump_exc t = SOME (t1,d1,d2) /\
      LASTN (LENGTH (dataSem_state_stack s1) + 1) locs = CONS (l5,l6) ll /\
      (!i. data_to_word_gcProof_state_rel c l5 l6 (dataSem_set_var i x s1)
        (wordSem_set_var (adjust_var i) w t1) NONE ll))`,
  CHEAT_TAC);;

(* get_vars_IMP_LENGTH *)
let data_to_word_gcProof_get_vars_IMP_LENGTH = prove
 (`!x t s. dataSem_get_vars x s = SOME t ==> LENGTH x = LENGTH t`,
  CHEAT_TAC);;

let get_vars_IMP_LENGTH_word = prove
 (`!x t s. wordSem_get_vars x s = SOME t ==> LENGTH x = LENGTH t`,
  CHEAT_TAC);;

let lookup_adjust_var_fromList2 = prove
 (`sptree_lookup (adjust_var n) (fromList2 (CONS w ws)) = sptree_lookup n
  (sptree_fromList ws)`,
  CHEAT_TAC);;

let stack_rel_IMP_size_of_stack = prove
 (`!xs ys.
     ALL2 data_to_word_gcProof_stack_rel xs ys ==>
     dataSem_stack_size ys = size_of_stack xs`,
  CHEAT_TAC);;

let state_rel_call_env = prove
 (`dataSem_get_vars args (dataSem_state_locals ((s:('c,'ffi)dataSem_state))) =
  SOME q /\
   wordSem_get_vars (MAP adjust_var args) (t:('a,'c,'ffi)wordSem_state) =
     SOME ws /\
   data_to_word_gcProof_state_rel c l5 l6 s t NONE locs ==>
   data_to_word_gcProof_state_rel c l1 l2 (dataSem_call_env q ss
     (dataSem_dec_clock s))
     (wordSem_call_env (CONS (word_Loc l1 l2) ws) ss (wordSem_dec_clock
       t)) NONE locs`,
  CHEAT_TAC);;

let data_get_vars_SNOC_IMP = prove
 (`!x2 x. dataSem_get_vars (SNOC x1 x2) s = SOME x ==>
              (?y1 y2. x = SNOC y1 y2 /\
                      dataSem_get_var x1 s = SOME y1 /\
                      dataSem_get_vars x2 s = SOME y2)`,
  CHEAT_TAC);;
(* [allow_rebind] *)
let data_to_word_gcProof_data_get_vars_SNOC_IMP = data_get_vars_SNOC_IMP;;

let word_get_vars_SNOC_IMP = prove
 (`!x2 x. wordSem_get_vars (SNOC x1 x2) s = SOME x ==>
              (?y1 y2. x = SNOC y1 y2 /\
                 wordSem_get_var x1 s = SOME y1 /\
                 wordSem_get_vars x2 s = SOME y2)`,
  CHEAT_TAC);;
(* [allow_rebind] *)
let data_to_word_gcProof_word_get_vars_SNOC_IMP = word_get_vars_SNOC_IMP;;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_CodePtr = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c (dataSem_state_refs s)
  (CONS (dataSem_CodePtr n,v) xs) ==>
      (v = word_Loc n 0)`),
  CHEAT_TAC);;

let state_rel_CodePtr = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t NONE locs /\
    dataSem_get_vars args (dataSem_state_locals s) = SOME x /\
    wordSem_get_vars (MAP adjust_var args) t = SOME y /\
    LAST x = dataSem_CodePtr n /\ ~(x = []) ==> ~(y = []) /\ LAST y =
      word_Loc n 0`,
  CHEAT_TAC);;

let find_code_thm = prove
 (`!s (t:('a,'c,'ffi)wordSem_state).
         data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state))
           t NONE locs /\
         dataSem_get_vars args (dataSem_state_locals s) = SOME x /\
         wordSem_get_vars (CONS 0 (MAP adjust_var args)) t = SOME (CONS
           (word_Loc l1 l2) ws) /\
         dataSem_find_code dest x (dataSem_state_code s) fs = SOME (q,r,ss)
           ==>
         (?args1 n1 n2.
           wordSem_find_code dest (CONS (word_Loc l1 l2) ws)
             (wordSem_state_code t) fs = SOME (args1,FST (data_to_word_comp c
             n1 n2 r),ss) /\
           data_to_word_gcProof_state_rel c l1 l2 (dataSem_call_env q ss
             (dataSem_dec_clock s))
             (wordSem_call_env args1 ss (wordSem_dec_clock t)) NONE locs)`,
  CHEAT_TAC);;
(* [allow_rebind] *)
let data_to_word_gcProof_find_code_thm = find_code_thm;;

let cut_env_adjust_set_lookup_0 = prove
 (`cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
   sptree_lookup 0 (FST y) = sptree_lookup 0 (wordSem_state_locals t)`,
  CHEAT_TAC);;

let cut_env_IMP_MEM = prove
 (`dataSem_cut_env s r = SOME x ==>
    (IS_SOME (sptree_lookup n x) <=> IS_SOME (sptree_lookup n s))`,
  CHEAT_TAC);;

let cut_env_IMP_lookup = prove
 (`wordSem_cut_env s r = SOME x /\ sptree_lookup n x = SOME q ==>
    sptree_lookup n r = SOME q`,
  CHEAT_TAC);;

let cut_env_IMP_lookup_EQ = prove
 (`dataSem_cut_env r y = SOME x /\ n IN sptree_domain r ==>
    sptree_lookup n x = sptree_lookup n y`,
  CHEAT_TAC);;

let cut_env_res_IS_SOME_IMP = prove
 (`cut_envs r x = SOME y /\ IS_SOME (sptree_lookup k (SND y)) ==>
    IS_SOME (sptree_lookup k x) /\ IS_SOME (sptree_lookup k (SND r))`,
  CHEAT_TAC);;

let adjust_var_cut_env_IMP_MEM = prove
 (`cut_envs (adjust_sets s) r = SOME x ==>
    sptree_domain (SND x) SUBSET EVEN /\
    (IS_SOME (sptree_lookup (adjust_var n) (SND x)) <=> IS_SOME
      (sptree_lookup n s))`,
  CHEAT_TAC);;

let NOT_0_domain = prove
 (`~(0 IN sptree_domain (adjust_set names))`,
  CHEAT_TAC);;

let cut_envs_SND_nonzero = prove
 (`cut_envs (adjust_sets r) l = SOME y ==>
   sptree_lookup 0 (SND y) = NONE`,
  CHEAT_TAC);;

let lookup_adjust_var_after_cut = prove
 (`sptree_lookup (adjust_var p_1) (SND y) = SOME z1 /\
   cut_envs x l = SOME y /\
   sptree_lookup (adjust_var p_1) l = SOME z2 ==> z1 = z2`,
  CHEAT_TAC);;

let state_rel_call_env_push_opt = prove
 (`!(opt:(num#'a word_prog#num#num) option).
     data_to_word_gcProof_state_rel c l1 l2 s t (SOME (ZIP xs ws)) locs /\
     sptree_lookup 0 (wordSem_state_locals t) = SOME (word_Loc l1 l2) /\
     LENGTH xs = LENGTH ws /\
     dataSem_cut_env r (dataSem_state_locals s) = SOME x /\
     cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
     data_to_word_gcProof_state_rel c q l
       (dataSem_call_env xs ss (dataSem_push_env x (IS_SOME opt)
         (dataSem_dec_clock s)))
       (wordSem_call_env (CONS (word_Loc q l) ws) ss (wordSem_push_env y opt
         (wordSem_dec_clock t))) NONE
       (CONS (l1,l2) locs)`,
  CHEAT_TAC);;

let state_rel_call_env_push = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t (SOME (ZIP xs ws)) locs /\
   LENGTH xs = LENGTH ws /\
   sptree_lookup 0 (wordSem_state_locals t) = SOME (word_Loc l1 l2) /\
   dataSem_cut_env r (dataSem_state_locals s) = SOME x /\
   cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
   data_to_word_gcProof_state_rel c q l
     (dataSem_call_env xs ss (dataSem_push_env x F (dataSem_dec_clock s)))
     (wordSem_call_env (CONS (word_Loc q l) ws) ss (wordSem_push_env y NONE
       (wordSem_dec_clock t))) NONE
     (CONS (l1,l2) locs)`,
  CHEAT_TAC);;

let state_rel_call_env_push_env = prove
 (`// TODO: tidy up proof
   !(opt:(num#'a word_prog#num#num) option).
     data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state)
       NONE locs /\
     dataSem_get_vars args (dataSem_state_locals s) = SOME xs /\
     wordSem_get_vars (MAP adjust_var args) t = SOME ws /\
     dataSem_cut_env r (dataSem_state_locals s) = SOME x /\
     cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
     data_to_word_gcProof_state_rel c q l (dataSem_call_env xs ss
       (dataSem_push_env x (IS_SOME opt) (dataSem_dec_clock s)))
        (wordSem_call_env (CONS (word_Loc q l) ws) ss (wordSem_push_env y
          opt (wordSem_dec_clock t))) NONE
        (CONS (l1,l2) locs)`,
  CHEAT_TAC);;

let find_code_thm_ret = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
   dataSem_get_vars args (dataSem_state_locals s) = SOME xs /\
   wordSem_get_vars (MAP adjust_var args) t = SOME ws /\
   dataSem_find_code dest xs (dataSem_state_code s) fs = SOME (ys,prog,ss)
     /\
   dataSem_cut_env r (dataSem_state_locals s) = SOME x /\
   cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
   (?args1 n1 n2.
     wordSem_find_code dest (CONS (word_Loc q l) ws) (wordSem_state_code t)
       fs = SOME (args1,FST (data_to_word_comp c n1 n2 prog),ss) /\
     data_to_word_gcProof_state_rel c q l (dataSem_call_env ys ss
       (dataSem_push_env x F (dataSem_dec_clock s)))
       (wordSem_call_env args1 ss (wordSem_push_env y NONE
       (wordSem_dec_clock t))) NONE (CONS (l1,l2) locs))`,
  CHEAT_TAC);;

let find_code_thm_handler = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
   dataSem_get_vars args (dataSem_state_locals s) = SOME xs /\
   wordSem_get_vars (MAP adjust_var args) t = SOME ws /\
   dataSem_find_code dest xs (dataSem_state_code s) fs = SOME (ys,prog,ss)
     /\
   dataSem_cut_env r (dataSem_state_locals s) = SOME x /\
   cut_envs (adjust_sets r) (wordSem_state_locals t) = SOME y ==>
   (?args1 n1 n2.
     wordSem_find_code dest (CONS (word_Loc q l) ws) (wordSem_state_code t)
       fs = SOME (args1,FST (data_to_word_comp c n1 n2 prog),ss) /\
     data_to_word_gcProof_state_rel c q l (dataSem_call_env ys ss
       (dataSem_push_env x T (dataSem_dec_clock s)))
       (wordSem_call_env args1 ss (wordSem_push_env y
          (SOME (adjust_var x0,(prog1:'a word_prog),nn,l + 1))
       (wordSem_dec_clock t))) NONE (CONS (l1,l2) locs))`,
  CHEAT_TAC);;

let data_find_code = prove
 (`dataSem_find_code dest xs code fs = SOME (ys,prog,ss) ==> ~(bad_dest_args
  dest xs)`,
  CHEAT_TAC);;

let s_key_eq_LENGTH = prove
 (`!xs ys. s_key_eq xs ys ==> (LENGTH xs = LENGTH ys)`,
  CHEAT_TAC);;

(* s_key_eq_LASTN *)
let data_to_word_gcProof_s_key_eq_LASTN = prove
 (`!xs ys n. s_key_eq xs ys ==> s_key_eq (LASTN n xs) (LASTN n ys)`,
  CHEAT_TAC);;

let evaluate_mk_loc_EQ = prove
 (`wordSem_evaluate (q,t) = (NONE,(t1:('a,'b,'c)wordSem_state)) ==>
    mk_loc (wordSem_jump_exc t1) = ((mk_loc (wordSem_jump_exc t)):'a
      word_loc)`,
  CHEAT_TAC);;

let mk_loc_eq_push_env_exc_Exception = prove
 (`wordSem_evaluate
      ((c:'a word_prog),wordSem_call_env args1 ss
            (wordSem_push_env y (SOME (x0,(prog1:'a word_prog),x1,l))
               (wordSem_dec_clock t))) = (SOME (wordSem_Exception xx
                 w),(t1:('a,'b,'c)wordSem_state)) ==>
    mk_loc (wordSem_jump_exc t1) = (mk_loc (wordSem_jump_exc t):'a
      word_loc)`,
  CHEAT_TAC);;

let evaluate_IMP_domain_EQ = prove
 (`wordSem_evaluate (c,wordSem_call_env (args1:('a word_loc) list) ss
     (wordSem_push_env y (opt:(num#'a word_prog#num#num) option)
       (wordSem_dec_clock t))) =
      (SOME (wordSem_Result ll w),t1) /\ wordSem_pop_env t1 = SOME t2 ==>
    sptree_domain (wordSem_state_locals t2) = sptree_domain (FST y) UNION
      sptree_domain (SND y)`,
  CHEAT_TAC);;

let evaluate_IMP_domain_EQ_Exc = prove
 (`wordSem_evaluate (c,wordSem_call_env args1 ss (wordSem_push_env y
      (SOME (x0,(prog1:'a word_prog),x1,l))
      (wordSem_dec_clock (t:('a,'b,'c)wordSem_state)))) = (SOME
        (wordSem_Exception ll w),t1) ==>
    sptree_domain (wordSem_state_locals t1) = sptree_domain (FST y) UNION
      sptree_domain (SND y)`,
  CHEAT_TAC);;

let mk_loc_jump_exc = prove
 (`mk_loc (wordSem_jump_exc
          (wordSem_call_env args1 ss
             (wordSem_push_env y (SOME (adjust_var n,prog1,x0,l))
                (wordSem_dec_clock t)))) = word_Loc x0 l`,
  CHEAT_TAC);;

let data_to_word_gcProof_inc_clock_def = new_definition
  `data_to_word_gcProof_inc_clock n (t:('a,'c,'ffi)wordSem_state) =
  wordSem_state_clock_fupd (K (wordSem_state_clock t + n)) t`;;

(* inc_clock_0 *)
let data_to_word_gcProof_inc_clock_0 = prove
 (`!t. data_to_word_gcProof_inc_clock 0 t = t`,
  CHEAT_TAC);;
add_simp data_to_word_gcProof_inc_clock_0;;

(* inc_clock_inc_clock *)
let data_to_word_gcProof_inc_clock_inc_clock = prove
 (`!t. data_to_word_gcProof_inc_clock n (data_to_word_gcProof_inc_clock m t)
  = data_to_word_gcProof_inc_clock (n + m) t`,
  CHEAT_TAC);;
add_simp data_to_word_gcProof_inc_clock_inc_clock;;

let mk_loc_jmup_exc_inc_clock = prove
 (`mk_loc (wordSem_jump_exc (data_to_word_gcProof_inc_clock ck t)) = mk_loc
  (wordSem_jump_exc t)`,
  CHEAT_TAC);;
add_simp mk_loc_jmup_exc_inc_clock;;

let jump_exc_inc_clock_EQ_NONE = prove
 (`wordSem_jump_exc (data_to_word_gcProof_inc_clock n s) = NONE <=>
  wordSem_jump_exc s = NONE`,
  CHEAT_TAC);;

let state_rel_lookup_globals = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t v1 locs /\ dataSem_state_global s
  = SOME g ==>
   // ∧
   // FLOOKUP s.refs g = SOME (ValueArray gs)
   (?x u.
   FLOOKUP (wordSem_state_store t) Globals = SOME (word_Word (get_addr c x
     u)))`,
  CHEAT_TAC);;

let state_rel_cut_env = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t NONE locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x ==>
    data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_locals_fupd (K
      x) s) t NONE locs`,
  CHEAT_TAC);;

let state_rel_get_var_Block = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t v1 locs /\
   dataSem_get_var n (dataSem_state_locals s) = SOME (dataSem_Block ts tag
     vs) ==>
   (?w. wordSem_get_var (adjust_var n) t = SOME (word_Word w))`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:5826: ML code, not ported *)

let state_rel_cut_state_opt_get_var = prove
 (`data_to_word_gcProof_state_rel c l1 l2 ((s:('c,'ffi)dataSem_state)) t NONE
  locs /\
   dataSem_cut_state_opt names_opt s = SOME x /\
   dataSem_get_var v (dataSem_state_locals x) = SOME w ==>
   (?s'. data_to_word_gcProof_state_rel c l1 l2
     ((s':('c,'ffi)dataSem_state)) t NONE locs /\
        dataSem_get_var v (dataSem_state_locals s') = SOME w)`,
  CHEAT_TAC);;

(* [allow_rebind] *)
let jump_exc_push_env_NONE_simp = prove
 (`(wordSem_jump_exc (wordSem_dec_clock t) = NONE <=> wordSem_jump_exc t =
  NONE) /\
   (wordSem_jump_exc (wordSem_push_env y NONE t) = NONE <=> wordSem_jump_exc
     t = NONE) /\
   (wordSem_jump_exc (wordSem_state_stack_max_fupd (K b) t) = NONE <=>
     wordSem_jump_exc t = NONE)`,
  CHEAT_TAC);;

let s_key_eq_handler_eq_IMP = prove
 (`s_key_eq (wordSem_state_stack t) (wordSem_state_stack t1)
  /\ wordSem_state_handler t = wordSem_state_handler t1 ==>
    (~(wordSem_jump_exc t1 = NONE) <=> ~(wordSem_jump_exc t = NONE))`,
  CHEAT_TAC);;

let eval_NONE_IMP_jump_exc_NONE_EQ = prove
 (`wordSem_evaluate (q,t) = (NONE,t1) ==> (wordSem_jump_exc t1 = NONE <=>
  wordSem_jump_exc t = NONE)`,
  CHEAT_TAC);;

let jump_exc_push_env_SOME = prove
 (`~(wordSem_jump_exc (wordSem_push_env y (SOME (x,prog1,l1,l2)) t) = NONE)`,
  CHEAT_TAC);;

let eval_push_env_T_Raise_IMP_stack_length = prove
 (`dataSem_evaluate (p,dataSem_call_env ys ss (dataSem_push_env x T
  (dataSem_dec_clock (s:('c,'ffi)dataSem_state)))) =
       (SOME (Rerr (Rraise a)),r') ==>
    LENGTH (dataSem_state_stack r') = LENGTH (dataSem_state_stack s)`,
  CHEAT_TAC);;

let eval_push_env_SOME_exc_IMP_s_key_eq = prove
 (`wordSem_evaluate (p,wordSem_call_env args1 ss (wordSem_push_env y (SOME
  (x1,x2,x3,x4)) (wordSem_dec_clock t))) =
      (SOME (wordSem_Exception l w),t1) ==>
    s_key_eq (wordSem_state_stack t1) (wordSem_state_stack t)
      /\ wordSem_state_handler t = wordSem_state_handler t1`,
  CHEAT_TAC);;

let eval_exc_stack_shorter = prove
 (`dataSem_evaluate (c,dataSem_call_env ys ss (dataSem_push_env x F
  (dataSem_dec_clock (s:('c,'ffi)dataSem_state)))) =
      (SOME (Rerr (Rraise a)),r') ==>
    LENGTH (dataSem_state_stack r') < LENGTH (dataSem_state_stack s)`,
  CHEAT_TAC);;

let NOT_1_domain = prove
 (`~(1 IN sptree_domain (adjust_set names))`,
  CHEAT_TAC);;

let NOT_3_domain = prove
 (`~(3 IN sptree_domain (adjust_set names))`,
  CHEAT_TAC);;

let NOT_5_domain = prove
 (`~(5 IN sptree_domain (adjust_set names))`,
  CHEAT_TAC);;

let cut_names_adjust_set_insert_1 = prove
 (`cut_names (adjust_set names) (sptree_insert 1 w l) = cut_names (adjust_set
  names) l`,
  CHEAT_TAC);;

let cut_names_adjust_set_insert_3 = prove
 (`cut_names (adjust_set names) (sptree_insert 3 w l) = cut_names (adjust_set
  names) l`,
  CHEAT_TAC);;

let case_EQ_SOME_IFF = prove
 (`(match p with NONE -> NONE | SOME x -> g x) = SOME y <=>
    (?x. p = SOME x /\ g x = SOME y)`,
  CHEAT_TAC);;

let state_rel_set_store_AllocSize = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (wordSem_set_store AllocSize
  (word_Word w) t) v locs =
    data_to_word_gcProof_state_rel c l1 l2 s t v locs`,
  CHEAT_TAC);;

let inter_insert = prove
 (`inter (sptree_insert n x t1) t2 =
    if n IN sptree_domain t2 then sptree_insert n x (inter t1 t2) else
      inter t1 t2`,
  CHEAT_TAC);;

let lookup_0_adjust_set = prove
 (`sptree_lookup 0 (adjust_set l) = NONE`,
  CHEAT_TAC);;

let lookup_1_adjust_set = prove
 (`sptree_lookup 1 (adjust_set l) = NONE`,
  CHEAT_TAC);;

let lookup_3_adjust_set = prove
 (`sptree_lookup 3 (adjust_set l) = NONE`,
  CHEAT_TAC);;

let lookup_5_adjust_set = prove
 (`sptree_lookup 5 (adjust_set l) = NONE`,
  CHEAT_TAC);;

let lookup_ODD_adjust_set = prove
 (`ODD n ==> sptree_lookup n (adjust_set l) = NONE`,
  CHEAT_TAC);;

let wf_adjust_set = prove
 (`sptree_wf (adjust_set s)`,
  CHEAT_TAC);;

let lookup_adjust_set = prove
 (`sptree_lookup n (adjust_set s) =
   if ODD n \/ n = 0 then NONE else if (n - 2) DIV 2 IN sptree_domain s
     then SOME one else NONE`,
  CHEAT_TAC);;

let adjust_set_inter = prove
 (`adjust_set (inter t1 t2) = inter (adjust_set t1) (adjust_set t2)`,
  CHEAT_TAC);;

let state_rel_insert_1 = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (wordSem_state_locals_fupd (K
  (sptree_insert 1 x (wordSem_state_locals t))) t) v locs =
    data_to_word_gcProof_state_rel c l1 l2 s t v locs`,
  CHEAT_TAC);;

let state_rel_insert_3 = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (wordSem_state_locals_fupd (K
  (sptree_insert 3 x (wordSem_state_locals t))) t) v locs =
    data_to_word_gcProof_state_rel c l1 l2 s t v locs`,
  CHEAT_TAC);;

let state_rel_insert_7 = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (wordSem_state_locals_fupd (K
  (sptree_insert 7 x (wordSem_state_locals t))) t) v locs =
    data_to_word_gcProof_state_rel c l1 l2 s t v locs`,
  CHEAT_TAC);;

let state_rel_insert_3_1 = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (wordSem_state_locals_fupd (K
  (sptree_insert 3 x (sptree_insert 1 y (wordSem_state_locals t)))) t) v locs =
    data_to_word_gcProof_state_rel c l1 l2 s t v locs`,
  CHEAT_TAC);;

let state_rel_inc_clock = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs ==>
    data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_clock_fupd (K
      (dataSem_state_clock s + 1)) s)
                      (wordSem_state_clock_fupd (K (wordSem_state_clock t
                        + 1)) t) NONE locs`,
  CHEAT_TAC);;

(* dec_clock_inc_clock *)
let data_to_word_gcProof_dec_clock_inc_clock = prove
 (`(dataSem_dec_clock (dataSem_state_clock_fupd (K (dataSem_state_clock s + 1))
  s) = s) /\
    (wordSem_dec_clock (wordSem_state_clock_fupd (K (wordSem_state_clock t
      + 1)) t) = t)`,
  CHEAT_TAC);;

let word_gc_move_IMP_isWord = prove
 (`word_gc_move c' (word_Word c,i,pa,old,m,dm) = (w1,i1,pa1,m1,c1) ==> isWord
  w1`,
  CHEAT_TAC);;

let word_gen_gc_move_IMP_isWord = prove
 (`word_gen_gc_move c' (word_Word c,i,pa,ib,pb,old,m,dm) =
  (w1,i1,pa1,ib1,pb1,m1,c1) ==>
   isWord w1`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_IMP_isWord = prove
 (`word_gen_gc_partial_move c' (word_Word c,i,pa,old,m,dm,gs,rs) =
  (w1,i1,pa1,m1,c1) ==>
   isWord w1`,
  CHEAT_TAC);;

let loc_ok_def = new_definition
  `loc_ok x1''' =
   match x1''' with
     word_Loc m n -> (n = 0)
   | _ -> T`;;
add_simp loc_ok_def;;

let loc_ok_word_addr = prove
 (`loc_ok (word_addr c w)`,
  CHEAT_TAC);;

(* [local] *)
let word_gc_move_roots_IMP_FILTER0 = prove
 (`!ws i pa old m dm ws2 i2 pa2 m2 c2 c.
     word_gc_move_roots c (ws,i,pa,old,m,dm) = (ws2,i2,pa2,m2,c2) /\
     ALL loc_ok ws ==>
     word_gc_move_roots c (FILTER isWord ws,i,pa,old,m,dm) =
                          (FILTER isWord ws2,i2,pa2,m2,c2)`,
  CHEAT_TAC);;

(* [local] *)
let word_gen_gc_move_roots_IMP_FILTER0 = prove
 (`!ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
     word_gen_gc_move_roots c (ws,i,pa,ib,pb,old,m,dm) =
                              (ws2,i2,pa2,ib2,pb2,m2,c2) /\
     ALL loc_ok ws ==>
     word_gen_gc_move_roots c (FILTER isWord ws,i,pa,ib,pb,old,m,dm) =
                              (FILTER isWord ws2,i2,pa2,ib2,pb2,m2,c2)`,
  CHEAT_TAC);;

let word_gen_gc_partial_move_roots_IMP_FILTER = prove
 (`!ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
     word_gen_gc_partial_move_roots c (ws,i,pa,old,m,dm,gs,rs) =
                              (ws2,i2,pa2,m2,c2) /\
     ALL loc_ok ws ==>
     word_gen_gc_partial_move_roots c (FILTER isWord ws,i,pa,old,m,dm,gs,rs)
       =
                              (FILTER isWord ws2,i2,pa2,m2,c2)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:6232: the ML values that the
   definitions below antiquote *)

let word_gc_fun_IMP_FILTER = prove
 (`word_gc_fun c (xs,m,dm,s) = SOME (stack1,m1,s1) /\
   ALL loc_ok xs ==>
   word_gc_fun c (FILTER isWord xs,m,dm,s) = SOME (FILTER isWord
     stack1,m1,s1)`,
  CHEAT_TAC);;

make_size "word_loc";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let loc_merge_def,loc_merge_ind = define_wf
  `MEASURE (\(x0,x1).      list_size (word_loc_size (\x. 0)) x0 +
  list_size (word_loc_size (\x. 0)) x1)`
  `(loc_merge [] ys = []) /\
   (loc_merge (CONS (word_Loc l1 l2) xs) ys = CONS (word_Loc l1 l2)
    (loc_merge xs ys)) /\
   (loc_merge (CONS (word_Word w) xs) (CONS y ys) = CONS y (loc_merge xs
    ys)) /\
   (loc_merge (CONS (word_Word w) xs) [] = CONS (word_Word w) xs)`;;

let LENGTH_loc_merge = prove
 (`!xs ys. LENGTH (loc_merge xs ys) = LENGTH xs`,
  CHEAT_TAC);;

let word_gc_move_roots_IMP_FILTER = prove
 (`!ws i pa old m dm ws2 i2 pa2 m2 c2 c.
      word_gc_move_roots c (FILTER isWord ws,i,pa,old,m,dm) =
                           (ws2,i2,pa2,m2,c2) /\
      ALL loc_ok ws ==>
      word_gc_move_roots c (ws,i,pa,old,m,dm) =
                           (loc_merge ws ws2,i2,pa2,m2,c2)`,
  CHEAT_TAC);;

let word_gen_gc_move_roots_IMP_FILTER = prove
 (`!ws i pa ib pb old m dm ws2 i2 pa2 ib2 pb2 m2 c2 c.
      word_gen_gc_move_roots c (FILTER isWord ws,i,pa,ib,pb,old,m,dm) =
        (ws2,i2,pa2,ib2,pb2,m2,c2) /\
      ALL loc_ok ws ==>
      word_gen_gc_move_roots c (ws,i,pa,ib,pb,old,m,dm) =
                           (loc_merge ws ws2,i2,pa2,ib2,pb2,m2,c2)`,
  CHEAT_TAC);;

(* word_gen_gc_partial_move_roots_IMP_FILTER[allow_rebind] *)
let data_to_word_gcProof_word_gen_gc_partial_move_roots_IMP_FILTER = prove
 (`!ws i pa old m dm gs rs ws2 i2 pa2 m2 c2 c.
      word_gen_gc_partial_move_roots c (FILTER isWord
        ws,i,pa,old,m,dm,gs,rs) =
                              (ws2,i2,pa2,m2,c2) /\
      ALL loc_ok ws ==>
      word_gen_gc_partial_move_roots c (ws,i,pa,old,m,dm,gs,rs) =
                              (loc_merge ws ws2,i2,pa2,m2,c2)`,
  CHEAT_TAC);;

let loc_merge_FILTER_isWord = prove
 (`!xs. loc_merge xs (FILTER isWord xs) = xs`,
  CHEAT_TAC);;

let word_gc_fun_loc_merge = prove
 (`word_gc_fun c (FILTER isWord xs,m,dm,s) = SOME (ys,m1,s1) /\
   ALL loc_ok xs ==>
   word_gc_fun c (xs,m,dm,s) = SOME (loc_merge xs ys,m1,s1)`,
  CHEAT_TAC);;

let word_gc_fun_IMP = prove
 (`word_gc_fun c (xs,m,dm,s) = SOME (ys,m1,s1) ==>
    FLOOKUP s1 AllocSize = FLOOKUP s AllocSize /\
    FLOOKUP s1 Handler = FLOOKUP s Handler /\
    FLOOKUP s1 CodeBuffer = FLOOKUP s CodeBuffer /\
    FLOOKUP s1 CodeBufferEnd = FLOOKUP s CodeBufferEnd /\
    FLOOKUP s1 BitmapBuffer = FLOOKUP s BitmapBuffer /\
    FLOOKUP s1 BitmapBufferEnd = FLOOKUP s BitmapBufferEnd /\
    FLOOKUP s1 (Temp (n2w 29)) = FLOOKUP s (Temp (n2w 29)) /\
    FLOOKUP s1 HeapLength = FLOOKUP s HeapLength /\
    Globals IN FDOM s1`,
  CHEAT_TAC);;

let gc_fun_const_ok_word_gc_fun = prove
 (`gc_fun_const_ok (word_gc_fun c)`,
  CHEAT_TAC);;

let gc_fun_ok_word_gc_fun = prove
 (`gc_fun_ok (word_gc_fun c1)`,
  CHEAT_TAC);;

let word_gc_fun_APPEND_IMP = prove
 (`word_gc_fun c (APPEND xs ys,m,dm,s) = SOME (zs,m1,s1) ==>
    (?zs1 zs2. zs = APPEND zs1 zs2 /\ LENGTH xs = LENGTH zs1 /\ LENGTH ys
      = LENGTH zs2)`,
  CHEAT_TAC);;

(* [allow_rebind] *)
let IMP_loc_merge_APPEND = prove
 (`!ts qs xs ys.
         LENGTH (FILTER isWord ts) = LENGTH qs ==>
         loc_merge (APPEND ts xs) (APPEND qs ys) = APPEND (loc_merge ts
           qs) (loc_merge xs ys)`,
  CHEAT_TAC);;

let TAKE_DROP_loc_merge_APPEND = prove
 (`TAKE (LENGTH q) (APPEND (loc_merge (MAP SND q) xs) ys) = loc_merge (MAP SND
  q) xs /\
   DROP (LENGTH q) (APPEND (loc_merge (MAP SND q) xs) ys) = ys`,
  CHEAT_TAC);;

let loc_merge_NIL = prove
 (`!xs. loc_merge xs [] = xs`,
  CHEAT_TAC);;

let loc_merge_APPEND = prove
 (`!xs1 xs2 ys.
      ?zs1 zs2. loc_merge (APPEND xs1 xs2) ys = APPEND zs1 zs2 /\
                LENGTH zs1 = LENGTH xs1 /\ LENGTH xs2 = LENGTH xs2 /\
                (?ts. loc_merge xs2 ts = zs2)`,
  CHEAT_TAC);;

let EVERY2_loc_merge = prove
 (`!xs ys. ALL2 (\x y. (isWord y ==> isWord x) /\
                          (~(isWord x) ==> x = y)) xs (loc_merge xs ys)`,
  CHEAT_TAC);;

let dec_stack_loc_merge_enc_stack = prove
 (`!xs ys. ?ss. wordSem_dec_stack (loc_merge (wordSem_enc_stack xs) ys) xs =
  SOME ss`,
  CHEAT_TAC);;

let ALOOKUP_ZIP = prove
 (`!l zs1.
      ALOOKUP l (0:num) = SOME (word_Loc q r) /\
      ALL2 (\x y. (isWord y ==> isWord x) /\
        (~(isWord x) ==> x = y)) (MAP SND l) zs1 ==>
      ALOOKUP (ZIP (MAP FST l) zs1) 0 = SOME (word_Loc q r)`,
  CHEAT_TAC);;

let stack_rel_dec_stack_IMP_stack_rel = prove
 (`!xs ys ts stack' locs.
      ALL2 data_to_word_gcProof_stack_rel ts xs /\ ALL2 contains_loc xs locs
        /\
      wordSem_dec_stack (loc_merge (wordSem_enc_stack xs) ys) xs = SOME
        stack' ==>
      ALL2 data_to_word_gcProof_stack_rel ts stack' /\ ALL2 contains_loc
        stack' locs`,
  CHEAT_TAC);;

let join_env_NIL = prove
 (`join_env s [] = []`,
  CHEAT_TAC);;

let join_env_CONS = prove
 (`join_env s (CONS (n,v) xs) =
    if ~(n = 0) /\ EVEN n then CONS (THE (sptree_lookup ((n - 2) DIV 2)
      s),v) (join_env s xs)
    else join_env s xs`,
  CHEAT_TAC);;

let FILTER_enc_stack_lemma = prove
 (`!xs ys.
      ALL2 data_to_word_gcProof_stack_rel xs ys ==>
      FILTER isWord (MAP SND (flat xs ys)) =
      FILTER isWord (wordSem_enc_stack ys)`,
  CHEAT_TAC);;

let stack_rel_simp = prove
 (`(data_to_word_gcProof_stack_rel (dataSem_Env i s) y <=>
    (?rets vs. data_to_word_gcProof_stack_rel ((dataSem_Env i
      s:dataSem_stack)) y /\ (y = StackFrame i rets vs NONE))) /\
   (data_to_word_gcProof_stack_rel (dataSem_Exc i s n) y <=>
    (?rets vs x1 x2 x3. data_to_word_gcProof_stack_rel (dataSem_Exc i s n)
      y /\ (y = StackFrame i rets vs (SOME (x1,x2,x3)))))`,
  CHEAT_TAC);;

let join_env_EQ_ZIP = prove
 (`!vs s zs1.
      ALL (\(x1,x2). ~(x1 = 0) /\ EVEN x1) vs /\
      LENGTH (join_env s vs) = LENGTH zs1 /\
      ALL2 (\x y. isWord x = isWord y /\ (~(isWord x) ==> x = y))
         (MAP SND (join_env s vs)) zs1 ==>
      join_env s
        (ZIP (MAP FST vs) (loc_merge (MAP SND vs) (FILTER isWord zs1))) =
      ZIP (MAP FST (join_env s vs)) zs1`,
  CHEAT_TAC);;

let LENGTH_MAP_SND_join_env_IMP = prove
 (`!vs zs1 s.
      ALL2 (\x y. (isWord x = isWord y) /\ (~(isWord x) ==> x = y))
        (MAP SND (join_env s vs)) zs1 /\
      ALL (\(x1,x2). ~(x1 = 0) /\ EVEN x1) vs /\
      LENGTH (join_env s vs) = LENGTH zs1 ==>
      LENGTH (FILTER isWord (MAP SND vs)) = LENGTH (FILTER isWord zs1)`,
  CHEAT_TAC);;

(* lemma1 *)
let data_to_word_gcProof_lemma1 = prove
 (`(y1 = y2) /\ (x1 = x2) ==> (f x1 y1 = f x2 y2)`,
  CHEAT_TAC);;

(* [allow_rebind] *)
let word_gc_fun_EL_lemma = prove
 (`!xs ys stack1 m dm st m1 s1 stack'.
         ALL2 data_to_word_gcProof_stack_rel xs stack' /\
         ALL2 (\x y. isWord x = isWord y /\ (~(isWord x) ==> x = y))
            (MAP SND (flat xs ys)) stack1 /\
         wordSem_dec_stack (loc_merge (wordSem_enc_stack ys) (FILTER isWord
           stack1)) ys =
           SOME stack' /\ ALL2 data_to_word_gcProof_stack_rel xs ys ==>
         (flat xs stack' =
          ZIP (MAP FST (flat xs ys)) stack1)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_ml_inv_cons_snoc = prove
 (cake_as_vars (fun () ->
    `word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (CONS x xs) ==>
     word_ml_inv (heap,be,a,sp,sp1,gens) limit ts c refs (APPEND xs [x])`),
  CHEAT_TAC);;

let size_of_cons = prove
 (`size_of lims (CONS x xs) refs seen =
     let (n1,refs1,seen1) = size_of lims xs refs seen in
     let (n2,refs2,seen2) = size_of lims [x] refs1 seen1 in
       (n1 + n2,refs2,seen2)`,
  CHEAT_TAC);;

let size_of_global_to_vs = prove
 (`!xs. size_of lims (APPEND xs (global_to_vs x)) refs seen =
        size_of lims (APPEND xs [the_global x]) refs seen`,
  CHEAT_TAC);;

let toListA_mk = prove
 (`toListA a (mk_BN t1 t2) = toListA a (BN t1 t2) /\
   toListA a (mk_BS t1 x t2) = toListA a (BS t1 x t2)`,
  CHEAT_TAC);;

let PERM_toList_delete = prove
 (`!k s x.
     sptree_lookup k s = SOME x ==>
     PERM (sptree_toList s) (CONS x (sptree_toList (sptree_delete k s)))`,
  CHEAT_TAC);;

let PERM_lookup_toList_lemma = prove
 (`!l s.
     (!n. IS_SOME (sptree_lookup n s) <=> IS_SOME (ALOOKUP l (adjust_var
       n))) /\
     ALL_DISTINCT (MAP FST l) ==>
     PERM (MAP FST
        (MAP (\(n,v). (THE (sptree_lookup ((n - 2) DIV 2) s),v))
           (FILTER (\(n,v). ~(n = 0) /\ EVEN n) l))) (sptree_toList s)`,
  CHEAT_TAC);;

let flat_PERM_extract_stack = prove
 (`!xs ys.
     ALL2 data_to_word_gcProof_stack_rel xs ys ==>
     PERM (MAP FST (flat xs ys)) (FLAT (MAP extract_stack xs))`,
  CHEAT_TAC);;

let ALL_DISTINCT_data_pointers = prove
 (`!heap. ALL_DISTINCT (data_pointers heap)`,
  CHEAT_TAC);;

let SUM_MAP_lookup_len_LESS_EQ = prove
 (`!p1 p2.
     set_of_list p1 SUBSET set_of_list p2 /\ ALL_DISTINCT p1 ==>
     SUM (MAP (lookup_len heap) p1) <= SUM (MAP (lookup_len heap) p2)`,
  CHEAT_TAC);;

let set_data_pointers = prove
 (`set_of_list (data_pointers heap) = {a | isSomeDataElement (heap_lookup a
  heap)}`,
  CHEAT_TAC);;

let traverse_heap = cake_inductive
  `(!heap p1.
      traverse_heap heap p1 [] p1) /\
   (!heap vs1 vs2 vars p1 p2 p3.
      traverse_heap heap p1 vs1 p2 /\
      traverse_heap heap p2 vs2 p3 /\
      set_of_list vars = set_of_list (APPEND vs1 vs2) ==>
      traverse_heap heap p1 vars p3) /\
   (!heap p1 d.
      traverse_heap heap p1 [gc_shared_Data d] p1) /\
   (!heap p1 n t.
      MEM n p1 ==>
      traverse_heap heap p1 [gc_shared_Pointer n t] p1) /\
   (!heap p1 n t p2 xs l d.
      heap_lookup n heap = SOME (DataElement xs l d) /\
      traverse_heap heap (CONS n p1) xs p2 ==>
      traverse_heap heap p1 [gc_shared_Pointer n t] p2)`;;

(* [local] *)
let size_of_Block = prove
 (`size_of lims [dataSem_Block ts tag vs] refs seen =
   if vs = [] \/ IS_SOME (sptree_lookup ts seen) then (0,refs,seen)
   else let (n,refs',seen') = size_of lims vs refs (sptree_insert ts one
     seen) in (n + LENGTH vs + 1,refs',seen')`,
  CHEAT_TAC);;

let LENGTH_n2mw_LE_bignum_digits = prove
 (`!n m.
     good_dimindex (:'a) /\ n <= m ==>
     LENGTH ((n2mw n):('a word) list) <= bignum_digits (dimindex (:'a) =
       64) m`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let soundness_size_of = prove
 (cake_as_vars (fun () ->
    `!lims roots r1 s1 root_vars
       (vars:(('a word_loc) heap_address) list) n2 r2 s2 p1 refs.
       (!n. reachable_refs root_vars refs n /\ n IN FDOM f ==>
            bc_ref_inv c n refs (f,tf,heap,be)) /\
       no_thunks_in_refs refs /\
       ALL2 (\v x. v_inv c v refs (x,f,tf,heap)) root_vars vars /\
       PERM roots root_vars /\ good_dimindex (:'a) /\
       IMAGE (FAPPLY tf) (sptree_domain s1) SUBSET set_of_list p1 /\
       IMAGE (FAPPLY f) (sptree_domain refs DIFF sptree_domain r1) SUBSET
         set_of_list p1 /\
       FDOM f SUBSET sptree_domain refs /\ subspt r1 refs /\
       (limits_arch_64_bit lims <=> dimindex (:'a) = 64) /\
       size_of lims roots r1 s1 = (n2,r2,s2) ==>
       (?p2. SUM (MAP (lookup_len heap) p2) <= n2 + SUM (MAP (lookup_len
         heap) p1) /\
            traverse_heap heap p1 vars p2 /\ subspt r2 refs /\
            IMAGE (FAPPLY tf) (sptree_domain s2) SUBSET set_of_list p2 /\
            IMAGE (FAPPLY f) (sptree_domain refs DIFF sptree_domain r2)
              SUBSET set_of_list p2)`),
  CHEAT_TAC);;

let traverse_heap_reachable_set_mono = prove
 (`!heap1 ps vars ps2. traverse_heap heap1 ps vars ps2 ==>
   set_of_list ps SUBSET set_of_list ps2`,
  CHEAT_TAC);;

let traverse_heap_reachable_aux_vars_gc_edge = prove
 (`!heap ps vars ps2. traverse_heap heap ps vars ps2 ==>
   (!vars2.
   (!y z. MEM y ps /\ gc_edge heap y z ==>
      MEM z ps \/ (?t. MEM (gc_shared_Pointer z t) (APPEND vars vars2))) ==>
   (set_of_list ps SUBSET set_of_list ps2) /\
   (!y t. MEM (gc_shared_Pointer y t) vars ==>
      MEM y ps2 \/ (?t. MEM (gc_shared_Pointer y t) vars2)) /\
   (!y z. MEM y ps2 /\ gc_edge heap y z ==>
      MEM z ps2 \/ (?t. MEM (gc_shared_Pointer z t) vars2)))`,
  CHEAT_TAC);;

let traverse_heap_reachable_RTC_gc_edge = prove
 (`traverse_heap heap [] vars ps2 ==>
   (!p x. RTC (gc_edge heap) p x ==> MEM p ps2 ==> MEM x ps2)`,
  CHEAT_TAC);;

let traverse_heap_reachable = prove
 (`traverse_heap heap1 [] vars p2 /\
   reachable_addresses vars heap1 x ==> MEM x p2`,
  CHEAT_TAC);;

(* [local] *)
let stack_rel_imp_subset = prove
 (`!xs ys.
     ALL2 data_to_word_gcProof_stack_rel xs ys ==>
     set_of_list (wordSem_enc_stack ys) SUBSET set_of_list (MAP SND (flat
       xs ys))`,
  CHEAT_TAC);;

(* Root-set-generalised alloc chain: the _gen theorems bound the NotEnoughSpace
   heap usage over any roots2 with PERM roots2 (dups ++ canonical roots) and
   set dups SUBSET roots.  alloc_lemma / AllocVar_thm are corollaries (dups:=[]);
   AllocVar_thm_nary supplies the args-prepended narrow cut as roots2. *)

let PERM_toList_lookup_eq = prove
 (`!m1 m2. (!k. sptree_lookup k m1 = sptree_lookup k (m2:'a spt)) ==>
           PERM (sptree_toList m1) (sptree_toList m2)`,
  CHEAT_TAC);;

let LIST_REL_exists_witness = prove
 (`!xs. (!x. MEM x xs ==> (?y. P x y)) ==> (?ys. ALL2 P xs ys)`,
  CHEAT_TAC);;

let get_vars_PERM_toList_inter = prove
 (`!args x' (vals:'a list).
     dataSem_get_vars args locals = SOME vals ==>
     (?dups.
       PERM (APPEND vals (sptree_toList (inter locals x')))
            (APPEND dups (sptree_toList (inter locals (list_insert args
              x')))) /\
       set_of_list dups SUBSET set_of_list vals /\
       set_of_list vals SUBSET set_of_list (sptree_toList (inter locals
         (list_insert args x'))))`,
  CHEAT_TAC);;

let soundness_size_of_gen = prove
 (`!lims (roots2:dataSem_v list) dups root_vars
    (vars:(('a word_loc) heap_address) list) n2 r2 s2 refs c f tf heap be'.
     (!n. reachable_refs root_vars refs n /\ n IN FDOM f ==>
          bc_ref_inv c n refs (f,tf,heap,be')) /\
     no_thunks_in_refs refs /\
     ALL2 (\v x. v_inv c v refs (x,f,tf,heap)) root_vars vars /\
     PERM roots2 (APPEND dups root_vars) /\
     set_of_list dups SUBSET set_of_list root_vars /\
     good_dimindex (:'a) /\
     FDOM f SUBSET sptree_domain refs /\
     (limits_arch_64_bit lims <=> dimindex (:'a) = 64) /\
     size_of lims roots2 refs LN = (n2,r2,s2) ==>
     (?p2. SUM (MAP (lookup_len heap) p2) <= n2 /\
          (!x. reachable_addresses vars heap x ==> MEM x p2))`,
  CHEAT_TAC);;

let state_rel_gc_gen = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs ==>
    FLOOKUP (wordSem_state_store t) AllocSize = SOME (word_Word (alloc_size
      k)) /\ dataSem_state_locals
    s = LN /\ wordSem_state_locals
    t = LS (word_Loc l1 l2) ==>
    (?t2 wl m st w1 w2 stack'. wordSem_state_gc_fun
      t (wordSem_enc_stack (wordSem_state_stack t),wordSem_state_memory
        t,wordSem_state_mdomain t,wordSem_state_store t) =
        SOME (wl,m,st) /\
      wordSem_dec_stack wl (wordSem_state_stack t) = SOME stack' /\
      FLOOKUP st (Temp (n2w 29)) = FLOOKUP (wordSem_state_store t) (Temp
        (n2w 29)) /\
      FLOOKUP st AllocSize = SOME (word_Word (alloc_size k)) /\
      (wordSem_has_space (word_Word ((alloc_size k):'a word))
        (wordSem_state_store_fupd (K st) t) = SOME F
        /\ ~(data_to_word_config_gc_kind
       c = data_to_word_None) /\ no_thunks_in_refs (dataSem_state_refs s)
         ==>
         (!roots2 dups n2 r2 s2.
           PERM roots2 (APPEND (APPEND dups (FLAT (MAP extract_stack
             (dataSem_state_stack s))))
                        [the_global (dataSem_state_global s)]) /\
           set_of_list dups SUBSET set_of_list (APPEND (FLAT (MAP
             extract_stack (dataSem_state_stack s)))
                              [the_global (dataSem_state_global s)]) /\
           size_of (dataSem_state_limits s) roots2 (dataSem_state_refs s) LN
             = (n2,r2,s2) ==> limits_heap_limit (dataSem_state_limits
           s) < n2 + k)) /\
      data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K 0)
        s)
        (wordSem_state_memory_fupd (K m) (wordSem_state_store_fupd (K st)
          (wordSem_state_stack_fupd (K stack') t))) NONE locs)`,
  CHEAT_TAC);;


let cut_locals_def = new_definition
  `cut_locals names (s:('a,'b)dataSem_state) =
     match dataSem_cut_env names (dataSem_state_locals s) with SOME env ->
       dataSem_state_locals_fupd (K env) s
     | NONE -> dataSem_state_locals_fupd (K LN) s`;;

let size_of_heap_call_push_env = prove
 (`dataSem_cut_env names (dataSem_state_locals s) = SOME x ==>
   size_of_heap (dataSem_call_env [] ss (dataSem_push_env x F s)) =
     size_of_heap (dataSem_state_locals_fupd (K x) s)`,
  CHEAT_TAC);;

let gc_lemma_gen = prove
 (`let t0 = wordSem_call_env [word_Loc l1 l2] ss (wordSem_push_env y
        (NONE:(num#'a word_prog#num#num) option) t) in
      dataSem_cut_env names (dataSem_state_locals
        (s:('c,'ffi)dataSem_state)) = SOME x /\
      data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state)
        NONE locs /\
      FLOOKUP (wordSem_state_store t) AllocSize = SOME (word_Word
        (alloc_size k)) /\
      cut_envs (adjust_sets names) (wordSem_state_locals t) = SOME y ==>
      (?t2 wl m st w1 w2 stack'. wordSem_state_gc_fun
        t0 (wordSem_enc_stack (wordSem_state_stack t0),wordSem_state_memory
          t0,wordSem_state_mdomain t0,wordSem_state_store t0) =
          SOME (wl,m,st) /\
        wordSem_dec_stack wl (wordSem_state_stack t0) = SOME stack' /\
        wordSem_pop_env (wordSem_state_memory_fupd (K m)
          (wordSem_state_store_fupd (K st) (wordSem_state_stack_fupd (K stack')
          t0))) = SOME t2 /\
        FLOOKUP (wordSem_state_store t2) (Temp (n2w 29)) = FLOOKUP
          (wordSem_state_store t) (Temp (n2w 29)) /\
        FLOOKUP (wordSem_state_store t2) AllocSize = SOME (word_Word
          (alloc_size k)) /\
        (wordSem_has_space (word_Word ((alloc_size k):'a word)) t2 = SOME F
          /\ ~(data_to_word_config_gc_kind
         c = data_to_word_None) /\ no_thunks_in_refs (dataSem_state_refs s)
           ==>
           (!roots2 dups n2 r2 s2.
             PERM roots2 (APPEND (APPEND (APPEND dups (sptree_toList x))
               (FLAT (MAP extract_stack (dataSem_state_stack s))))
                          [the_global (dataSem_state_global s)]) /\
             set_of_list dups SUBSET set_of_list (APPEND (APPEND
               (sptree_toList x) (FLAT (MAP extract_stack (dataSem_state_stack
               s))))
                              [the_global (dataSem_state_global s)]) /\
             size_of (dataSem_state_limits s) roots2 (dataSem_state_refs s)
               LN = (n2,r2,s2) ==> limits_heap_limit (dataSem_state_limits
             s) < n2 + k)) /\
        data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_stack_max_fupd
          (K (OPTION_MAP2 MAX
          (OPTION_MAP2 MAX (dataSem_state_stack_max s)
             (size_of_stack (CONS (dataSem_Env (dataSem_state_locals_size s)
               x) (dataSem_state_stack s))))
          (OPTION_MAP2 (+) (size_of_stack (CONS (dataSem_Env
            (dataSem_state_locals_size s) x) (dataSem_state_stack s))) ss)))
            (dataSem_state_space_fupd (K 0) (dataSem_state_locals_fupd (K x)
            s))) t2 NONE locs)`,
  CHEAT_TAC);;


let gc_add_call_env = prove
 (`(match wordSem_gc (wordSem_push_env y NONE t5) with NONE -> (SOME
  wordSem_Error,x)
     | SOME s' -> (match wordSem_pop_env s' with NONE -> (SOME
       wordSem_Error,wordSem_flush_state T s')
                  | SOME s' -> f s')) = (res,t) ==>
    (match wordSem_gc (wordSem_call_env [word_Loc l1 l2] (SOME 0)
      (wordSem_push_env y NONE t5)) with NONE -> (SOME wordSem_Error,x)
     | SOME s' -> (match wordSem_pop_env s' with NONE -> (SOME
       wordSem_Error,wordSem_flush_state T s')
                  | SOME s' -> f s')) = (res,t)`,
  CHEAT_TAC);;

let has_space_state_rel = prove
 (`wordSem_has_space (word_Word ((alloc_size k):'a word))
  (r:('a,'c,'ffi)wordSem_state) = SOME T /\
   data_to_word_gcProof_state_rel c l1 l2 s r NONE locs ==>
   data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K k)
     s) r NONE locs`,
  CHEAT_TAC);;

let evaluate_IMP_inc_clock = prove
 (`wordSem_evaluate (q,t) = (NONE,t1) ==>
    wordSem_evaluate (q,data_to_word_gcProof_inc_clock ck t) =
      (NONE,data_to_word_gcProof_inc_clock ck t1)`,
  CHEAT_TAC);;

let evaluate_IMP_inc_clock_Ex = prove
 (`wordSem_evaluate (q,t) = (SOME (wordSem_Exception x y),t1) ==>
    wordSem_evaluate (q,data_to_word_gcProof_inc_clock ck t) = (SOME
      (wordSem_Exception x y),data_to_word_gcProof_inc_clock ck t1)`,
  CHEAT_TAC);;

let get_var_inc_clock = prove
 (`wordSem_get_var n (data_to_word_gcProof_inc_clock k s) = wordSem_get_var n
  s`,
  CHEAT_TAC);;

let get_vars_inc_clock = prove
 (`wordSem_get_vars n (data_to_word_gcProof_inc_clock k s) = wordSem_get_vars
  n s`,
  CHEAT_TAC);;

let set_var_inc_clock = prove
 (`wordSem_set_var n x (data_to_word_gcProof_inc_clock ck t) =
  data_to_word_gcProof_inc_clock ck (wordSem_set_var n x t)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:7721-7724: ML code, not ported *)

let w2n_minus_1_LESS_EQ = prove
 (`(w2n (--((n2w 1):'a word)) <= w2n (w:'a word)) <=> w + (n2w 1) = (n2w 0)`,
  CHEAT_TAC);;

let bytes_in_word_ADD_1_NOT_ZERO = prove
 (`good_dimindex (:'a) ==> ~(bytes_in_word * w + (n2w 1) = ((n2w 0):'a word))`,
  CHEAT_TAC);;

let option_le_OPTION_MAP2_MAX = prove
 (`option_le (OPTION_MAP2 MAX n m) n = option_le m n /\
   option_le (OPTION_MAP2 MAX m n) n = option_le m n`,
  CHEAT_TAC);;

let alloc_lemma_gen = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
    wordSem_alloc (alloc_size k) (adjust_sets names) t =
      ((q:('a wordSem_result) option),r) ==>
    (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi
     r = dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
       (dataSem_state_stack_max s) /\
     (~(data_to_word_config_gc_kind c = data_to_word_None)
       /\ no_thunks_in_refs (dataSem_state_refs s) ==>
        (!roots2 dups n2 r2 s2.
          PERM roots2 (APPEND (APPEND (APPEND dups (sptree_toList x)) (FLAT
            (MAP extract_stack (dataSem_state_stack s))))
                       [the_global (dataSem_state_global s)]) /\
          set_of_list dups SUBSET set_of_list (APPEND (APPEND (sptree_toList
            x) (FLAT (MAP extract_stack (dataSem_state_stack s))))
                              [the_global (dataSem_state_global s)]) /\
          size_of (dataSem_state_limits s) roots2 (dataSem_state_refs s) LN
            = (n2,r2,s2) ==> limits_heap_limit (dataSem_state_limits
          s) < n2 + k))) /\
    (~(q = SOME wordSem_NotEnoughSpace) ==>
     data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K k)
       (dataSem_state_locals_fupd (K x) s)) r NONE locs /\ ~(alloc_size k =
       --((n2w 1):'a word)) /\
     FLOOKUP (wordSem_state_store r) (Temp (n2w 29)) = FLOOKUP
       (wordSem_state_store t) (Temp (n2w 29)) /\ wordSem_state_code
     r = wordSem_state_code t /\ wordSem_state_code_buffer
     r = wordSem_state_code_buffer t /\ wordSem_state_data_buffer
     r = wordSem_state_data_buffer t /\ wordSem_state_compile_oracle
     r = wordSem_state_compile_oracle t /\
     q = NONE)`,
  CHEAT_TAC);;
(* HOL4 data_to_word_gcProofScript.sml:7887-7892: a proof *)

let alloc_lemma = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
    wordSem_alloc (alloc_size k) (adjust_sets names) t =
      ((q:('a wordSem_result) option),r) ==>
    (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi
     r = dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
       (dataSem_state_stack_max s) /\
     (~(data_to_word_config_gc_kind c = data_to_word_None)
       /\ no_thunks_in_refs (dataSem_state_refs s) ==> limits_heap_limit
       (dataSem_state_limits
       s) < size_of_heap (cut_locals names s) + k)) /\
    (~(q = SOME wordSem_NotEnoughSpace) ==>
     data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K k)
       (dataSem_state_locals_fupd (K x) s)) r NONE locs /\ ~(alloc_size k =
       --((n2w 1):'a word)) /\
     FLOOKUP (wordSem_state_store r) (Temp (n2w 29)) = FLOOKUP
       (wordSem_state_store t) (Temp (n2w 29)) /\ wordSem_state_code
     r = wordSem_state_code t /\ wordSem_state_code_buffer
     r = wordSem_state_code_buffer t /\ wordSem_state_data_buffer
     r = wordSem_state_data_buffer t /\ wordSem_state_compile_oracle
     r = wordSem_state_compile_oracle t /\
     q = NONE)`,
  CHEAT_TAC);;


let cut_names_adjust_set_insert_ODD = prove
 (`ODD n ==> cut_names (adjust_set the_names) (sptree_insert n w s) =
             cut_names (adjust_set the_names) s`,
  CHEAT_TAC);;

let cut_env_adjust_sets_ODD = prove
 (`ODD n ==> wordSem_cut_env (adjust_sets names) (sptree_insert n w s) =
           wordSem_cut_env (adjust_sets names) s`,
  CHEAT_TAC);;

let cut_envs_adjust_sets_ODD = prove
 (`ODD n ==> cut_envs (adjust_sets names) (sptree_insert n w s) =
           cut_envs (adjust_sets names) s`,
  CHEAT_TAC);;

let alloc_locals_insert_1 = prove
 (`wordSem_alloc k (adjust_sets names) (wordSem_state_locals_fupd (K
  (sptree_insert 1 w (wordSem_state_locals t))) t) =
   wordSem_alloc k (adjust_sets names) t`,
  CHEAT_TAC);;

let evaluate_GiveUp = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs ==>
    (?r. wordSem_evaluate (GiveUp,t) = (SOME wordSem_NotEnoughSpace,r)
      /\ wordSem_state_ffi
        r = dataSem_state_ffi s /\ wordSem_state_ffi t = dataSem_state_ffi
          s)`,
  CHEAT_TAC);;

let insert_insert_3_1 = prove
 (`sptree_insert 3 x (sptree_insert 1 y t) = sptree_insert 1 y (sptree_insert
  3 x t)`,
  CHEAT_TAC);;

let shift_lsl = prove
 (`good_dimindex (:'a) ==> w << backend_common_word_shift (:'a) = w *
  (bytes_in_word:'a word)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:8030-8035: a proof *)

let alloc_size_dimword = prove
 (`good_dimindex (:'a) ==>
    alloc_size (dimword (:'a)) = --((n2w 1):'a word)`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:8045-8049: ML code, not ported *)

let alloc_fail = prove
 (`good_dimindex (:'a) /\ data_to_word_gcProof_state_rel c l1 l2
  ((s:('c,'ffi)dataSem_state)) t NONE locs /\
   dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
   wordSem_alloc (--((n2w 1):'a word)) (adjust_sets names) t = (q,r) ==>
   (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi r =
     dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
     (dataSem_state_stack_max s)) /\
   q = SOME wordSem_NotEnoughSpace`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:8061-8070: HOL4 computes this
   statement *)
let word_exp_rw = prove
 (`((!(w3:'a word) (s:('a,'c,'ffi)wordSem_state). wordSem_word_exp s
  (word_Const w3) = SOME (word_Word w3)) /\ (!(v8:num)
  (s:('a,'c,'ffi)wordSem_state). wordSem_word_exp s (word_Var v8) =
  wordSem_get_var v8 s) /\ (!(s:('a,'c,'ffi)wordSem_state) (name:store_name).
  wordSem_word_exp s (word_Lookup name) = wordSem_get_store name s)
  /\ (!(s:('a,'c,'ffi)wordSem_state) (addr':'a word_exp). wordSem_word_exp s
  (word_Load addr') = (match wordSem_word_exp s addr' with NONE -> NONE |
  SOME v1 -> (match v1 with word_Word w3 -> wordSem_mem_load w3 s | word_Loc
  v6 v71 -> NONE))) /\ (!(wexps:('a word_exp) list)
  (s:('a,'c,'ffi)wordSem_state) (op:asm_binop). wordSem_word_exp s (word_Op
  op wexps) = (match the_words (MAP (\(a:'a word_exp). wordSem_word_exp s a)
  wexps) with NONE -> NONE | SOME ws1 -> OPTION_MAP word_Word (word_word_op
  op ws1))) /\ (!(wexp1:'a word_exp) (wexp:'a word_exp) (sh:ast_shift)
  (s:('a,'c,'ffi)wordSem_state). wordSem_word_exp s (word_Shift sh wexp
  wexp1) = (match (wordSem_word_exp s wexp,wordSem_word_exp s wexp1) with
  (v2,v31) -> (match v2 with NONE -> NONE | SOME v5 -> (match v5 with
  word_Word w3 -> (match v31 with NONE -> NONE | SOME v13 -> (match v13 with
  word_Word w1 -> OPTION_MAP word_Word (word_sh sh w3 (w2n w1)) | word_Loc
  v18 v19 -> NONE)) | word_Loc v10 v11 -> NONE))))) /\ (!(op:asm_binop)
  (ws1:('a word) list). word_word_op op ws1 = (match (op,ws1) with (v21,ws1)
  -> (match v21 with asm_Add -> SOME (ITLIST (+) ws1 (n2w 0)) | asm_Sub ->
  (match ws1 with [] -> NONE | (CONS w1 v7) -> (match v7 with [] -> NONE |
  (CONS w2 v111) -> (match v111 with [] -> SOME (w1 - w2) | (CONS v14 v15) ->
  NONE))) | asm_And -> SOME (ITLIST (&&) ws1 (word_1comp (n2w 0))) | asm_Or
  -> SOME (ITLIST (||) ws1 (n2w 0)) | asm_Xor -> SOME (ITLIST (??) ws1 (n2w
  0))))) /\ (!(sh:ast_shift) (w3:'a word) (n:num). word_sh sh w3 n = (if ~(n
  = 0) /\ n >= dimindex (:'a) then NONE else (match sh with Lsl -> SOME (w3
  << n) | Lsr -> SOME (w3 >>> n) | Asr -> SOME (w3 >> n) | Ror -> SOME (w3
  #>> n)))) /\ (!(v8:num) (s:('a,'c,'ffi)wordSem_state). wordSem_get_var v8 s
  = sptree_lookup v8 (wordSem_state_locals s)) /\ ((!(n:num)
  (s:('a,'c,'ffi)wordSem_state). wordSem_get_var_imm (asm_Reg n) s =
  wordSem_get_var n s) /\ (!(w3:'a word) (s:('a,'c,'ffi)wordSem_state).
  wordSem_get_var_imm (asm_Imm w3) s = SOME (word_Word w3))) /\ (the_words []
  = SOME [] /\ (!(w:('a word_loc) option) (ws:(('a word_loc) option) list).
  the_words (CONS w ws) = (match (w,the_words ws) with (v2,v3) -> (match v2
  with NONE -> NONE | SOME v5 -> (match v5 with word_Word x -> (match v3 with
  NONE -> NONE | SOME xs -> SOME (CONS x xs)) | word_Loc v10 v11 -> NONE)))))
  /\ (!(v4:store_name) (s:('a,'c,'ffi)wordSem_state). wordSem_get_store v4 s
  = FLOOKUP (wordSem_state_store s) v4) /\ (!(k2:num) (v:'a) (t:'a spt)
  (k1:num). sptree_lookup k1 (sptree_insert k2 v t) = (if k1 = k2 then SOME v
  else sptree_lookup k1 t))`,
  CHEAT_TAC);;

(* get_var_set_var_thm *)
let data_to_word_gcProof_get_var_set_var_thm = prove
 (`wordSem_get_var n (wordSem_set_var m x y) = if n = m then SOME x else
  wordSem_get_var n y`,
  CHEAT_TAC);;

let state_rel_cut_env_cut_env = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t NONE locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
    wordSem_cut_env (adjust_sets names) (wordSem_state_locals t) = SOME y
      ==>
    data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_locals_fupd (K
      x) s) (wordSem_state_locals_fupd (K y) t) NONE locs`,
  CHEAT_TAC);;

let domain_adjust_set_EVEN = prove
 (`k IN sptree_domain (adjust_set s) ==> EVEN k`,
  CHEAT_TAC);;

let cut_env_adjust_sets_insert_ODD = prove
 (`ODD n ==>
   wordSem_cut_env (adjust_sets names) (sptree_insert n w t) =
   wordSem_cut_env (adjust_sets names) t`,
  CHEAT_TAC);;

let cut_envs_adjust_sets_insert_ODD = prove
 (`ODD n ==>
   cut_envs (adjust_sets names) (sptree_insert n w t) =
   cut_envs (adjust_sets names) t`,
  CHEAT_TAC);;

let cut_names_insert_1_insert_1 = prove
 (`cut_names (sptree_insert 1 one (adjust_set names)) (sptree_insert 1 w t) =
   match cut_names (adjust_set names) (t:'a spt) with NONE -> NONE
   | SOME e -> SOME (sptree_insert 1 w e)`,
  CHEAT_TAC);;

let alloc_store = prove
 (`wordSem_alloc k names t = (NONE,s1) /\ wordSem_state_gc_fun
   t = word_gc_fun c /\
   FLOOKUP (wordSem_state_store t) CurrHeap = SOME (word_Word cu) /\
   FLOOKUP (wordSem_state_store t) TriggerGC = SOME (word_Word end) /\
   FLOOKUP (wordSem_state_store t) NextFree = SOME (word_Word next') /\
   FLOOKUP (wordSem_state_store t) HeapLength = SOME (word_Word
     heap_length1) ==>
   (?end next' heap_length1 cu.
     FLOOKUP (wordSem_state_store s1) CurrHeap = SOME (word_Word cu) /\
     FLOOKUP (wordSem_state_store s1) TriggerGC = SOME (word_Word end) /\
     FLOOKUP (wordSem_state_store s1) NextFree = SOME (word_Word next') /\
     FLOOKUP (wordSem_state_store s1) HeapLength = SOME (word_Word
       heap_length1))`,
  CHEAT_TAC);;

(* [local] *)
let alloc_with_locals_1_3 = prove
 (`wordSem_alloc k (adjust_sets names) (wordSem_state_locals_fupd (K
  (sptree_insert 1 w1 (sptree_insert 3 w2 (wordSem_state_locals t)))) t) =
   wordSem_alloc k (adjust_sets names) t`,
  CHEAT_TAC);;

let cut_names_imp_wf = prove
 (`cut_names s t = SOME x ==> sptree_wf x`,
  CHEAT_TAC);;

let cut_env_insert_1 = prove
 (`wordSem_cut_env (FST (adjust_sets names),sptree_insert 1 one (SND
  (adjust_sets names))) (sptree_insert 1 w t) =
   match wordSem_cut_env (adjust_sets names) t with NONE -> NONE | SOME v
     -> SOME (sptree_insert 1 w v)`,
  CHEAT_TAC);;

let AllocVar_thm_gen = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
    wordSem_get_var 1 t = SOME (word_Word w) /\
    wordSem_evaluate (AllocVar c (limit:num) names,t) = (q,r) /\
    limit < dimword (:'a) DIV 8 ==>
    (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi r =
      dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
      (dataSem_state_stack_max s) /\
          (~(data_to_word_config_gc_kind c = data_to_word_None) /\ w2n w DIV
            4 < limit /\ no_thunks_in_refs (dataSem_state_refs s) ==>
             (!roots2 dups n2 r2 s2.
               PERM roots2 (APPEND (APPEND (APPEND dups (sptree_toList x))
                 (FLAT (MAP extract_stack (dataSem_state_stack s))))
                            [the_global (dataSem_state_global s)]) /\
               set_of_list dups SUBSET set_of_list (APPEND (APPEND
                 (sptree_toList x) (FLAT (MAP extract_stack
                 (dataSem_state_stack s))))
                              [the_global (dataSem_state_global s)]) /\
               size_of (dataSem_state_limits s) roots2 (dataSem_state_refs
                 s) LN = (n2,r2,s2) ==> limits_heap_limit (dataSem_state_limits
               s) < n2 + (w2n w DIV 4 + 1)))) /\
    (~(q = SOME wordSem_NotEnoughSpace) ==>
      w2n w DIV 4 < limit /\
      data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K
        (w2n w DIV 4 + 1)) (dataSem_state_locals_fupd (K x) s)) r NONE locs /\
      FLOOKUP (wordSem_state_store r) (Temp (n2w 29)) = FLOOKUP
        (wordSem_state_store t) (Temp (n2w 29)) /\ wordSem_state_code
      r = wordSem_state_code t /\ wordSem_state_code_buffer
      r = wordSem_state_code_buffer t /\ wordSem_state_data_buffer
      r = wordSem_state_data_buffer t /\ wordSem_state_compile_oracle
      r = wordSem_state_compile_oracle t /\
      q = NONE)`,
  CHEAT_TAC);;

let AllocVar_thm = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
    dataSem_cut_env names (dataSem_state_locals s) = SOME x /\
    wordSem_get_var 1 t = SOME (word_Word w) /\
    wordSem_evaluate (AllocVar c (limit:num) names,t) = (q,r) /\
    limit < dimword (:'a) DIV 8 ==>
    (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi r =
      dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
      (dataSem_state_stack_max s) /\
          (~(data_to_word_config_gc_kind c = data_to_word_None) /\ w2n w DIV
            4 < limit /\ no_thunks_in_refs (dataSem_state_refs s) ==>
            limits_heap_limit (dataSem_state_limits
           s) < size_of_heap (cut_locals names s) + w2n w DIV 4 + 1)) /\
    (~(q = SOME wordSem_NotEnoughSpace) ==>
      w2n w DIV 4 < limit /\
      data_to_word_gcProof_state_rel c l1 l2 (dataSem_state_space_fupd (K
        (w2n w DIV 4 + 1)) (dataSem_state_locals_fupd (K x) s)) r NONE locs /\
      FLOOKUP (wordSem_state_store r) (Temp (n2w 29)) = FLOOKUP
        (wordSem_state_store t) (Temp (n2w 29)) /\ wordSem_state_code
      r = wordSem_state_code t /\ wordSem_state_code_buffer
      r = wordSem_state_code_buffer t /\ wordSem_state_data_buffer
      r = wordSem_state_data_buffer t /\ wordSem_state_compile_oracle
      r = wordSem_state_compile_oracle t /\
      q = NONE)`,
  CHEAT_TAC);;


let AllocVar_thm_nary = prove
 (`!c l1 l2 s (t:('a,'c,'ffi)wordSem_state) locs args x' xa vals i limit' q r.
     data_to_word_gcProof_state_rel c l1 l2 s t NONE locs /\
     dataSem_cut_env (list_insert args x') (dataSem_state_locals s) = SOME
       xa /\
     dataSem_get_vars args (dataSem_state_locals s) = SOME vals /\
     wordSem_get_var 1 t = SOME (word_Word (n2w (4 * i))) /\
     4 * i < dimword (:'a) /\
     wordSem_evaluate (AllocVar c limit' (list_insert args x'),t) = (q,r) /\
     limit' < dimword (:'a) DIV 8 ==>
     (q = SOME wordSem_NotEnoughSpace ==> wordSem_state_ffi
        r = dataSem_state_ffi s /\ option_le (wordSem_state_stack_max r)
          (dataSem_state_stack_max s) /\
        (~(data_to_word_config_gc_kind c = data_to_word_None) /\ i < limit'
          /\ no_thunks_in_refs (dataSem_state_refs s) ==> limits_heap_limit
          (dataSem_state_limits
           s) <
             size_of_heap_args vals (cut_locals x' s) + (i + 1))) /\
     (~(q = SOME wordSem_NotEnoughSpace) ==>
        i < limit' /\
        data_to_word_gcProof_state_rel c l1 l2
          (dataSem_state_space_fupd (K (i + 1)) (dataSem_state_locals_fupd
            (K xa) s)) r NONE locs /\
        FLOOKUP (wordSem_state_store r) (Temp (n2w 29)) = FLOOKUP
          (wordSem_state_store t) (Temp (n2w 29)) /\ wordSem_state_code
        r = wordSem_state_code t /\ wordSem_state_code_buffer r =
          wordSem_state_code_buffer t /\ wordSem_state_data_buffer
        r = wordSem_state_data_buffer t /\ wordSem_state_compile_oracle r =
          wordSem_state_compile_oracle t /\
        q = NONE)`,
  CHEAT_TAC);;

let state_rel_with_clock_0 = prove
 (`data_to_word_gcProof_state_rel c r1 r2 s t x locs ==>
    data_to_word_gcProof_state_rel c r1 r2 (dataSem_state_space_fupd (K 0)
      s) t x locs`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let word_heap_non_empty_limit = prove
 (cake_as_vars (fun () ->
    `~(limit = 0) ==>
           word_heap other (heap_expand limit) c =
           SEP_EXISTS (\w1. set_sep_one (other,w1) *
             word_heap (other + bytes_in_word) (heap_expand (limit - 1))
               c)`),
  CHEAT_TAC);;

let small_int_0 = prove
 (`good_dimindex (:'a) ==> small_int (:'a) (&0)`,
  CHEAT_TAC);;

let state_rel_imp_clock = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s t NONE locs ==>
  dataSem_state_clock s = wordSem_state_clock t`,
  CHEAT_TAC);;

let get_vars_SOME_IFF_data = prove
 (`(dataSem_get_vars [] t = SOME [] <=> T) /\
    (dataSem_get_vars (CONS x xs) t = SOME (CONS y ys) <=>
     dataSem_get_var x t = SOME y /\
     dataSem_get_vars xs t = SOME ys)`,
  CHEAT_TAC);;

let get_vars_SOME_IFF_data_eq = prove
 (`((dataSem_get_vars [] t = SOME z) <=> (z = [])) /\
    (dataSem_get_vars (CONS x xs) t = SOME z <=>
    (?y ys. z = CONS y ys /\ dataSem_get_var x t = SOME y /\
           dataSem_get_vars xs t = SOME ys))`,
  CHEAT_TAC);;

let get_vars_SOME_IFF = prove
 (`(wordSem_get_vars [] t = SOME [] <=> T) /\
    (wordSem_get_vars (CONS x xs) t = SOME (CONS y ys) <=>
     wordSem_get_var x t = SOME y /\
     wordSem_get_vars xs t = SOME ys)`,
  CHEAT_TAC);;

let get_vars_SOME_IFF_eq = prove
 (`((wordSem_get_vars [] t = SOME z) <=> (z = [])) /\
    (wordSem_get_vars (CONS x xs) t = SOME z <=>
    (?y ys. z = CONS y ys /\ wordSem_get_var x t = SOME y /\
           wordSem_get_vars xs t = SOME ys))`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let memory_rel_get_vars_IMP_lemma = prove
 (cake_as_vars (fun () ->
    `memory_rel c be ts refs sp st m dm
       (APPEND (join_env ll
          (toAList (inter (wordSem_state_locals t) (adjust_set ll))))
            envs) /\
      dataSem_get_vars n ll = SOME x /\
      wordSem_get_vars (MAP adjust_var n) (t:('a,'c,'ffi)wordSem_state) =
        SOME w ==>
      memory_rel c be ts refs sp st m dm
        (APPEND (APPEND (ZIP x w)
         (join_env ll
           (toAList (inter (wordSem_state_locals t) (adjust_set ll)))))
             envs)`),
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let memory_rel_get_vars_IMP = prove
 (cake_as_vars (fun () ->
    `memory_rel c be ts (dataSem_state_refs s) sp st m dm
       (APPEND (join_env (dataSem_state_locals s)
          (toAList (inter (wordSem_state_locals t) (adjust_set
            (dataSem_state_locals s))))) envs) /\
      dataSem_get_vars n (dataSem_state_locals
        ((s:('c,'ffi)dataSem_state))) = SOME x /\
      wordSem_get_vars (MAP adjust_var n) (t:('a,'c,'ffi)wordSem_state) =
        SOME w ==>
      memory_rel c be ts (dataSem_state_refs s) sp st m dm
        (APPEND (APPEND (ZIP x w)
         (join_env (dataSem_state_locals s)
           (toAList (inter (wordSem_state_locals t) (adjust_set
             (dataSem_state_locals s)))))) envs)`),
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:8671-8674: HOL4 computes this
   statement *)
let memory_rel_get_var_IMP = prove
 (`!(u:num) (ts:num) (t:('a,'c,'ffi)wordSem_state) (st:(store_name,'a
  word_loc)fmap) (sp:num) (s:('c,'ffi)dataSem_state) (m:'a word->'a word_loc)
  (envs':(dataSem_v#'a word_loc) list) (dm:'a word->bool)
  (c:data_to_word_config) (be':bool) (y:dataSem_v) (y':'a word_loc).
  memory_rel c be' ts (dataSem_state_refs s) sp st m dm (APPEND (join_env
  (dataSem_state_locals s) (toAList (inter (wordSem_state_locals t)
  (adjust_set (dataSem_state_locals s))))) envs') /\ dataSem_get_var u
  (dataSem_state_locals s) = SOME y /\ wordSem_get_var (adjust_var u) t =
  SOME y' ==> memory_rel c be' ts (dataSem_state_refs s) sp st m dm (CONS
  (y,y') (APPEND (join_env (dataSem_state_locals s) (toAList (inter
  (wordSem_state_locals t) (adjust_set (dataSem_state_locals s))))) envs'))`,
  CHEAT_TAC);;

let lookup_RefByte_location = prove
 (`data_to_word_gcProof_state_rel c l1 l2 x t NONE locs ==>
    sptree_lookup RefByte_location (wordSem_state_code t) = SOME
      (4,RefByte_code c) /\
    sptree_lookup RefArray_location (wordSem_state_code t) = SOME
      (3,RefArray_code c) /\
    sptree_lookup FromList_location (wordSem_state_code t) = SOME
      (4,FromList_code c) /\
    sptree_lookup Replicate_location (wordSem_state_code t) = SOME
      (5,Replicate_code) /\
    sptree_lookup AnyArith_location (wordSem_state_code t) = SOME
      (4,AnyArith_code c) /\
    sptree_lookup Add_location (wordSem_state_code t) = SOME (3,Add_code) /\
    sptree_lookup Sub_location (wordSem_state_code t) = SOME (3,Sub_code) /\
    sptree_lookup Mul_location (wordSem_state_code t) = SOME (3,Mul_code) /\
    sptree_lookup Div_location (wordSem_state_code t) = SOME (3,Div_code) /\
    sptree_lookup Mod_location (wordSem_state_code t) = SOME (3,Mod_code)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let memory_rel_insert = prove
 (cake_as_vars (fun () ->
    `memory_rel c be ts refs sp st m dm
       (APPEND (APPEND [(x,w)] (join_env d (toAList (inter l (adjust_set
         d))))) xs) ==>
      memory_rel c be ts refs sp st m dm
       (APPEND (join_env (sptree_insert dest x d)
          (toAList
             (inter (sptree_insert (adjust_var dest) w l)
                (adjust_set (sptree_insert dest x d))))) xs)`),
  CHEAT_TAC);;

let state_rel_IMP_Number_arg = prove
 (`data_to_word_gcProof_state_rel c l1 l2 (dataSem_call_env xs ss s)
  (wordSem_call_env ys ss t) NONE locs /\
    n < dimword (:'a) DIV 16 /\ LENGTH ys = LENGTH xs + 1 ==>
    data_to_word_gcProof_state_rel c l1 l2
      (dataSem_call_env (APPEND xs [dataSem_Number (&n)]) ss s)
      (wordSem_call_env (APPEND ys [word_Word (n2w (4 * n):'a word)]) ss
        t) NONE locs`,
  CHEAT_TAC);;

let state_rel_cut_IMP = prove
 (`data_to_word_gcProof_state_rel c l1 l2 s (t:('a,'c,'ffi)wordSem_state) NONE
  locs /\
   dataSem_cut_state_opt names_opt s = SOME x ==>
   data_to_word_gcProof_state_rel c l1 l2 x t NONE locs`,
  CHEAT_TAC);;

let get_vars_1_IMP = prove
 (`wordSem_get_vars [x1] s = SOME [v1] ==>
   wordSem_get_var x1 s = SOME v1`,
  CHEAT_TAC);;

let get_vars_2_IMP = prove
 (`(wordSem_get_vars [x1; x2] s = SOME [v1; v2]) ==>
    wordSem_get_var x1 s = SOME v1 /\
    wordSem_get_var x2 s = SOME v2`,
  CHEAT_TAC);;

let get_vars_3_IMP = prove
 (`(wordSem_get_vars [x1; x2; x3] s = SOME [v1; v2; v3]) ==>
    wordSem_get_var x1 s = SOME v1 /\
    wordSem_get_var x2 s = SOME v2 /\
    wordSem_get_var x3 s = SOME v3`,
  CHEAT_TAC);;

let inter_insert_ODD_adjust_set = prove
 (`!k. ODD k ==>
      inter (sptree_insert (adjust_var dest) w (sptree_insert k v s))
        (adjust_set t) =
      inter (sptree_insert (adjust_var dest) w s) (adjust_set t)`,
  CHEAT_TAC);;

let inter_insert_ODD_adjust_set_alt = prove
 (`!k. ODD k ==>
      inter (sptree_insert k v s) (adjust_set t) =
      inter s (adjust_set t)`,
  CHEAT_TAC);;

let inter_delete_ODD_adjust_set_alt = prove
 (`!k. ODD k ==>
      inter (sptree_delete k s) (adjust_set t) =
      inter s (adjust_set t)`,
  CHEAT_TAC);;

let get_vars_termdep = prove
 (`!xs. wordSem_get_vars xs (wordSem_state_termdep_fupd (K
  (wordSem_state_termdep t - 1)) t) = wordSem_get_vars xs t`,
  CHEAT_TAC);;
add_simp get_vars_termdep;;

let join_env_locals_def = new_definition
  `join_env_locals sl tl =
     join_env sl (toAList (inter tl (adjust_set sl)))`;;

let join_env_locals_insert_odd = prove
 (`ODD n ==> join_env_locals sl (sptree_insert n v ls) = join_env_locals sl
  ls`,
  CHEAT_TAC);;
add_simp join_env_locals_insert_odd;;

let join_env_locals_insert_dest_odd = prove
 (`ODD n ==> join_env_locals sl (sptree_insert (adjust_var dest) w
  (sptree_insert n v ls)) = join_env_locals sl (sptree_insert (adjust_var
  dest) w ls)`,
  CHEAT_TAC);;
add_simp join_env_locals_insert_dest_odd;;

let MustTerminate_limit_NOT_0 = prove
 (`~(MustTerminate_limit (:'a) = 0)`,
  CHEAT_TAC);;
add_simp MustTerminate_limit_NOT_0;;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let memory_rel_Temp = prove
 (cake_as_vars (fun () ->
    `memory_rel c be ts refs sp (st |+ (Temp i,w)) m dm vars <=>
      memory_rel c be ts refs sp st m dm vars`),
  CHEAT_TAC);;
add_simp memory_rel_Temp;;

let adjust_var_not_15 = prove
 (`~(adjust_var a2 = 15)`,
  CHEAT_TAC);;
add_simp adjust_var_not_15;;

let get_vars_sing = prove
 (`wordSem_get_vars [n] t = SOME x <=> (?x1. wordSem_get_vars [n] t = SOME
  [x1] /\ x = [x1])`,
  CHEAT_TAC);;

(* HOL4 data_to_word_gcProofScript.sml:8846-8850: HOL4 computes this
   statement *)
(* word_ml_inv_get_var_IMP[allow_rebind] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let data_to_word_gcProof_word_ml_inv_get_var_IMP = prove
 (cake_as_vars (fun () ->
    `!(x1:dataSem_v) (ts:num) (t:('a,'d,'e)wordSem_state) (sp1:num) (sp:num)
  (s:('b,'c)dataSem_state) (refs:(dataSem_v bvlSem_ref) spt) (n1:num)
  (limit':num) (heap:(('a word_loc,data_to_word_memoryProof_tag#('a word_loc)
  list)heap_element) list) (gens:gen_state) (envs':(dataSem_v#'a word_loc)
  list) (c:data_to_word_config) (be':bool) (a:num) (x1':'a word_loc).
  word_ml_inv (heap,be',a,sp,sp1,gens) limit' ts c refs (APPEND (join_env
  (dataSem_state_locals s) (toAList (inter (wordSem_state_locals t)
  (adjust_set (dataSem_state_locals s))))) envs') /\ dataSem_get_var n1
  (dataSem_state_locals s) = SOME x1 /\ wordSem_get_var (adjust_var n1) t =
  SOME x1' ==> word_ml_inv (heap,be',a,sp,sp1,gens) limit' ts c refs (CONS
  (x1,x1') (APPEND (join_env (dataSem_state_locals s) (toAList (inter
  (wordSem_state_locals t) (adjust_set (dataSem_state_locals s))))) envs'))`),
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["ABS";
   "conf";
   "db";
   "stack_alloc";
   "unit"];;

(* and the interface *)
let _ = unhide_overloads ();;
