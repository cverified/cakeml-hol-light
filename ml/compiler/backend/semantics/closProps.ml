(* ======================================================== *)
(*  closProps: ported from HOL4's
    compiler/backend/semantics/closPropsScript.sml
    A proof theory, with 35 definitions and 200 theorems.  Needed by
    14 files of the port.  *)
(* ======================================================== *)

(*
  Properties about closLang and its semantics
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "lib/indexedLists.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "closProps"
  ["backendProps"; "closLang"; "closSem"];;

let _ = do_list hide_constant ["comp"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code";
   "compile","backend_compile";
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
   "compile","compiler_compile";
   "compile","crep_to_loop_compile";
   "compile","data_live_compile";
   "compile","data_space_compile";
   "compile","data_to_word_compile";
   "compile","flat_to_clos_compile";
   "compile","lab_to_target_compile";
   "compile","loop_to_word_compile";
   "compile","pan_globals_compile";
   "compile","pan_simp_compile";
   "compile","pan_structs_compile";
   "compile","pan_to_crep_compile";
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

(* with_same_clock *)
let closProps_with_same_clock = prove
 (`closSem_state_clock_fupd (K (closSem_state_clock s))
      (s:('c,'ffi)closSem_state) = s`,
  CHEAT_TAC);;
add_simp closProps_with_same_clock;;

(* dec_clock_code *)
let closProps_dec_clock_code = prove
 (`closSem_state_code
      (closSem_dec_clock x y) = closSem_state_code y`,
  CHEAT_TAC);;

(* dec_clock_ffi *)
let closProps_dec_clock_ffi = prove
 (`closSem_state_ffi
      (closSem_dec_clock x y) = closSem_state_ffi y`,
  CHEAT_TAC);;

let dec_clock_compile_oracle = prove
 (`closSem_state_compile_oracle
      (closSem_dec_clock n s) = closSem_state_compile_oracle s`,
  CHEAT_TAC);;
add_simp dec_clock_compile_oracle;;

let dec_clock_compile = prove
 (`closSem_state_compile
      (closSem_dec_clock n s) = closSem_state_compile s`,
  CHEAT_TAC);;
add_simp dec_clock_compile;;

let list_to_v_EVERY_APPEND = prove
 (`!(x:closSem_v) y xs ys.
     closSem_v_to_list x = SOME xs /\
     closSem_v_to_list y = SOME ys /\
     (!t l. P (closSem_Block t l) <=> ALL P l) /\
     P x /\ P y ==>
       P (closSem_list_to_v (APPEND xs ys))`,
  CHEAT_TAC);;

(* [local] *)
let forall_sum = prove
 (`(!x. P x) <=> (!a. P (INL a)) /\ (!b. P (INR b))`,
  CHEAT_TAC);;

let evaluate_better_ind = prove
 (`(!xs s1.
     (!ys s2. closSem_state_clock s2 <= closSem_state_clock s1
       /\ (closSem_state_clock s2 = closSem_state_clock s1 ==>
       closSem_exp3_alt_size ys < closSem_exp3_alt_size xs) ==> P1 ys s2) ==>
     (!args s2. closSem_state_clock s2 <= closSem_state_clock s1
       /\ (closSem_state_clock s2 = closSem_state_clock s1 ==> LENGTH args <
       closSem_exp3_alt_size xs) ==> P2 args s2) ==>
     P1 xs s1) /\
   (!args s1.
     (!ys s2. closSem_state_clock s2 <= closSem_state_clock s1
       /\ (closSem_state_clock s2 = closSem_state_clock s1 ==>
       closSem_exp3_alt_size ys < LENGTH args) ==> P1 ys s2) ==>
     (!args' s2. closSem_state_clock s2 <= closSem_state_clock s1
       /\ (closSem_state_clock s2 = closSem_state_clock s1 ==> LENGTH args' <
       LENGTH args) ==> P2 args' s2) ==>
     P2 args s1) ==>
   (!(xs:clos_exp list) (s1:('c,'ffi)closSem_state). P1 xs s1) /\
   (!(args:closSem_v list) (s1:('c,'ffi)closSem_state). P2 args s1)`,
  CHEAT_TAC);;

let closProps_ref_rel_def = new_definition
  `closProps_ref_rel R x2 x3 =
     match (x2,x3) with
       (closSem_ValueArray vs,closSem_ValueArray ws) -> ALL2 R vs ws
     | (closSem_ByteArray as,closSem_ByteArray bs) -> as = bs
     | (closSem_Thunk ma a,closSem_Thunk mb b) -> ma = mb /\ R a b
     | (_,_) -> F`;;
add_simp closProps_ref_rel_def;;

let ref_rel_simp = prove
 (`(closProps_ref_rel R (closSem_ValueArray vs) y <=> (?ws. y =
  closSem_ValueArray ws /\ ALL2 R vs ws)) /\
   (closProps_ref_rel R (closSem_ByteArray bs) y <=> y = closSem_ByteArray
     bs) /\
   (closProps_ref_rel R (closSem_Thunk m a) y <=> (?b. y = closSem_Thunk m
     b /\ R a b))`,
  CHEAT_TAC);;
add_simp ref_rel_simp;;

let code_locs_def,code_locs_ind = assume_definition_rec
  "termination (CHEAT_TAC)"
  `(code_locs [] = []) /\
   (code_locs (CONS x (CONS y xs)) =
         let c1 = code_locs [x] in
         let c2 = code_locs (CONS y xs) in APPEND c1 c2) /\
   (code_locs [clos_Var _ v] = []) /\
   (code_locs [clos_If _ x1 x2 x3] =
         let c1 = code_locs [x1] in
         let c2 = code_locs [x2] in
         let c3 = code_locs [x3] in APPEND (APPEND c1 c2) c3) /\
   (code_locs [clos_Let _ xs x2] =
         let c1 = code_locs xs in
         let c2 = code_locs [x2] in APPEND c1 c2) /\
   (code_locs [clos_Raise _ x1] =
         code_locs [x1]) /\
   (code_locs [clos_Tick _ x1] =
         code_locs [x1]) /\
   (code_locs [clos_Op _ op xs] =
         code_locs xs) /\
   (code_locs [clos_App _ loc_opt x1 xs] =
         let c1 = code_locs [x1] in
         let c2 = code_locs xs in APPEND c1 c2) /\
   (code_locs [clos_Fn _ loc_opt vs num_args x1] =
         let loc = (match loc_opt with NONE -> 0 | SOME n -> n) in
         let c1 = code_locs [x1] in APPEND c1 [loc]) /\
   (code_locs [clos_Letrec _ loc_opt vs fns x1] =
         let loc = (match loc_opt with NONE -> 0 | SOME n -> n) in
         let c1 = code_locs (MAP SND fns) in
         let c2 = code_locs [x1] in APPEND (APPEND c1 (list_of_seq (\n.
             loc + 2 * n) (LENGTH fns))) c2) /\
   (code_locs [clos_Handle _ x1 x2] =
         let c1 = code_locs [x1] in
         let c2 = code_locs [x2] in APPEND c1 c2) /\
   (code_locs [clos_Call _ ticks dest xs] =
         code_locs xs)`;;

let code_locs_cons = prove
 (`!x xs. code_locs (CONS x xs) = APPEND (code_locs [x]) (code_locs xs)`,
  CHEAT_TAC);;

let code_locs_append = prove
 (`!l1 l2. code_locs (APPEND l1 l2) = APPEND (code_locs l1) (code_locs l2)`,
  CHEAT_TAC);;

let code_locs_map = prove
 (`!xs f. code_locs (MAP f xs) = FLAT (MAP (\x. code_locs [f x]) xs)`,
  CHEAT_TAC);;

let BIGUNION_MAP_code_locs_SND_SND = prove
 (`UNIONS (set_of_list (MAP (set_of_list o code_locs o (\x. [SND (SND x)]))
  xs)) =
    set_of_list (code_locs (MAP (SND o SND) xs))`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE (list_size clos_exp_size o SND)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 closPropsScript.sml:229-232: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let contains_App_SOME_def,contains_App_SOME_ind = define_guess_cheat
  `contains_App_SOME max_app x2 =
     match x2 with
       [] -> F
     | CONS x (CONS y xs) ->
        contains_App_SOME max_app [x] \/
        contains_App_SOME max_app (CONS y xs)
     | [clos_Var _ v] -> F
     | [clos_If _ x1 x2 x3] ->
        contains_App_SOME max_app [x1] \/
        contains_App_SOME max_app [x2] \/
        contains_App_SOME max_app [x3]
     | [clos_Let _ xs x2] ->
        contains_App_SOME max_app [x2] \/
        contains_App_SOME max_app xs
     | [clos_Raise _ x1] ->
        contains_App_SOME max_app [x1]
     | [clos_Tick _ x1] ->
        contains_App_SOME max_app [x1]
     | [clos_Op _ (clos_ThunkOp ForceThunk) xs] ->
        max_app < 1 \/
        contains_App_SOME max_app xs
     | [clos_Op _ op xs] ->
        contains_App_SOME max_app xs
     | [clos_App _ loc_opt x1 x2] ->
        IS_SOME loc_opt \/ max_app < LENGTH x2 \/
        contains_App_SOME max_app [x1] \/
        contains_App_SOME max_app x2
     | [clos_Fn _ loc vs num_args x1] ->
        contains_App_SOME max_app [x1]
     | [clos_Letrec _ loc vs fns x1] ->
        contains_App_SOME max_app (MAP SND fns) \/
        contains_App_SOME max_app [x1]
     | [clos_Handle _ x1 x2] ->
        contains_App_SOME max_app [x1] \/
        contains_App_SOME max_app [x2]
     | [clos_Call _ ticks dest xs] ->
        contains_App_SOME max_app xs`;;

let contains_App_SOME_EXISTS = prove
 (`!ls max_app. contains_App_SOME max_app ls <=> EX (\x. contains_App_SOME
  max_app [x]) ls`,
  CHEAT_TAC);;

(* the clauses in three quotations: fns is ((num # exp) list) and (_#_)list;
   x2 is exp, (exp list) and (_)list; xs is (exp list) and (_)list, which one
   quotation cannot typecheck *)
let every_Fn_SOME_def,every_Fn_SOME_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(every_Fn_SOME [] <=> T) /\
    (every_Fn_SOME (CONS x (CONS y xs)) <=>
         every_Fn_SOME [x] /\
         every_Fn_SOME (CONS y xs)) /\
    (every_Fn_SOME [clos_Var _ v] <=> T) /\
    (every_Fn_SOME [clos_If _ x1 x2 x3] <=>
         every_Fn_SOME [x1] /\
         every_Fn_SOME [x2] /\
         every_Fn_SOME [x3]) /\
    (every_Fn_SOME [clos_Let _ xs x2] <=>
         every_Fn_SOME [x2] /\
         every_Fn_SOME xs) /\
    (every_Fn_SOME [clos_Raise _ x1] <=>
         every_Fn_SOME [x1]) /\
    (every_Fn_SOME [clos_Tick _ x1] <=>
         every_Fn_SOME [x1]) /\
    (every_Fn_SOME [clos_Op _ op xs] <=>
         every_Fn_SOME xs)`;
   `(every_Fn_SOME [clos_App _ loc_opt x1 x2] <=>
         every_Fn_SOME [x1] /\
         every_Fn_SOME x2) /\
    (every_Fn_SOME [clos_Fn _ loc_opt vs num_args x1] <=>
         IS_SOME loc_opt /\
         every_Fn_SOME [x1]) /\
    (every_Fn_SOME [clos_Letrec _ loc_opt vs fns x1] <=>
         IS_SOME loc_opt /\
         every_Fn_SOME (MAP SND fns) /\
         every_Fn_SOME [x1])`;
   `(every_Fn_SOME [clos_Handle _ x1 x2] <=>
         every_Fn_SOME [x1] /\
         every_Fn_SOME [x2]) /\
    (every_Fn_SOME [clos_Call _ ticks dest xs] <=>
         every_Fn_SOME xs)`];;
add_simp every_Fn_SOME_def;;

let every_Fn_SOME_EVERY = prove
 (`!ls. every_Fn_SOME ls <=> ALL (\x. every_Fn_SOME [x]) ls`,
  CHEAT_TAC);;

let every_Fn_SOME_APPEND = prove
 (`every_Fn_SOME (APPEND l1 l2) <=> every_Fn_SOME l1 /\ every_Fn_SOME l2`,
  CHEAT_TAC);;
add_simp every_Fn_SOME_APPEND;;

(* the clauses in three quotations: fns is ((num # exp) list) and (_#_)list;
   x2 is exp, (exp list) and (_)list; xs is (exp list) and (_)list, which one
   quotation cannot typecheck *)
let every_Fn_vs_NONE_def,every_Fn_vs_NONE_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(every_Fn_vs_NONE [] <=> T) /\
    (every_Fn_vs_NONE (CONS x (CONS y xs)) <=>
         every_Fn_vs_NONE [x] /\
         every_Fn_vs_NONE (CONS y xs)) /\
    (every_Fn_vs_NONE [clos_Var _ v] <=> T) /\
    (every_Fn_vs_NONE [clos_If _ x1 x2 x3] <=>
         every_Fn_vs_NONE [x1] /\
         every_Fn_vs_NONE [x2] /\
         every_Fn_vs_NONE [x3]) /\
    (every_Fn_vs_NONE [clos_Let _ xs x2] <=>
         every_Fn_vs_NONE [x2] /\
         every_Fn_vs_NONE xs) /\
    (every_Fn_vs_NONE [clos_Raise _ x1] <=>
         every_Fn_vs_NONE [x1]) /\
    (every_Fn_vs_NONE [clos_Tick _ x1] <=>
         every_Fn_vs_NONE [x1]) /\
    (every_Fn_vs_NONE [clos_Op _ op xs] <=>
         every_Fn_vs_NONE xs)`;
   `(every_Fn_vs_NONE [clos_App _ loc_opt x1 x2] <=>
         every_Fn_vs_NONE [x1] /\
         every_Fn_vs_NONE x2) /\
    (every_Fn_vs_NONE [clos_Fn _ loc vs_opt num_args x1] <=>
         IS_NONE vs_opt /\
         every_Fn_vs_NONE [x1]) /\
    (every_Fn_vs_NONE [clos_Letrec _ loc vs_opt fns x1] <=>
         IS_NONE vs_opt /\
         every_Fn_vs_NONE (MAP SND fns) /\
         every_Fn_vs_NONE [x1])`;
   `(every_Fn_vs_NONE [clos_Handle _ x1 x2] <=>
         every_Fn_vs_NONE [x1] /\
         every_Fn_vs_NONE [x2]) /\
    (every_Fn_vs_NONE [clos_Call _ ticks dest xs] <=>
         every_Fn_vs_NONE xs)`];;
add_simp every_Fn_vs_NONE_def;;

let every_Fn_vs_NONE_EVERY = prove
 (`!ls. every_Fn_vs_NONE ls <=> ALL (\x. every_Fn_vs_NONE [x]) ls`,
  CHEAT_TAC);;

let IMP_every_Fn_vs_NONE_TAKE = prove
 (`every_Fn_vs_NONE ls ==> every_Fn_vs_NONE (TAKE n ls)`,
  CHEAT_TAC);;

let every_Fn_vs_NONE_APPEND = prove
 (`every_Fn_vs_NONE (APPEND l1 l2) <=> every_Fn_vs_NONE l1
  /\ every_Fn_vs_NONE l2`,
  CHEAT_TAC);;
add_simp every_Fn_vs_NONE_APPEND;;

(* the clauses in three quotations: fns is ((num # exp) list) and (_#_)list;
   x2 is exp, (exp list) and (_)list; xs is (exp list) and (_)list, which one
   quotation cannot typecheck *)
let every_Fn_vs_SOME_def,every_Fn_vs_SOME_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(every_Fn_vs_SOME [] <=> T) /\
    (every_Fn_vs_SOME (CONS x (CONS y xs)) <=>
         every_Fn_vs_SOME [x] /\
         every_Fn_vs_SOME (CONS y xs)) /\
    (every_Fn_vs_SOME [clos_Var _ v] <=> T) /\
    (every_Fn_vs_SOME [clos_If _ x1 x2 x3] <=>
         every_Fn_vs_SOME [x1] /\
         every_Fn_vs_SOME [x2] /\
         every_Fn_vs_SOME [x3]) /\
    (every_Fn_vs_SOME [clos_Let _ xs x2] <=>
         every_Fn_vs_SOME [x2] /\
         every_Fn_vs_SOME xs) /\
    (every_Fn_vs_SOME [clos_Raise _ x1] <=>
         every_Fn_vs_SOME [x1]) /\
    (every_Fn_vs_SOME [clos_Tick _ x1] <=>
         every_Fn_vs_SOME [x1]) /\
    (every_Fn_vs_SOME [clos_Op _ op xs] <=>
         every_Fn_vs_SOME xs)`;
   `(every_Fn_vs_SOME [clos_App _ loc_opt x1 x2] <=>
         every_Fn_vs_SOME [x1] /\
         every_Fn_vs_SOME x2) /\
    (every_Fn_vs_SOME [clos_Fn _ loc vs_opt num_args x1] <=>
         IS_SOME vs_opt /\
         every_Fn_vs_SOME [x1]) /\
    (every_Fn_vs_SOME [clos_Letrec _ loc vs_opt fns x1] <=>
         IS_SOME vs_opt /\
         every_Fn_vs_SOME (MAP SND fns) /\
         every_Fn_vs_SOME [x1])`;
   `(every_Fn_vs_SOME [clos_Handle _ x1 x2] <=>
         every_Fn_vs_SOME [x1] /\
         every_Fn_vs_SOME [x2]) /\
    (every_Fn_vs_SOME [clos_Call _ ticks dest xs] <=>
         every_Fn_vs_SOME xs)`];;
add_simp every_Fn_vs_SOME_def;;

let every_Fn_vs_SOME_EVERY = prove
 (`!ls. every_Fn_vs_SOME ls <=> ALL (\x. every_Fn_vs_SOME [x]) ls`,
  CHEAT_TAC);;

let every_Fn_vs_SOME_APPEND = prove
 (`every_Fn_vs_SOME (APPEND l1 l2) <=> every_Fn_vs_SOME l1
  /\ every_Fn_vs_SOME l2`,
  CHEAT_TAC);;
add_simp every_Fn_vs_SOME_APPEND;;

make_size "clos_exp";;
(* exp3_size *)
let closProps_exp3_size = prove
 (`list_size clos_exp_size xs = LENGTH xs + SUM (MAP clos_exp_size xs)`,
  CHEAT_TAC);;

let exp1_size_rw = prove
 (`list_size (pair_size (\x. x) clos_exp_size) fbinds =
     list_size clos_exp_size (MAP SND fbinds) + SUM (MAP FST fbinds) +
       LENGTH fbinds`,
  CHEAT_TAC);;
add_simp exp1_size_rw;;

(* the clauses in 4 quotations: t is tra, mlstring and (mlstring list), which
   one quotation cannot typecheck *)
(* the termination relation that HOL4 gives is
     MEASURE clos_exp_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 closPropsScript.sml:446-450: the tactic that proves the termination *)
let no_mti_def,no_mti_ind = define_shaped_rec_clauses
  "nested"
  [`(no_mti (clos_Var t n) = T) /\
    (no_mti (clos_If t e1 e2 e3) <=>
        no_mti e1 /\
        no_mti e2 /\
        no_mti e3) /\
    (no_mti (clos_Let t es e) <=>
        ALL no_mti es /\
        no_mti e) /\
    (no_mti (clos_Raise t e) <=>
        no_mti e) /\
    (no_mti (clos_Handle t e1 e2) <=>
        no_mti e1 /\
        no_mti e2) /\
    (no_mti (clos_Tick t e) <=>
        no_mti e) /\
    (no_mti (clos_Call t ticks n es) = F) /\
    (no_mti (clos_App t opt e es) <=>
        LENGTH es = 1 /\ opt = NONE /\
        ALL no_mti es /\
        no_mti e)`;
   `no_mti (clos_Fn t opt1 opt2 num_args e) <=>
        num_args = 1 /\ opt1 = NONE /\ opt2 = NONE /\
        no_mti e`;
   `no_mti (clos_Letrec t opt1 opt2 funs e) <=>
        no_mti e /\ opt1 = NONE /\ opt2 = NONE /\
        ALL (\x. FST x = 1 /\ no_mti (SND x)) funs`;
   `no_mti (clos_Op t op es) <=>
        ALL no_mti es`];;

(* the clauses in three quotations: x2 is exp, (exp list) and (_)list; xs is
   (exp list) and (_)list, which one quotation cannot typecheck *)
let fv_def,fv_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(fv n [] <=> F) /\
    (fv n (CONS (x:clos_exp) (CONS y xs)) <=>
         fv n [x] \/ fv n (CONS y xs)) /\
    (fv n [clos_Var _ v] <=> (n = v)) /\
    (fv n [clos_If _ x1 x2 x3] <=>
         fv n [x1] \/ fv n [x2] \/ fv n [x3]) /\
    (fv n [clos_Let _ xs x2] <=>
         fv n xs \/ fv (n + LENGTH xs) [x2]) /\
    (fv n [clos_Raise _ x1] <=> fv n [x1]) /\
    (fv n [clos_Tick _ x1] <=> fv n [x1]) /\
    (fv n [clos_Op _ op xs] <=> fv n xs)`;
   `(fv n [clos_App _ loc_opt x1 x2] <=>
         fv n [x1] \/ fv n x2) /\
    (fv n [clos_Fn _ loc vs num_args x1] <=>
         fv (n + num_args) [x1]) /\
    (fv n [clos_Letrec _ loc vs fns x1] <=>
         EX (\(num_args,x). fv (n + num_args + LENGTH fns) [x]) fns \/
             fv (n + LENGTH fns) [x1])`;
   `(fv n [clos_Handle _ x1 x2] <=>
         fv n [x1] \/ fv (n + 1) [x2]) /\
    (fv n [clos_Call _ ticks dest xs] <=> fv n xs)`];;

let fv_append = prove
 (`!v l1. fv v (APPEND l1 l2) <=> fv v l1 \/ fv v l2`,
  CHEAT_TAC);;
add_simp fv_append;;

let fv_nil = prove
 (`fv v [] <=> F`,
  CHEAT_TAC);;
add_simp fv_nil;;

let fv1_def = new_definition
  `fv1 v e = fv v [e]`;;

let fv1_intro = GSYM fv1_def;;
add_simp fv1_intro;;
(* HOL4 closPropsScript.sml:501-502: HOL4 computes this statement *)
let fv1_thm = prove
 (`(!(y:clos_exp) (xs:clos_exp list) (x:clos_exp) (n:num). fv n (CONS x (CONS
  y xs)) <=> fv1 n x \/ fv n (CONS y xs)) /\ (!(v0:tra) (v:num) (n:num). fv1
  n (clos_Var v0 v) <=> n = v) /\ (!(x3:clos_exp) (x2:clos_exp) (x1:clos_exp)
  (v1:tra) (n:num). fv1 n (clos_If v1 x1 x2 x3) <=> fv1 n x1 \/ fv1 n x2 \/
  fv1 n x3) /\ (!(xs:clos_exp list) (x2:clos_exp) (v2:tra) (n:num). fv1 n
  (clos_Let v2 xs x2) <=> fv n xs \/ fv1 (n + LENGTH xs) x2)
  /\ (!(x1:clos_exp) (v3:tra) (n:num). fv1 n (clos_Raise v3 x1) <=> fv1 n x1)
  /\ (!(x1:clos_exp) (v4:tra) (n:num). fv1 n (clos_Tick v4 x1) <=> fv1 n x1)
  /\ (!(xs:clos_exp list) (v5:tra) (op:clos_op) (n:num). fv1 n (clos_Op v5 op
  xs) <=> fv n xs) /\ (!(x21:clos_exp list) (x1:clos_exp) (v6:tra) (n:num)
  (loc_opt:num option). fv1 n (clos_App v6 loc_opt x1 x21) <=> fv1 n x1 \/ fv
  n x21) /\ (!(x1:clos_exp) (vs:(num list) option) (v7:mlstring)
  (num_args:num) (n:num) (loc:num option). fv1 n (clos_Fn v7 loc vs num_args
  x1) <=> fv1 (n + num_args) x1) /\ (!(x1:clos_exp) (vs:(num list) option)
  (v8:mlstring list) (n:num) (loc:num option) (fns:(num#clos_exp) list). fv1
  n (clos_Letrec v8 loc vs fns x1) <=> EX (\((num_args:num),(x:clos_exp)).
  fv1 (n + num_args + LENGTH fns) x) fns \/ fv1 (n + LENGTH fns) x1)
  /\ (!(x2:clos_exp) (x1:clos_exp) (v9:tra) (n:num). fv1 n (clos_Handle v9 x1
  x2) <=> fv1 n x1 \/ fv1 (n + 1) x2) /\ (!(xs:clos_exp list) (v10:tra)
  (ticks:num) (n:num) (dest:num). fv1 n (clos_Call v10 ticks dest xs) <=> fv
  n xs)`,
  CHEAT_TAC);;

let fv_cons = prove
 (`fv v (CONS x xs) <=> fv1 v x \/ fv v xs`,
  CHEAT_TAC);;
add_simp fv_cons;;

let fv_exists = prove
 (`!ls. fv v ls <=> EX (fv1 v) ls`,
  CHEAT_TAC);;

let fv_MAPi = prove
 (`!l x f. fv x (MAPi f l) <=> (?n. n < LENGTH l /\ fv x [f n (EL n l)])`,
  CHEAT_TAC);;

let fv_GENLIST_Var = prove
 (`!n. fv v (list_of_seq (clos_Var tra) n) <=> v < n`,
  CHEAT_TAC);;

let fv_REPLICATE = prove
 (`fv n (REPLICATE m e) <=> 0 < m /\ fv1 n e`,
  CHEAT_TAC);;
add_simp fv_REPLICATE;;

(* HOL4 closPropsScript.sml:536-543: HOL4 computes this statement *)
let v_ind = prove
 (`!(P:closSem_v->bool). (!(i:int). P (closSem_Number i)) /\ (!(c:64 word). P
  (closSem_Word64 c)) /\ (!(l:closSem_v list). ALL P l ==> (!(n:num). P
  (closSem_Block n l))) /\ (!(l2:(8 word) list). P (closSem_ByteVector l2))
  /\ (!(b:bool) (n:num). P (closSem_RefPtr b n)) /\ (!(l:closSem_v list)
  (l0:closSem_v list). ALL P l /\ ALL P l0 ==> (!(e:clos_exp) (n:num) (o_:num
  option). P (closSem_Closure o_ l l0 n e))) /\ (!(l:closSem_v list)
  (l0:closSem_v list). ALL P l /\ ALL P l0 ==> (!(n:num) (l1:(num#clos_exp)
  list) (o_:num option). P (closSem_Recclosure o_ l l0 l1 n))) ==>
  (!(v:closSem_v). P v)`,
  CHEAT_TAC);;

(* do_app_err *)
let closProps_do_app_err = prove
 (`!op ls s e.
     closSem_do_app op ls s = Rerr e ==>
     (~(op = clos_BlockOp clos_Equal) ==> (?a. e = Rabort a))`,
  CHEAT_TAC);;

(* Boolv_11 *)
let closProps_Boolv_11 = prove
 (`closSem_Boolv b1 = closSem_Boolv b2 <=> b1 = b2`,
  CHEAT_TAC);;
add_simp closProps_Boolv_11;;

let do_eq_sym = prove
 (`(!x y. closSem_do_eq x y = closSem_do_eq y x) /\
   (!x y. closSem_do_eq_list x y = closSem_do_eq_list y x)`,
  CHEAT_TAC);;

let do_eq_list_rel = prove
 (`!l1 l2 l3 l4.
     LENGTH l1 = LENGTH l2 /\ LENGTH l3 = LENGTH l4 /\
     ALL2 (\p1 p2. UNCURRY closSem_do_eq p1 = UNCURRY closSem_do_eq p2) (ZIP
       l1 l2) (ZIP l3 l4) ==>
     closSem_do_eq_list l1 l2 = closSem_do_eq_list l3 l4`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:590-597: ML code, not ported *)

(* HOL4 closPropsScript.sml:599-604: a proof *)

(* HOL4 closPropsScript.sml:606-607: HOL4 computes this statement *)
(* evaluate_LENGTH *)
let closProps_evaluate_LENGTH = prove
 (`(!(p_1:clos_exp list) (p_1':closSem_v list) (p_2:('c,'ffi)closSem_state).
  (match closSem_evaluate (p_1,p_1',p_2) with (v2,s1) -> (match v2 with Rval
  res -> LENGTH p_1 = LENGTH res | Rerr v7 -> T))) /\ (!(v0:num option)
  (v1:closSem_v) (v21:closSem_v list) (v3:('c,'ffi)closSem_state). (match
  evaluate_app v0 v1 v21 v3 with (v2,s1) -> (match v2 with Rval res -> LENGTH
  res = 1 | Rerr v7 -> T)))`,
  CHEAT_TAC);;

(* evaluate_IMP_LENGTH *)
let closProps_evaluate_IMP_LENGTH = prove
 (`(closSem_evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res)`,
  CHEAT_TAC);;

let evaluate_app_IMP_LENGTH = prove
 (`(evaluate_app x1 x2 x3 x4 = (Rval res,s1)) ==> (LENGTH res = 1)`,
  CHEAT_TAC);;

(* evaluate_SING *)
let closProps_evaluate_SING = prove
 (`(closSem_evaluate ([x],s,env) = (Rval r,s2)) ==> (?r1. r = [r1])`,
  CHEAT_TAC);;

(* evaluate_CONS *)
let closProps_evaluate_CONS = prove
 (`closSem_evaluate (CONS x xs,env,s) =
      match closSem_evaluate ([x],env,s) with (Rval v,s2) ->
         (match closSem_evaluate (xs,env,s2) with (Rval vs,s1) -> (Rval
           (CONS (HD v) vs),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

(* evaluate_APPEND *)
let closProps_evaluate_APPEND = prove
 (`!xs ys env s.
     closSem_evaluate (APPEND xs ys,env,s) =
       match closSem_evaluate (xs,env,s) with
         (Rval vs,s2) ->
           (match closSem_evaluate (ys,env,s2) with
              (Rval ws,s1) -> (Rval (APPEND vs ws),s1)
            | (Rerr v8,s1) -> (Rerr v8,s1))
       | (Rerr v10,s2) -> (Rerr v10,s2)`,
  CHEAT_TAC);;

(* evaluate_SNOC *)
let closProps_evaluate_SNOC = prove
 (`!xs env s x.
      closSem_evaluate (SNOC x xs,env,s) =
      match closSem_evaluate (xs,env,s) with (Rval vs,s2) ->
         (match closSem_evaluate ([x],env,s2) with (Rval v,s1) -> (Rval
           (APPEND vs v),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:679-686: ML code, not ported *)

let do_install_const = prove
 (`closSem_do_install vs s = (res,s') ==> closSem_state_max_app
   s' = closSem_state_max_app s /\ closSem_state_ffi
   s' = closSem_state_ffi s`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:698-708: a proof *)

let evaluate_const = prove
 (`(closSem_evaluate (xs,env,s) = (res,s1)) ==>
      (closSem_state_max_app s1 = closSem_state_max_app s)`,
  CHEAT_TAC);;

let evaluate_app_const = prove
 (`(evaluate_app x1 x2 x3 x4 = (res,s1)) ==>
      (closSem_state_max_app s1 = closSem_state_max_app x4)`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:728-745: ML code, not ported *)

(* HOL4 closPropsScript.sml:747-823: a proof *)

(* evaluate_code *)
let closProps_evaluate_code = prove
 (`(closSem_evaluate (xs,env,s) = (res,s1)) ==>
      (?n. closSem_state_compile_oracle s1 = misc_shift_seq n
        (closSem_state_compile_oracle s) /\
          (let ls = FLAT (MAP (SND o SND) (list_of_seq
            (closSem_state_compile_oracle s) n)) in closSem_state_code
          s1 = closSem_state_code s |++ ls /\
          ALL_DISTINCT (MAP FST ls) /\
          DISJOINT (FDOM (closSem_state_code s)) (set_of_list (MAP FST
            ls))))`,
  CHEAT_TAC);;

let evaluate_app_code = prove
 (`(evaluate_app lopt f args s = (res,s1)) ==>
      (?n. closSem_state_compile_oracle s1 = misc_shift_seq n
        (closSem_state_compile_oracle s) /\
          (let ls = FLAT (MAP (SND o SND) (list_of_seq
            (closSem_state_compile_oracle s) n)) in closSem_state_code
          s1 = closSem_state_code s |++ ls /\
          ALL_DISTINCT (MAP FST ls) /\
          DISJOINT (FDOM (closSem_state_code s)) (set_of_list (MAP FST
            ls))))`,
  CHEAT_TAC);;

(* evaluate_mono *)
let closProps_evaluate_mono = prove
 (`!xs env s1 vs s2.
     (closSem_evaluate (xs,env,s1) = (vs,s2)) ==> closSem_state_code
     s1 SUBMAP closSem_state_code s2`,
  CHEAT_TAC);;

let evaluate_MAP_Op_Const = prove
 (`!f env s ls.
      closSem_evaluate (MAP (\x. clos_Op tra (clos_IntOp (clos_Const (f x)))
        []) ls,env,s) =
      (Rval (MAP (closSem_Number o f) ls),s)`,
  CHEAT_TAC);;

let lookup_vars_NONE = prove
 (`!vs. (lookup_vars vs env = NONE) <=> (?v. MEM v vs /\ LENGTH env <= v)`,
  CHEAT_TAC);;

let lookup_vars_SOME = prove
 (`!vs env xs.
      (lookup_vars vs env = SOME xs) ==>
      (LENGTH vs = LENGTH xs)`,
  CHEAT_TAC);;

let lookup_vars_MEM = prove
 (`!ys n x (env2:closSem_v list).
         (lookup_vars ys env2 = SOME x) /\ n < LENGTH ys ==>
         (EL n ys) < LENGTH env2 /\
         (EL n x = EL (EL n ys) env2)`,
  CHEAT_TAC);;

(* clock_lemmas *)
let closProps_clock_lemmas = prove
 (`!s. (closSem_state_clock_fupd (K (closSem_state_clock s)) s) = s`,
  CHEAT_TAC);;

let evaluate_app_rw = prove
 (`(!args loc_opt f s. ~(args = []) ==>
    evaluate_app loc_opt f args s =
      (match dest_closure (closSem_state_max_app s) loc_opt f args with NONE
        -> (Rerr (Rabort Rtype_error),s)
         | SOME (Partial_app v) ->
             if closSem_state_clock s < LENGTH args then
               (Rerr (Rabort Rtimeout_error),closSem_state_clock_fupd (K 0)
                 s)
             else (Rval [v],closSem_dec_clock (LENGTH args) s)
         | SOME (Full_app exp env rest_args) ->
             (if closSem_state_clock s < (LENGTH args - LENGTH rest_args)
               then
               (Rerr (Rabort Rtimeout_error),closSem_state_clock_fupd (K 0)
                 s)
             else match closSem_evaluate ([exp],env,closSem_dec_clock
               (LENGTH args - LENGTH rest_args) s) with (Rval [v],s1) ->
                      evaluate_app loc_opt v rest_args s1
                  | res -> res)))`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:931-934: a proof *)

(* HOL4 closPropsScript.sml:936-970: HOL4 computes this statement *)
let EVERY_pure_correct = prove
 (`!(es:clos_exp list) (E:closSem_v list) (s:('c,'ffi)closSem_state). ALL
  pure es ==> (match closSem_evaluate (es,E,s) with (v,s') -> (match v with
  Rval vs -> s' = s /\ LENGTH vs = LENGTH es | Rerr v3 -> (match v3 with
  Rraise a -> F | Rabort a'' -> a'' = Rtype_error)))`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:972-974: HOL4 computes this statement *)
let pure_correct = prove
 (`pure (e:clos_exp) ==> (match closSem_evaluate ([e],(env:closSem_v list),s)
  with (v,s') -> (match v with Rval vs -> s' = (s:('c,'ffi)closSem_state)
  /\ LENGTH vs = 1 | Rerr v3 -> (match v3 with Rraise a -> F | Rabort a'' ->
  a'' = Rtype_error)))`,
  CHEAT_TAC);;

let evaluate_pure = prove
 (`closSem_evaluate (xs,env,s) = (res,(t:('c,'ffi)closSem_state)) /\ ALL pure
  xs ==>
   (?vs. res = Rval vs /\ t = s \/ res = Rerr (Rabort Rtype_error))`,
  CHEAT_TAC);;

(* pair_lam_lem[local] *)
let closProps_pair_lam_lem = prove
 (`!f v z. (let (x,y) = z in f x y) = v <=> (?x1 x2. z = (x1,x2) /\ (f x1 x2
  = v))`,
  CHEAT_TAC);;

(* do_app_split_list *)
let closProps_do_app_split_list = prove
 (`closSem_do_app op vs s = res <=>
   vs = [] /\ closSem_do_app op [] s = res \/
   (?v vs1. vs = CONS v vs1 /\ closSem_do_app op (CONS v vs1) s = res)`,
  CHEAT_TAC);;

let dest_closure_none_loc = prove
 (`!max_app l cl vs v e env rest.
     (dest_closure max_app l cl vs = SOME (Partial_app v) ==> l = NONE) /\
     (dest_closure max_app l cl vs = SOME (Full_app e env rest) /\ ~(rest
       = []) ==> l = NONE)`,
  CHEAT_TAC);;

let is_closure_def = new_definition
  `is_closure x1 =
     match x1 with
       closSem_Closure _ _ _ _ _ -> T
     | closSem_Recclosure _ _ _ _ _ -> T
     | _ -> F`;;
add_simp is_closure_def;;

let clo_to_loc_def = define_cases
  `(clo_to_loc (closSem_Closure l _ _ _ _) = l) /\
   (clo_to_loc (closSem_Recclosure l _ _ _ i) = OPTION_MAP ((+) (2 * i)) l)`;;
add_simp clo_to_loc_def;;

let clo_to_env_def = define_cases
  `(clo_to_env (closSem_Closure _ _ env _ _) = env) /\
   (clo_to_env (closSem_Recclosure loc _ env fns _) = APPEND (list_of_seq
    (closSem_Recclosure loc [] env fns) (LENGTH fns)) env)`;;
add_simp clo_to_env_def;;

let clo_to_partial_args_def = define_cases
  `(clo_to_partial_args (closSem_Closure _ args _ _ _) = args) /\
   (clo_to_partial_args (closSem_Recclosure _ args _ _ _) = args)`;;
add_simp clo_to_partial_args_def;;

(* the clauses in two quotations: x3 is num and ((num # closLang$exp) list);
   x4 is closLang$exp and num, which one quotation cannot typecheck *)
let clo_add_partial_args_def = define_cases_clauses
  [`clo_add_partial_args args (closSem_Closure x1 args' x2 x3 x4) =
       closSem_Closure x1 (APPEND args args') x2 x3 x4`;
   `clo_add_partial_args args (closSem_Recclosure x1 args' x2 x3 x4) =
       closSem_Recclosure x1 (APPEND args args') x2 x3 x4`];;
add_simp clo_add_partial_args_def;;

let clo_to_num_params_def = define_cases
  `(clo_to_num_params (closSem_Closure _ _ _ n _) = n) /\
   (clo_to_num_params (closSem_Recclosure _ _ _ fns i) = FST (EL i fns))`;;
add_simp clo_to_num_params_def;;

let rec_clo_ok_def = define_cases
  `(rec_clo_ok (closSem_Recclosure _ _ _ fns i) <=> i < LENGTH fns) /\
   (rec_clo_ok (closSem_Closure _ _ _ _ _) <=> T)`;;
add_simp rec_clo_ok_def;;

let dest_closure_full_length = prove
 (`!max_app l v vs e args rest.
     dest_closure max_app l v vs = SOME (Full_app e args rest) ==>
     LENGTH (clo_to_partial_args v) < clo_to_num_params v /\
     LENGTH vs + LENGTH (clo_to_partial_args v) = clo_to_num_params v +
       LENGTH rest /\
     LENGTH args = clo_to_num_params v + LENGTH (clo_to_env v)`,
  CHEAT_TAC);;

let evaluate_app_clock_less = prove
 (`!loc_opt f args s1 vs s2.
     ~(args = []) /\
     evaluate_app loc_opt f args s1 = (Rval vs,s2) ==> closSem_state_clock
     s2 < closSem_state_clock s1`,
  CHEAT_TAC);;

let clo_add_partial_args_nil = prove
 (`!x. is_closure x ==> clo_add_partial_args [] x = x`,
  CHEAT_TAC);;
add_simp clo_add_partial_args_nil;;

let clo_can_apply_def = new_definition
  `clo_can_apply loc cl num_args <=>
     LENGTH (clo_to_partial_args cl) < clo_to_num_params cl /\
     rec_clo_ok cl /\
     (~(loc = NONE) ==>
      loc = clo_to_loc cl /\
      num_args = clo_to_num_params cl /\
      clo_to_partial_args cl = [])`;;

let check_closures_def = new_definition
  `check_closures cl cl' <=>
     (!loc num_args.
       clo_can_apply loc cl num_args ==> clo_can_apply loc cl' num_args)`;;

let dest_closure_partial_is_closure = prove
 (`dest_closure max_app l v vs = SOME (Partial_app v') ==>
   is_closure v'`,
  CHEAT_TAC);;

let is_closure_add_partial_args_nil = prove
 (`is_closure v ==> (clo_add_partial_args [] v = v)`,
  CHEAT_TAC);;

let evaluate_app_clock0 = prove
 (`closSem_state_clock
      s0 = 0 /\ ~(args = []) ==> ~(evaluate_app lopt r args s0 = (Rval
        vs,s))`,
  CHEAT_TAC);;

let evaluate_app_clock0_timeout = prove
 (`closSem_state_clock
      s0 = 0 /\ ~(args = []) /\
      evaluate_app lopt r args s0 = (Rerr e,s) /\ ~(e = Rabort Rtype_error)
        ==>
        e = Rabort Rtimeout_error`,
  CHEAT_TAC);;

let evaluate_app_clock_drop = prove
 (`!args f lopt s0 s vs.
     evaluate_app lopt f args s0 = (Rval vs,s) ==> closSem_state_clock
     s + LENGTH args <= closSem_state_clock s0`,
  CHEAT_TAC);;

let dest_closure_is_closure = prove
 (`dest_closure max_app lopt f vs = SOME r ==> is_closure f`,
  CHEAT_TAC);;

let stage_partial_app = prove
 (`is_closure c /\
   dest_closure max_app NONE v (APPEND rest used) =
     SOME (Partial_app (clo_add_partial_args rest c)) ==>
   dest_closure max_app NONE c rest =
     SOME (Partial_app (clo_add_partial_args rest c))`,
  CHEAT_TAC);;

let dest_closure_full_addargs = prove
 (`dest_closure max_app NONE c vs = SOME (Full_app b env r) /\
   LENGTH more + LENGTH vs <= max_app ==>
   dest_closure max_app NONE c (APPEND more vs) = SOME (Full_app b env
     (APPEND more r))`,
  CHEAT_TAC);;

(* evaluate_append *)
let closProps_evaluate_append = prove
 (`!es1 es2 env s.
    closSem_evaluate (APPEND es1 es2,env,s) =
      match closSem_evaluate (es1,env,s) with (Rval vs1,s') ->
          (match closSem_evaluate (es2,env,s') with (Rval vs2,s'') -> (Rval
            (APPEND vs1 vs2),s'')
           | x -> x)
      | x -> x`,
  CHEAT_TAC);;

let evaluate_GENLIST_Var = prove
 (`!n env s.
   closSem_evaluate (list_of_seq (clos_Var tra) n,env,s) =
   if n <= LENGTH env then
     (Rval (TAKE n env),s)
   else (Rerr (Rabort Rtype_error),s)`,
  CHEAT_TAC);;

let evaluate_length_imp = prove
 (`closSem_evaluate (es,env,s1) = (Rval vs,s2) ==> LENGTH es = LENGTH vs`,
  CHEAT_TAC);;

let evaluate_app_length_imp = prove
 (`evaluate_app l f args s = (Rval vs,s2) ==> LENGTH vs = 1`,
  CHEAT_TAC);;

let dest_closure_none_append = prove
 (`!max_app l f args1 args2.
    dest_closure max_app NONE f args2 = NONE ==>
    dest_closure max_app NONE f (APPEND args1 args2) = NONE`,
  CHEAT_TAC);;

let dest_closure_none_append2 = prove
 (`!max_app l f args1 args2.
     LENGTH args1 + LENGTH args2 <= max_app /\
     dest_closure max_app NONE f (APPEND args1 args2) = NONE ==>
     dest_closure max_app NONE f args2 = NONE`,
  CHEAT_TAC);;

let dest_closure_rest_length = prove
 (`dest_closure max_app NONE f args = SOME (Full_app e l rest) ==> LENGTH
  rest < LENGTH args`,
  CHEAT_TAC);;

let dest_closure_partial_twice = prove
 (`!max_app f args1 args2 cl res.
    LENGTH args1 + LENGTH args2 <= max_app /\
    dest_closure max_app NONE f (APPEND args1 args2) = res /\
    dest_closure max_app NONE f args2 = SOME (Partial_app cl) ==>
    dest_closure max_app NONE cl args1 = res`,
  CHEAT_TAC);;

let evaluate_app_append = prove
 (`!args2 f args1 s.
    LENGTH (APPEND args1 args2) <= closSem_state_max_app s ==>
    evaluate_app NONE f (APPEND args1 args2) s =
      (match evaluate_app NONE f args2 s with (Rval vs1,s1) -> evaluate_app
        NONE (HD vs1) args1 s1
      | err -> err)`,
  CHEAT_TAC);;

(* [local] *)
let revnil = prove
 (`[] = REVERSE l <=> l = []`,
  CHEAT_TAC);;

let dest_closure_full_maxapp = prove
 (`dest_closure max_app NONE c vs = SOME (Full_app b env r) /\ ~(r = []) ==>
   LENGTH vs <= max_app`,
  CHEAT_TAC);;

let dest_closure_full_split' = prove
 (`dest_closure max_app loc v vs = SOME (Full_app e env rest) ==>
   (?used.
    vs = APPEND rest used /\ dest_closure max_app loc v used = SOME
      (Full_app e env []))`,
  CHEAT_TAC);;

let dest_closure_partial_split = prove
 (`!max_app v1 vs v2 n.
    dest_closure max_app NONE v1 vs = SOME (Partial_app v2) /\
    n <= LENGTH vs ==>
    (?v3.
      dest_closure max_app NONE v1 (DROP n vs) = SOME (Partial_app v3) /\
      v2 = clo_add_partial_args (TAKE n vs) v3)`,
  CHEAT_TAC);;

let dest_closure_partial_split' = prove
 (`!max_app n v vs cl.
      dest_closure max_app NONE v vs = SOME (Partial_app cl) /\ n <= LENGTH
        vs ==>
      (?cl0 used rest.
         vs = APPEND rest used /\ LENGTH rest = n /\
         dest_closure max_app NONE v used = SOME (Partial_app cl0) /\
         cl = clo_add_partial_args rest cl0)`,
  CHEAT_TAC);;

let dest_closure_NONE_Full_to_Partial = prove
 (`dest_closure max_app NONE v (APPEND l1 l2) = SOME (Full_app b env [])
  /\ ~(l1 = []) ==>
   (?cl. dest_closure max_app NONE v l2 = SOME (Partial_app cl) /\
        dest_closure max_app NONE cl l1 = SOME (Full_app b env []))`,
  CHEAT_TAC);;

let dec_clock_with_clock = prove
 (`(closSem_state_clock_fupd (K y) (closSem_dec_clock n s)) =
  (closSem_state_clock_fupd (K y) s)`,
  CHEAT_TAC);;
add_simp dec_clock_with_clock;;

(* HOL4 closPropsScript.sml:1512-1516: ML code, not ported *)

let do_app_ffi_error_IMP = prove
 (`closSem_do_app op vs s = Rerr (Rabort (Rffi_error f)) ==> (?i. op =
  clos_FFI i)`,
  CHEAT_TAC);;

let do_app_add_to_clock = prove
 (`(closSem_do_app op vs (closSem_state_clock_fupd (K (closSem_state_clock s +
  extra)) s) =
    map_result (\(v,s). (v,closSem_state_clock_fupd (K
      (closSem_state_clock s + extra)) s)) I (closSem_do_app op vs s))`,
  CHEAT_TAC);;

let do_install_add_to_clock = prove
 (`closSem_do_install vs s = (Rval e,s') ==>
   closSem_do_install vs (closSem_state_clock_fupd (K (closSem_state_clock s
     + extra)) s) =
     (Rval e,closSem_state_clock_fupd (K (closSem_state_clock s' + extra))
       s')`,
  CHEAT_TAC);;

let do_install_type_error_add_to_clock = prove
 (`closSem_do_install vs s = (Rerr (Rabort Rtype_error),t) ==>
   closSem_do_install vs (closSem_state_clock_fupd (K (closSem_state_clock s
     + extra)) s) =
     (Rerr (Rabort Rtype_error),closSem_state_clock_fupd (K
       (closSem_state_clock t + extra)) t)`,
  CHEAT_TAC);;

let do_install_not_Rraise = prove
 (`closSem_do_install vs s = (res,t) ==> ~(res = Rerr (Rraise r))`,
  CHEAT_TAC);;
add_simp do_install_not_Rraise;;

let do_install_not_Rffi_error = prove
 (`closSem_do_install vs s = (res,t) ==> ~(res = Rerr (Rabort (Rffi_error
  f)))`,
  CHEAT_TAC);;
add_simp do_install_not_Rffi_error;;

(* HOL4 closPropsScript.sml:1565: the ML values that the definitions below
   antiquote *)

(* evaluate_add_to_clock *)
let closProps_evaluate_add_to_clock = prove
 (`(!p es env (s:('c,'ffi)closSem_state) r s'.
       p = (es,env,s) /\
       closSem_evaluate (es,env,s) = (r,s') /\ ~(r = Rerr (Rabort
         Rtimeout_error)) ==>
       closSem_evaluate (es,env,closSem_state_clock_fupd (K
         (closSem_state_clock s + extra)) s) =
         (r,closSem_state_clock_fupd (K (closSem_state_clock s' + extra))
           s')) /\
   (!loc_opt v rest_args (s:('c,'ffi)closSem_state) r s'.
       evaluate_app loc_opt v rest_args s = (r,s') /\ ~(r = Rerr (Rabort
         Rtimeout_error)) ==>
       evaluate_app loc_opt v rest_args (closSem_state_clock_fupd (K
         (closSem_state_clock s + extra)) s) =
         (r,closSem_state_clock_fupd (K (closSem_state_clock s' + extra))
           s'))`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:1622-1626: HOL4 computes this statement *)
(* evaluate_add_clock *)
let closProps_evaluate_add_clock = prove
 (`!(s':('c,'ffi)closSem_state) (s:('c,'ffi)closSem_state) (r:(closSem_v
  list,closSem_v)semanticPrimitives_result) (es:clos_exp list) (env:closSem_v
  list). closSem_evaluate (es,env,s) = (r,s') /\ ~(r = Rerr (Rabort
  Rtimeout_error)) ==> (!(extra:num). closSem_evaluate
  (es,env,closSem_state_clock_fupd (K (closSem_state_clock s + extra)) s) =
  (r,closSem_state_clock_fupd (K (closSem_state_clock s' + extra)) s'))`,
  CHEAT_TAC);;

(* evaluate_add_clock_initial_state *)
let closProps_evaluate_add_clock_initial_state = prove
 (`closSem_evaluate (es,env,closSem_initial_state ffi ma code co cc k) = (r,s')
  /\ ~(r = Rerr (Rabort Rtimeout_error)) ==>
   (!extra.
     closSem_evaluate (es,env,closSem_initial_state ffi ma code co cc (k +
       extra)) =
     (r,closSem_state_clock_fupd (K (closSem_state_clock s' + extra)) s'))`,
  CHEAT_TAC);;

(* do_app_io_events_mono[local] *)
let closProps_do_app_io_events_mono = prove
 (`closSem_do_app op vs s = Rval (v,s') ==> ffi_state_io_events
  (closSem_state_ffi
    s) <<= ffi_state_io_events (closSem_state_ffi s')`,
  CHEAT_TAC);;

(* evaluate_io_events_mono *)
let closProps_evaluate_io_events_mono = prove
 (`(!p. ffi_state_io_events (closSem_state_ffi ((SND (SND
  p)):('c,'ffi)closSem_state)) <<= ffi_state_io_events (closSem_state_ffi (SND
  (closSem_evaluate p)))) /\
   (!loc_opt v rest (s:('c,'ffi)closSem_state). ffi_state_io_events
     (closSem_state_ffi
     s) <<= ffi_state_io_events (closSem_state_ffi (SND (evaluate_app
       loc_opt v rest s))))`,
  CHEAT_TAC);;

(* evaluate_io_events_mono_imp[local] *)
let closProps_evaluate_io_events_mono_imp = prove
 (`closSem_evaluate (es,env,s) = (r,s') ==> ffi_state_io_events
  (closSem_state_ffi
     s) <<= ffi_state_io_events (closSem_state_ffi s')`,
  CHEAT_TAC);;

(* with_clock_ffi[local] *)
let closProps_with_clock_ffi = prove
 (`closSem_state_ffi
      (closSem_state_clock_fupd (K k) s) = closSem_state_ffi s`,
  CHEAT_TAC);;
(* HOL4 closPropsScript.sml:1669-1671: the ML values that the definitions
   below antiquote *)

(* HOL4 closPropsScript.sml:1673-1685: a proof *)

(* evaluate_add_to_clock_io_events_mono *)
let closProps_evaluate_add_to_clock_io_events_mono = prove
 (`(!p es env (s:('c,'ffi)closSem_state).
     p = (es,env,s) ==> ffi_state_io_events (closSem_state_ffi
     (SND (closSem_evaluate p))) <<= ffi_state_io_events (closSem_state_ffi
     (SND (closSem_evaluate (es,env,closSem_state_clock_fupd (K
       (closSem_state_clock s + extra)) s))))) /\
   (!l v r (s:('c,'ffi)closSem_state). ffi_state_io_events
     (closSem_state_ffi
     (SND (evaluate_app l v r s))) <<= ffi_state_io_events
       (closSem_state_ffi
     (SND (evaluate_app l v r (closSem_state_clock_fupd (K
       (closSem_state_clock s + extra)) s)))))`,
  CHEAT_TAC);;

let do_app_never_timesout = prove
 (`~(closSem_do_app op args s = Rerr (Rabort Rtimeout_error))`,
  CHEAT_TAC);;
add_simp do_app_never_timesout;;

let evaluate_timeout_clocks0 = prove
 (`(!v (s:('c,'ffi)closSem_state).
      closSem_evaluate v = (Rerr (Rabort Rtimeout_error),s) ==>
        closSem_state_clock s = 0) /\
   (!locopt v env (s:('c,'ffi)closSem_state) s'.
       evaluate_app locopt v env s = (Rerr (Rabort Rtimeout_error),s') ==>
         closSem_state_clock
       s' = 0)`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:1737: ML code, not ported *)

(* exp_size_MEM *)
let closProps_exp_size_MEM = prove
 (`(!e elist. MEM e elist ==> clos_exp_size e < list_size clos_exp_size elist)
  /\
   (!x e ealist. MEM (x,e) ealist ==> clos_exp_size e < list_size
     (pair_size (\x. x) clos_exp_size) ealist)`,
  CHEAT_TAC);;

let evaluate_eq_nil = prove
 (`closSem_evaluate (es,env,s0) = (Rval [],s) <=> s0 = s /\ es = []`,
  CHEAT_TAC);;
add_simp evaluate_eq_nil;;

(* finding the SetGlobal operations *)
let op_gbag_def = new_definition
  `closProps_op_gbag x1 =
   match x1 with
     clos_GlobOp (clos_SetGlobal n) -> BAG_INSERT n EMPTY_BAG
   | _ -> EMPTY_BAG`;;

let exp2_size_rw = prove
 (`pair_size (\x. x) clos_exp_size h = 1 + FST h + clos_exp_size (SND h)`,
  CHEAT_TAC);;
add_simp exp2_size_rw;;

let set_globals_def,set_globals_ind = assume_definition_rec
  "termination (CHEAT_TAC)"
  `(closProps_set_globals (clos_Var _ _) = EMPTY_BAG) /\
   (closProps_set_globals (clos_If _ e1 e2 e3) = (BAG_UNION) ((BAG_UNION)
    (closProps_set_globals e1) (closProps_set_globals e2))
    (closProps_set_globals e3)) /\
   (closProps_set_globals (clos_Let _ binds e) = (BAG_UNION)
    (closProps_set_globals e) (closProps_elist_globals binds)) /\
   (closProps_set_globals (clos_Raise _ e) = closProps_set_globals e) /\
   (closProps_set_globals (clos_Handle _ e1 e2) = (BAG_UNION)
    (closProps_set_globals e1) (closProps_set_globals e2)) /\
   (closProps_set_globals (clos_Tick _ e) = closProps_set_globals e) /\
   (closProps_set_globals (clos_Call _ _ _ args) = closProps_elist_globals
    args) /\
   (closProps_set_globals (clos_App _ _ f args) = (BAG_UNION)
    (closProps_set_globals f) (closProps_elist_globals args)) /\
   (closProps_set_globals (clos_Fn _ _ _ _ bod) = closProps_set_globals bod) /\
   (closProps_set_globals (clos_Letrec _ _ _ fbinds bod) = (BAG_UNION)
    (closProps_set_globals bod) (closProps_elist_globals (MAP SND fbinds))) /\
   (closProps_set_globals (clos_Op _ opn args) = (BAG_UNION)
    (closProps_op_gbag opn) (closProps_elist_globals args)) /\
   (closProps_elist_globals [] = EMPTY_BAG) /\
   (closProps_elist_globals (CONS e es) = (BAG_UNION)
    (closProps_set_globals e) (closProps_elist_globals es))`;;
add_simp set_globals_def;;

(* {foo}sgc_free: foo is free of SetGlobal closures, meaning closures that
   include calls to SetGlobal, for
     foo = {(e)xpr, (v)alue, (r)esult, and (s)tate}
*)
make_size "closSem_v";;
let v_size_lemma = prove
 (`MEM (v:closSem_v) vl ==> closSem_v_size v < list_size closSem_v_size vl`,
  CHEAT_TAC);;

(* value is setglobal-closure free *)
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 closPropsScript.sml:1809-1812: the tactic that proves the
   termination *)
let vsgc_free_def,vsgc_free_ind = define_wf
  `MEASURE closSem_v_size`
  `vsgc_free x1 =
     match x1 with
       closSem_Closure _ VL1 VL2 _ body ->
        closProps_set_globals body = EMPTY_BAG /\
        ALL vsgc_free VL1 /\ ALL vsgc_free VL2
     | closSem_Recclosure _ VL1 VL2 bods _ ->
        closProps_elist_globals (MAP SND bods) = EMPTY_BAG /\
        ALL vsgc_free VL1 /\ ALL vsgc_free VL2
     | closSem_Block _ VL -> ALL vsgc_free VL
     | _ -> T`;;

(* HOL4 closPropsScript.sml:1814-1815: HOL4 computes this statement *)
(* vsgc_free_def[allow_rebind] *)
let closProps_vsgc_free_def = prove
 (`(vsgc_free (closSem_Closure (v0:num option) (VL1:closSem_v list)
  (VL2:closSem_v list) (v1:num) (body:clos_exp)) <=> closProps_set_globals
  body = EMPTY_BAG /\ ALL vsgc_free VL1 /\ ALL vsgc_free VL2) /\ (vsgc_free
  (closSem_Recclosure (v2:num option) VL1 VL2 (bods:(num#clos_exp) list)
  (v3:num)) <=> closProps_elist_globals (MAP SND bods) = EMPTY_BAG /\ ALL
  vsgc_free VL1 /\ ALL vsgc_free VL2) /\ (vsgc_free (closSem_Block (v4:num)
  (VL:closSem_v list)) <=> ALL vsgc_free VL) /\ vsgc_free (closSem_Number
  (v:int)) /\ vsgc_free (closSem_Word64 (v6:64 word)) /\ vsgc_free
  (closSem_ByteVector (v9:(8 word) list)) /\ vsgc_free (closSem_RefPtr
  (v10:bool) (v11:num))`,
  CHEAT_TAC);;
add_simp closProps_vsgc_free_def;;

let vsgc_free_Unit = prove
 (`vsgc_free closSem_Unit`,
  CHEAT_TAC);;
add_simp vsgc_free_Unit;;

let vsgc_free_Boolv = prove
 (`vsgc_free (closSem_Boolv b)`,
  CHEAT_TAC);;
add_simp vsgc_free_Boolv;;

(* result is setglobal-closure free *)
let rsgc_free_def = new_definition
  `rsgc_free x1' =
     match x1' with
       Rval vs -> ALL vsgc_free vs
     | Rerr (Rabort _) -> T
     | Rerr (Rraise v) -> vsgc_free v`;;
add_simp rsgc_free_def;;

(* the clauses in two quotations: binds is (exp list), ((num # exp) list) and
   (_#_)list, which one quotation cannot typecheck *)
(* the termination relation that HOL4 gives is
     MEASURE clos_exp_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 closPropsScript.sml:1849-1852: the tactic that proves the
   termination *)
let esgc_free_def,esgc_free_ind = define_shaped_rec_clauses
  "nested"
  [`(closProps_esgc_free (clos_Var _ _) <=> T) /\
    (closProps_esgc_free (clos_If _ e1 e2 e3) <=> closProps_esgc_free e1
    /\ closProps_esgc_free e2 /\ closProps_esgc_free e3) /\
    (closProps_esgc_free (clos_Let _ binds e) <=> ALL closProps_esgc_free
    binds /\ closProps_esgc_free e) /\
    (closProps_esgc_free (clos_Raise _ e) <=> closProps_esgc_free e) /\
    (closProps_esgc_free (clos_Handle _ e1 e2) <=> closProps_esgc_free e1
    /\ closProps_esgc_free e2) /\
    (closProps_esgc_free (clos_Tick _ e) <=> closProps_esgc_free e) /\
    (closProps_esgc_free (clos_Call _ _ _ args) <=> ALL closProps_esgc_free
    args) /\
    (closProps_esgc_free (clos_App _ _ e args) <=> closProps_esgc_free e
    /\ ALL closProps_esgc_free args) /\
    (closProps_esgc_free (clos_Fn _ _ _ _ b) <=> closProps_set_globals b =
    EMPTY_BAG)`;
   `(closProps_esgc_free (clos_Letrec _ _ _ binds bod) <=>
        closProps_elist_globals (MAP SND binds) = EMPTY_BAG
            /\ closProps_esgc_free bod) /\
    (closProps_esgc_free (clos_Op _ _ args) <=> ALL closProps_esgc_free
    args)`];;

(* HOL4 closPropsScript.sml:1854-1855: HOL4 computes this statement *)
(* esgc_free_def[compute,allow_rebind] *)
let closProps_esgc_free_def = prove
 (`closProps_esgc_free (clos_Var (v0:tra) (v1:num)) /\ (closProps_esgc_free
  (clos_If (v2:tra) (e1:clos_exp) (e2:clos_exp) (e3:clos_exp)) <=>
  closProps_esgc_free e1 /\ closProps_esgc_free e2 /\ closProps_esgc_free e3)
  /\ (closProps_esgc_free (clos_Let (v3:tra) (binds1:clos_exp list)
  (e:clos_exp)) <=> ALL closProps_esgc_free binds1 /\ closProps_esgc_free e)
  /\ (closProps_esgc_free (clos_Raise (v4:tra) e) <=> closProps_esgc_free e)
  /\ (closProps_esgc_free (clos_Handle (v5:tra) e1 e2) <=>
  closProps_esgc_free e1 /\ closProps_esgc_free e2) /\ (closProps_esgc_free
  (clos_Tick (v6:tra) e) <=> closProps_esgc_free e) /\ (closProps_esgc_free
  (clos_Call (v7:tra) (v8:num) (v9:num) (args:clos_exp list)) <=> ALL
  closProps_esgc_free args) /\ (closProps_esgc_free (clos_App (v10:tra)
  (v11:num option) e args) <=> closProps_esgc_free e /\ ALL
  closProps_esgc_free args) /\ (closProps_esgc_free (clos_Fn (v12:mlstring)
  (v13:num option) (v14:(num list) option) (v15:num) (b:clos_exp)) <=>
  closProps_set_globals b = EMPTY_BAG) /\ (closProps_esgc_free (clos_Letrec
  (v16:mlstring list) (v17:num option) (v18:(num list) option)
  (binds:(num#clos_exp) list) (bod:clos_exp)) <=> closProps_elist_globals
  (MAP SND binds) = EMPTY_BAG /\ closProps_esgc_free bod)
  /\ (closProps_esgc_free (clos_Op (v19:tra) (v20:clos_op) args) <=> ALL
  closProps_esgc_free args)`,
  CHEAT_TAC);;
add_simp closProps_esgc_free_def;;

(* state is setglobal-closure free *)
let ssgc_free_def = new_definition
  `ssgc_free (s:('c,'ffi)closSem_state) <=>
     (!n m e. FLOOKUP (closSem_state_code s) n = SOME (m,e) ==>
       closProps_set_globals e = EMPTY_BAG) /\
     (!n vl. FLOOKUP (closSem_state_refs s) n = SOME (closSem_ValueArray vl)
       ==> ALL vsgc_free vl) /\
     (!n m v. FLOOKUP (closSem_state_refs s) n = SOME (closSem_Thunk m v)
       ==> vsgc_free v) /\
     (!v. MEM (SOME v) (closSem_state_globals s) ==> vsgc_free v) /\
     (!n exp aux. SND (closSem_state_compile_oracle s n) = (exp,aux) ==> ALL
       closProps_esgc_free exp /\
          closProps_elist_globals (MAP (SND o SND) aux) = EMPTY_BAG)`;;

let ssgc_free_clockupd = prove
 (`ssgc_free (closSem_state_clock_fupd f s) = ssgc_free s`,
  CHEAT_TAC);;
add_simp ssgc_free_clockupd;;

let ssgc_free_dec_clock = prove
 (`ssgc_free (closSem_dec_clock n s) <=> ssgc_free s`,
  CHEAT_TAC);;
add_simp ssgc_free_dec_clock;;

let elglobals_EQ_EMPTY = prove
 (`closProps_elist_globals l = EMPTY_BAG <=> (!e. MEM e l ==>
  closProps_set_globals e = EMPTY_BAG)`,
  CHEAT_TAC);;

let set_globals_empty_esgc_free = prove
 (`closProps_set_globals e = EMPTY_BAG ==> closProps_esgc_free e`,
  CHEAT_TAC);;

let elist_globals_append = prove
 (`!a b. closProps_elist_globals (APPEND a b) = (BAG_UNION)
  (closProps_elist_globals a) (closProps_elist_globals b)`,
  CHEAT_TAC);;
let elist_globals_FOLDR = prove
 (`closProps_elist_globals es = ITLIST (BAG_UNION) (MAP closProps_set_globals
  es) EMPTY_BAG`,
  CHEAT_TAC);;

let elist_globals_reverse = prove
 (`!ls. closProps_elist_globals (REVERSE ls) = closProps_elist_globals ls`,
  CHEAT_TAC);;

(* generic do_app compile proof *)

let closProps_isClos_def = new_definition
  `closProps_isClos x1 =
   match x1 with
     closSem_Closure x1 x2 x3 x4 x5 -> T
   | closSem_Recclosure y1 y2 y3 y4 y5 -> T
   | _ -> F`;;
add_simp closProps_isClos_def;;

let isClos_cases = prove
 (`closProps_isClos x <=>
    (?x1 x2 x3 x4 x5. x = closSem_Closure x1 x2 x3 x4 x5) \/
    (?y1 y2 y3 y4 y5. x = closSem_Recclosure y1 y2 y3 y4 y5)`,
  CHEAT_TAC);;

let simple_val_rel_def = new_definition
  `closProps_simple_val_rel vr <=>
    (!x n. vr x (closSem_Number n) <=> x = closSem_Number n) /\
    (!x p n.
       vr x (closSem_Block n p) <=>
       (?xs. x = closSem_Block n xs /\ ALL2 vr xs p)) /\
    (!x p. vr x (closSem_Word64 p) <=> x = closSem_Word64 p) /\
    (!x p. vr x (closSem_ByteVector p) <=> x = closSem_ByteVector p) /\
    (!x p b. vr x (closSem_RefPtr b p) <=> x = closSem_RefPtr b p) /\
    (!x5 x4 x3 x2 x1 x.
       vr x (closSem_Closure x1 x2 x3 x4 x5) ==> closProps_isClos x) /\
    (!y5 y4 y3 y2 y1 x.
       vr x (closSem_Recclosure y1 y2 y3 y4 y5) ==> closProps_isClos x)`;;

(* [local] *)
let simple_val_rel_alt = prove
 (`closProps_simple_val_rel vr <=>
      (!x n. vr x (closSem_Number n) <=> x = closSem_Number n) /\
      (!x p n.
         vr x (closSem_Block n p) <=>
         (?xs. x = closSem_Block n xs /\ ALL2 vr xs p)) /\
      (!x p. vr x (closSem_Word64 p) <=> x = closSem_Word64 p) /\
      (!x p. vr x (closSem_ByteVector p) <=> x = closSem_ByteVector p) /\
      (!x p b. vr x (closSem_RefPtr b p) <=> x = closSem_RefPtr b p) /\
      (!x5 x4 x3 x2 x1 x.
         vr x (closSem_Closure x1 x2 x3 x4 x5) ==> closProps_isClos x) /\
      (!y5 y4 y3 y2 y1 x.
         vr x (closSem_Recclosure y1 y2 y3 y4 y5) ==> closProps_isClos x) /\
      (!b1 b2. vr (closSem_Boolv b1) (closSem_Boolv b2) <=> (b1 = b2)) /\
      (vr (closSem_Unit) (closSem_Unit) <=> T)`,
  CHEAT_TAC);;

let simple_state_rel_def = new_definition
  `closProps_simple_state_rel vr sr <=>
     (!s t ptr. FLOOKUP (closSem_state_refs t) ptr = NONE /\ sr s t ==>
                FLOOKUP (closSem_state_refs s) ptr = NONE) /\
     (!w t s ptr.
       FLOOKUP (closSem_state_refs t) ptr = SOME (closSem_ByteArray w) /\ sr
         s t ==>
       FLOOKUP (closSem_state_refs s) ptr = SOME (closSem_ByteArray w)) /\
     (!w (t:('c,'ffi)closSem_state) (s:('d,'ffi)closSem_state) ptr.
       FLOOKUP (closSem_state_refs t) ptr = SOME (closSem_ValueArray w)
         /\ sr s t ==>
       (?w1.
         FLOOKUP (closSem_state_refs s) ptr = SOME (closSem_ValueArray w1)
           /\
         ALL2 vr w1 w)) /\
     (!m v t s ptr.
       FLOOKUP (closSem_state_refs t) ptr = SOME (closSem_Thunk m v) /\ sr s
         t ==>
       (?w.
         FLOOKUP (closSem_state_refs s) ptr = SOME (closSem_Thunk m w) /\
         vr w v)) /\
     (!s t. sr s t ==> closSem_state_ffi s = closSem_state_ffi t /\ FDOM
       (closSem_state_refs s) = FDOM (closSem_state_refs t) /\
                       ALL2 (OPTREL vr) (closSem_state_globals s)
                         (closSem_state_globals t)) /\
     (!f s t.
       sr s t ==> sr (closSem_state_ffi_fupd (K f) s)
                     (closSem_state_ffi_fupd (K f) t)) /\
     (!bs s t p.
       sr s t ==> sr (closSem_state_refs_fupd (K (closSem_state_refs s |+
         (p,closSem_ByteArray bs))) s)
                     (closSem_state_refs_fupd (K (closSem_state_refs t |+
                       (p,closSem_ByteArray bs))) t)) /\
     (!s t p xs ys.
       sr s t /\ ALL2 vr xs ys ==>
       sr (closSem_state_refs_fupd (K (closSem_state_refs s |+
         (p,closSem_ValueArray xs))) s)
          (closSem_state_refs_fupd (K (closSem_state_refs t |+
            (p,closSem_ValueArray ys))) t)) /\
     (!s t p m v w.
       sr s t /\ vr v w ==>
       sr (closSem_state_refs_fupd (K (closSem_state_refs s |+
         (p,closSem_Thunk m v))) s)
          (closSem_state_refs_fupd (K (closSem_state_refs t |+
            (p,closSem_Thunk m w))) t)) /\
     (!s t xs ys.
       sr s t /\ ALL2 (OPTREL vr) xs ys ==>
       sr (closSem_state_globals_fupd (K xs) s)
         (closSem_state_globals_fupd (K ys) t))`;;

let simple_state_rel_ffi = prove
 (`closProps_simple_state_rel vr sr /\ sr s t ==> closSem_state_ffi s =
  closSem_state_ffi t`,
  CHEAT_TAC);;

let simple_state_rel_fdom = prove
 (`closProps_simple_state_rel vr sr /\ sr s t ==> FDOM (closSem_state_refs s)
  = FDOM (closSem_state_refs t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_update_ffi = prove
 (`closProps_simple_state_rel vr sr /\ sr s t ==>
   sr (closSem_state_ffi_fupd (K f) s) (closSem_state_ffi_fupd (K f) t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_update_bytes = prove
 (`closProps_simple_state_rel vr sr /\ sr s t ==>
   sr (closSem_state_refs_fupd (K (closSem_state_refs s |+
     (p,closSem_ByteArray bs))) s)
      (closSem_state_refs_fupd (K (closSem_state_refs t |+
        (p,closSem_ByteArray bs))) t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_update_values = prove
 (`closProps_simple_state_rel vr sr /\ sr s t /\ ALL2 vr xs ys ==>
   sr (closSem_state_refs_fupd (K (closSem_state_refs s |+
     (p,closSem_ValueArray xs))) s)
      (closSem_state_refs_fupd (K (closSem_state_refs t |+
        (p,closSem_ValueArray ys))) t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_update_thunks = prove
 (`closProps_simple_state_rel vr sr /\ sr s t /\ vr v w ==>
   sr (closSem_state_refs_fupd (K (closSem_state_refs s |+ (p,closSem_Thunk
     m v))) s)
      (closSem_state_refs_fupd (K (closSem_state_refs t |+
        (p,closSem_Thunk m w))) t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_update_globals = prove
 (`closProps_simple_state_rel vr sr /\ sr s t /\ ALL2 (OPTREL vr) xs ys ==>
   sr (closSem_state_globals_fupd (K xs) s) (closSem_state_globals_fupd (K
     ys) t)`,
  CHEAT_TAC);;

(* [local] *)
let simple_state_rel_get_global = prove
 (`closProps_simple_state_rel vr sr /\ sr s t /\ get_global n
  (closSem_state_globals t) = x ==>
   (match x with NONE -> get_global n (closSem_state_globals s) = NONE
   | SOME NONE -> get_global n (closSem_state_globals s) = SOME NONE
   | SOME (SOME y) -> (?x. get_global n (closSem_state_globals s) = SOME
     (SOME x) /\ vr x y))`,
  CHEAT_TAC);;

let list_to_v_INJ = prove
 (`!xs ys.
    closSem_list_to_v xs = closSem_list_to_v ys <=>
    xs = ys`,
  CHEAT_TAC);;
add_simp list_to_v_INJ;;

(* [local] *)
let isClos_IMP_v_to_list_NONE = prove
 (`closProps_isClos x ==> closSem_v_to_list x = NONE`,
  CHEAT_TAC);;

(* [local] *)
let v_rel_to_list_ByteVector = prove
 (`closProps_simple_val_rel vr ==>
   (!lv x.
     vr x lv ==>
     (!wss. (closSem_v_to_list x = SOME (MAP closSem_ByteVector wss) <=>
            closSem_v_to_list lv = SOME (MAP closSem_ByteVector wss))))`,
  CHEAT_TAC);;

(* [local] *)
let v_rel_to_list_byte1 = prove
 (`closProps_simple_val_rel vr ==>
   (!y x.
     vr x y ==>
     (!ns. (closSem_v_to_list x = SOME (MAP (closSem_Number o (&)) ns)) <=>
          (closSem_v_to_list y = SOME (MAP (closSem_Number o (&)) ns))))`,
  CHEAT_TAC);;

(* [local] *)
let v_rel_to_list_byte2 = prove
 (`closProps_simple_val_rel vr ==>
   (!y x.
     vr x y ==>
     (!ns. (closSem_v_to_list x = SOME (MAP (closSem_Number o (&)) ns) /\
           ALL (\n. n < 256) ns) <=>
          (closSem_v_to_list y = SOME (MAP (closSem_Number o (&)) ns) /\
           ALL (\n. n < 256) ns)))`,
  CHEAT_TAC);;

(* [local] *)
let v_to_list_SOME = prove
 (`closProps_simple_val_rel vr ==>
   (!y ys x.
     vr x y /\ closSem_v_to_list y = SOME ys ==>
     (?xs. ALL2 vr xs ys /\ closSem_v_to_list x = SOME xs))`,
  CHEAT_TAC);;

(* [local] *)
let v_to_list_NONE = prove
 (`closProps_simple_val_rel vr ==>
   (!y x. vr x y /\ closSem_v_to_list y = NONE ==>
         closSem_v_to_list x = NONE)`,
  CHEAT_TAC);;

(* v_rel_do_eq[local] *)
let closProps_v_rel_do_eq = prove
 (`closProps_simple_val_rel vr ==>
   (!y1 y2 x1 x2.
     vr x1 y1 /\ vr x2 y2 ==>
     closSem_do_eq x1 x2 = closSem_do_eq y1 y2) /\
   (!y1 y2 x1 x2.
     ALL2 vr x1 y1 /\ ALL2 vr x2 y2 ==>
     closSem_do_eq_list x1 x2 = closSem_do_eq_list y1 y2)`,
  CHEAT_TAC);;

let simple_state_rel_FLOOKUP_refs_IMP = prove
 (`closProps_simple_state_rel vr sr /\ sr s t /\
    FLOOKUP (closSem_state_refs t) p = x ==>
    (match x with NONE -> FLOOKUP (closSem_state_refs s) p = NONE
    | SOME (closSem_ByteArray bs) -> FLOOKUP (closSem_state_refs s) p = SOME
      (closSem_ByteArray bs)
    | SOME (closSem_ValueArray vs) ->
        (?xs. FLOOKUP (closSem_state_refs s) p = SOME (closSem_ValueArray
          xs) /\ ALL2 vr xs vs)
    | SOME (closSem_Thunk m w) ->
        (?v. FLOOKUP (closSem_state_refs s) p = SOME (closSem_Thunk m v)
          /\ vr v w))`,
  CHEAT_TAC);;

(* [local] *)
let refs_ffi_lemma = prove
 (`(closSem_state_ffi_fupd (K ffi') (closSem_state_refs_fupd (K refs')
  (s:('c,'ffi)closSem_state))) =
   (closSem_state_ffi_fupd (K ffi') (closSem_state_refs_fupd (K refs') s))`,
  CHEAT_TAC);;

let simple_val_rel_list = prove
 (`!x x1 xs vr.
     closProps_simple_val_rel vr /\
     vr x x1 /\
     closSem_v_to_list x1 = SOME xs ==>
     (?xs1.
     vr (closSem_list_to_v xs1) (closSem_list_to_v xs) /\
     closSem_v_to_list x = SOME xs1)`,
  CHEAT_TAC);;

let simple_val_rel_APPEND = prove
 (`!xs1 ys1 xs2 ys2 vr.
   closProps_simple_val_rel vr /\
   vr (closSem_list_to_v xs1) (closSem_list_to_v xs2) /\
   vr (closSem_list_to_v ys1) (closSem_list_to_v ys2) ==>
   vr (closSem_list_to_v (APPEND xs1 ys1)) (closSem_list_to_v (APPEND xs2
     ys2))`,
  CHEAT_TAC);;

let vr_list_NONE = prove
 (`!x x1 vr.
   closProps_simple_val_rel vr /\
   vr x x1 /\
   closSem_v_to_list x1 = NONE ==>
   closSem_v_to_list x = NONE`,
  CHEAT_TAC);;

let vr_list_to_v = prove
 (`!xs vys.
   closProps_simple_val_rel vr ==>
   vr vys (closSem_list_to_v xs) = (?ys. vys = (closSem_list_to_v ys)
     /\ ALL2 vr ys xs)`,
  CHEAT_TAC);;

(*TODO move to semanticPrimitivesProps*)
(* [local] *)
let result_rel_Rval2 = prove
 (`semanticPrimitivesProps_result_rel R1 R2 r (Rval v) = (?v'. (r = Rval v')
  /\ R1 v' v)`,
  CHEAT_TAC);;
add_simp result_rel_Rval2;;

(*TODO upstream to HOL*)
(* [local] *)
let PAIR_REL_SIMP = prove
 (`(((RPROD R1 R2) n (c,d)) <=> (?x y. n = (x,y) /\ R1 x c /\ R2 y d)) /\
   (((RPROD R1 R2) (a,b) m) <=> (?x y. m = (x,y) /\ R1 a x /\ R2 b y))`,
  CHEAT_TAC);;
add_simp PAIR_REL_SIMP;;

(*TODO remove once its in Typebase and automatically
 simp*)
(* HOL4 closPropsScript.sml:2294-2296: ML code, not ported *)
(* HOL4 closPropsScript.sml:2297: HOL4 computes this statement *)
(* [local] *)
let v_case_const = prove
 (`(match (x:closSem_v) with closSem_Number i -> (y:'a) | closSem_Word64 c ->
  y | closSem_Block n l -> y | closSem_ByteVector l2 -> y | closSem_RefPtr b
  n -> y | closSem_Closure o' l l0 n e -> y | closSem_Recclosure o' l l0 l1 n
  -> y) = y`,
  CHEAT_TAC);;
add_simp v_case_const;;
(* HOL4 closPropsScript.sml:2298: HOL4 computes this statement *)
(* [local] *)
let option_case_const = prove
 (`(match (x1:'a option) with NONE -> (y:'b) | SOME x -> y) = y`,
  CHEAT_TAC);;
add_simp option_case_const;;
(* HOL4 closPropsScript.sml:2299: HOL4 computes this statement *)
(* [local] *)
let list_case_const = prove
 (`(match (x:'a list) with [] -> (y:'b) | (CONS h t) -> y) = y`,
  CHEAT_TAC);;
add_simp list_case_const;;

let LIST_REL_REFL_EVERY = prove
 (`!l.
   ALL2 R l l <=> ALL (\x. R x x) l`,
  CHEAT_TAC);;

let POS_INT_EQ_NUM = prove
 (`(&0) <= (i:int) <=> (?n. i = &n)`,
  CHEAT_TAC);;

let simple_val_rel_Boolv = prove
 (`closProps_simple_val_rel vr ==>
   (vr (closSem_Boolv b) v1 ==> v1 = closSem_Boolv b) /\
   (vr v1 (closSem_Boolv b) ==> v1 = closSem_Boolv b)`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:2325: ML code, not ported *)
let simple_val_rel_do_app_rev = prove
 (`closProps_simple_val_rel vr /\ closProps_simple_state_rel vr sr ==>
   sr s (t:('c,'ffi)closSem_state) /\ ALL2 vr xs ys ==>
   (match closSem_do_app opp ys t with Rerr err2 -> (?err1. closSem_do_app
     opp xs s = Rerr err1 /\
                          exc_rel vr err1 err2)
   | Rval (y,t1) -> (?x s1. vr x y /\ sr s1 t1 /\
                           closSem_do_app opp xs s = Rval (x,s1)))`,
  CHEAT_TAC);;

let simple_val_rel_do_app = prove
 (`closProps_simple_val_rel vr /\ closProps_simple_state_rel vr sr ==>
    sr s (t:('c,'ffi)closSem_state) /\ ALL2 vr xs ys ==>
    (match closSem_do_app opp xs s with Rerr err1 -> (?err2. closSem_do_app
      opp ys t = Rerr err2 /\
                           exc_rel vr err1 err2)
    | Rval (x,s1) -> (?y t1. vr x y /\ sr s1 t1 /\
                            closSem_do_app opp ys t = Rval (y,t1)))`,
  CHEAT_TAC);;

(* generic do_install compile proof *)
let simple_compile_state_rel_def = new_definition
  `simple_compile_state_rel vr sr comp cr <=>
     closProps_simple_state_rel vr sr /\
     (!(s:('c,'ffi)closSem_state) (t:('c,'ffi)closSem_state).
         sr s t ==> closSem_state_clock
         t = closSem_state_clock s /\ closSem_state_compile s = pure_cc comp
           (closSem_state_compile t) /\ closSem_state_compile_oracle
         t = pure_co comp o closSem_state_compile_oracle s /\
         (!n exps res p aux. SND (closSem_state_compile_oracle s n) =
           (p,aux) ==>
             comp (p,aux) = (exps,res) ==>
             res = [] /\ LENGTH exps = LENGTH p /\ cr p exps) /\
         (!n. SND (SND (closSem_state_compile_oracle s n)) = []) /\
         (!n. sr (closSem_state_code_fupd (K (closSem_state_code s))
           (closSem_state_compile_oracle_fupd (K
                         (misc_shift_seq 1 (closSem_state_compile_oracle
                           s))) (closSem_state_clock_fupd (K n) s)))
              (closSem_state_code_fupd (K (closSem_state_code t))
                (closSem_state_compile_oracle_fupd (K
                         (misc_shift_seq 1 (closSem_state_compile_oracle
                           t))) (closSem_state_clock_fupd (K n) t)))))`;;

let simple_val_rel_v_to_bytes = prove
 (`closProps_simple_val_rel vr /\ vr x y ==> closSem_v_to_bytes x =
  closSem_v_to_bytes y`,
  CHEAT_TAC);;

let simple_val_rel_Word64_left = prove
 (`closProps_simple_val_rel vr ==> (!x w. vr (closSem_Word64 w) x = (x =
  closSem_Word64 w))`,
  CHEAT_TAC);;

let val_rel_to_words_lemma = prove
 (`closProps_simple_val_rel vr ==> (!xs ys. ALL2 vr xs ys ==>
     (!ns. (xs = MAP closSem_Word64 ns) = (ys = MAP closSem_Word64 ns)))`,
  CHEAT_TAC);;

let simple_val_rel_v_to_words = prove
 (`!x y. closProps_simple_val_rel vr /\ vr x y ==> closSem_v_to_words x =
  closSem_v_to_words y`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:2726: ML code, not ported *)

(* HOL4 closPropsScript.sml:2728: ML code, not ported *)
  (* CASE_TAC restricted to a particular type. Works in the proof below,
     but needs more code from BasicProvers to be robust. *)
(* HOL4 closPropsScript.sml:2731-2736: a proof *)

let simple_val_rel_do_install = prove
 (`!comp. closProps_simple_val_rel vr /\ simple_compile_state_rel vr sr comp cr
  ==>
     sr s (t:('c,'ffi)closSem_state) /\ ALL2 vr xs ys ==>
     (match closSem_do_install xs s with (Rerr err1,s1) -> (?err2 t1.
       closSem_do_install ys t = (Rerr err2,t1) /\
                             exc_rel vr err1 err2 /\ sr s1 t1)
       | (Rval exps1,s1) -> (?exps2 t1. sr s1 t1 /\ (~(exps1 = [])) /\
                              cr exps1 exps2 /\
                              closSem_do_install ys t = (Rval exps2,t1)))`,
  CHEAT_TAC);;

(* after do_install evaluate uses the LAST element, and this helps *)
(* FIXME move *)
let LIST_REL_LAST = prove
 (`!P. ALL2 P xs ys /\ (~(xs = [])) ==> P (LAST xs) (LAST ys)`,
  CHEAT_TAC);;

(* a generic semantics preservation lemma *)

(* FST_EQ_LEMMA[local] *)
let closProps_FST_EQ_LEMMA = prove
 (`FST x = y <=> (?y1. x = (y,y1))`,
  CHEAT_TAC);;

let initial_state_max_app = prove
 (`closSem_state_max_app
      (closSem_initial_state ffi max_app code co cc k) = max_app`,
  CHEAT_TAC);;
add_simp initial_state_max_app;;

let eval_sim_def = new_definition
  `closProps_eval_sim ffi max_app code1 co1 cc1 es1 code2 co2 cc2 es2 rel
  allow_fail =
     (!k res1 s2.
       closSem_evaluate (es1,[],closSem_initial_state ffi max_app code1 co1
         cc1 k) = (res1,s2) /\
       (allow_fail \/ ~(res1 = Rerr (Rabort Rtype_error))) /\
       rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
       (?ck res2 t2.
         closSem_evaluate (es2,[],
           closSem_initial_state ffi max_app code2 co2 cc2 (k + ck)) =
             (res2,t2) /\
         semanticPrimitivesProps_result_rel (\x y. T) (\x y. T) res1 res2
           /\ closSem_state_ffi s2 = closSem_state_ffi t2))`;;

(* HOL4 closPropsScript.sml:2800-2804: ML code, not ported *)

(* [local] *)
let initial_state_with_clock = prove
 (`(closSem_state_clock_fupd (K (closSem_state_clock
     (closSem_initial_state ffi ma code co cc k) + ck))
       (closSem_initial_state ffi ma code co cc k)) =
   closSem_initial_state ffi ma code co cc (k + ck)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let IMP_semantics_eq = prove
 (cake_as_vars (fun () ->
    `closProps_eval_sim ffi max_app code1 co1 cc1 es1 code2 co2 cc2 es2 rel F
  /\ ~(closSem_semantics (ffi:'ffi ffi_state) max_app code1 co1 cc1 es1 =
  ffi_Fail) ==>
     rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
     closSem_semantics ffi max_app code2 co2 cc2 es2 =
     closSem_semantics ffi max_app code1 co1 cc1 es1`),
  CHEAT_TAC);;

let IMP_semantics_eq_no_fail = prove
 (`closProps_eval_sim ffi max_app code1 co1 cc1 es1 code2 co2 cc2 es2 rel T ==>
   rel code1 co1 cc1 es1 code2 co2 cc2 es2 ==>
   closSem_semantics ffi max_app code2 co2 cc2 es2 =
   closSem_semantics ffi max_app code1 co1 cc1 es1`,
  CHEAT_TAC);;

let closProps_adj_orac_rel_def = new_definition
  `closProps_adj_orac_rel cc f s1 s2 <=>
      (!n x y. closSem_state_compile_oracle s1 n = (x,y) ==>
         OPTION_MAP (I ## (I ## f)) (closSem_state_compile s1 x y) = cc (f
           x) y) /\
      s2 = mk_closSem_state (closSem_state_globals s1)
        (closSem_state_refs s1) (closSem_state_ffi s1) (closSem_state_clock
        s1) cc ((f ## I) o closSem_state_compile_oracle s1)
        (closSem_state_code s1) (closSem_state_max_app s1)`;;

(* do_install_adj_orac *)
let closProps_do_install_adj_orac = prove
 (`closSem_do_install xs z1 = (r,s1) /\
   closProps_adj_orac_rel cc f z1 z2 /\ ~(r = Rerr (Rabort Rtype_error)) ==>
   (?s2.
     closSem_do_install xs z2 = (r,s2) /\
     closProps_adj_orac_rel cc f s1 s2)`,
  CHEAT_TAC);;

(* [local] *)
let do_app_lemma_simp = prove
 (`(exc_rel (=) err1 err2 <=> err1 = err2) /\
     ALL2 (=) xs xs /\
     closProps_simple_state_rel (=) (closProps_adj_orac_rel cc f) /\
     closProps_simple_val_rel (=)`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:3178-3184: ML code, not ported *)

let do_app_adj_orac_Rerr = prove
 (`!op xs s1 s2 r.
    closSem_do_app op xs s1 = Rerr r /\
    closProps_adj_orac_rel cc f s1 s2 ==>
    closSem_do_app op xs s2 = Rerr r`,
  CHEAT_TAC);;

let do_app_adj_orac_Rval = prove
 (`!op xs s1 s2 r z1.
    closSem_do_app op xs s1 = Rval (r,z1) /\
    closProps_adj_orac_rel cc f s1 s2 ==>
    (?z2.
    closSem_do_app op xs s2 = Rval (r,z2) /\
    closProps_adj_orac_rel cc f z1 z2)`,
  CHEAT_TAC);;

(* evaluate_adj_orac *)
let closProps_evaluate_adj_orac = prove
 (`(!p (z1) r s1 s2 (z2).
    closSem_evaluate p = (r,s1) /\
    SND (SND p) = z1 /\ ~(r = Rerr (Rabort Rtype_error)) /\
    closProps_adj_orac_rel cc f z1 z2 ==>
    (?s2.
    closSem_evaluate (FST p,FST (SND p),z2) = (r,s2) /\
    closProps_adj_orac_rel cc f s1 s2)) /\
   (!w x y (z1) r s1 s2 (z2).
    evaluate_app w x y z1 = (r,s1) /\ ~(r = Rerr (Rabort Rtype_error)) /\
    closProps_adj_orac_rel cc f z1 z2 ==>
    (?s2.
    evaluate_app w x y z2 = (r,s2) /\
    closProps_adj_orac_rel cc f s1 s2))`,
  CHEAT_TAC);;

let semantics_adj_orac = prove
 (`~(closSem_semantics ffi max_app code co cc_x es = ffi_Fail) /\
      (co_x = (f ## I) o co) /\
      (!n x y. co n = (x,y) ==> cc (f x) y = OPTION_MAP (I ## (I ## f))
        (cc_x x y)) ==>
      closSem_semantics ffi max_app code co_x cc es =
      closSem_semantics ffi max_app code co cc_x es`,
  CHEAT_TAC);;

let semantics_CURRY_I_gen = prove
 (`(!n x y. co n = (x,y) ==> cc_x x y = state_cc (CURRY I) cc x y) ==>
  ~(closSem_semantics ffi max_app code co cc_x es = ffi_Fail) ==>
   closSem_semantics ffi max_app code (state_co (CURRY I) co) cc es =
   closSem_semantics ffi max_app code co cc_x es`,
  CHEAT_TAC);;

(* semantics_CURRY_I *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let closProps_semantics_CURRY_I = prove
 (cake_as_vars (fun () ->
    `~(closSem_semantics ffi max_app code co (state_cc (CURRY I) cc) es =
  ffi_Fail) ==>
        closSem_semantics ffi max_app code (state_co (CURRY I) co) cc es =
        closSem_semantics ffi max_app code co (state_cc (CURRY I) cc) es`),
  CHEAT_TAC);;

let semantics_nil = prove
 (`closSem_semantics ffi maxapp code co cc [] = ffi_Terminate ffi_Success
  (ffi_state_io_events ffi)`,
  CHEAT_TAC);;
add_simp semantics_nil;;

let find_code_SUBMAP = prove
 (`closSem_find_code dest vs code1 = SOME p /\ code1 SUBMAP code2 ==>
   closSem_find_code dest vs code2 = SOME p`,
  CHEAT_TAC);;

let SUBMAP_rel_def = new_definition
  `SUBMAP_rel z1 z2 <=>
     z2 = closSem_state_code_fupd (K (closSem_state_code z2)) z1
       /\ closSem_state_code z1 SUBMAP closSem_state_code z2 /\
     oracle_monotonic (set_of_list o MAP FST o SND o SND) (<)
         (FDOM (closSem_state_code z2)) (closSem_state_compile_oracle z1)`;;

let find_code_SUBMAP_rel = prove
 (`closSem_find_code dest vs (closSem_state_code s1) = SOME p /\ SUBMAP_rel s1
  s2 ==>
   closSem_find_code dest vs (closSem_state_code s2) = SOME p`,
  CHEAT_TAC);;

let SUBMAP_rel_EX = prove
 (`SUBMAP_rel z1 z2 ==> (?code. z2 = closSem_state_code_fupd (K code) z1
  /\ closSem_state_code z1 SUBMAP code)`,
  CHEAT_TAC);;

let do_install_SUBMAP = prove
 (`closSem_do_install xs z1 = (r,s1) /\ ~(r = Rerr (Rabort Rtype_error)) /\
   SUBMAP_rel z1 z2 ==>
   (?s2. closSem_do_install xs z2 = (r,s2) /\ SUBMAP_rel s1 s2)`,
  CHEAT_TAC);;

(* do_app_lemma_simp[local] *)
let closProps_do_app_lemma_simp = prove
 (`(exc_rel (=) err1 err2 <=> err1 = err2) /\
   ALL2 (=) xs xs /\
   closProps_simple_state_rel (=) SUBMAP_rel /\
   closProps_simple_val_rel (=)`,
  CHEAT_TAC);;

(* HOL4 closPropsScript.sml:3396-3402: ML code, not ported *)

let do_app_SUBMAP_Rerr = prove
 (`!op xs s1 s2 r.
    closSem_do_app op xs s1 = Rerr r /\
    SUBMAP_rel s1 s2 ==>
    closSem_do_app op xs s2 = Rerr r`,
  CHEAT_TAC);;

let do_app_SUBMAP_Rval = prove
 (`!op xs s1 s2 r z1.
    closSem_do_app op xs s1 = Rval (r,z1) /\
    SUBMAP_rel s1 s2 ==>
    (?z2.
    closSem_do_app op xs s2 = Rval (r,z2) /\
    SUBMAP_rel z1 z2)`,
  CHEAT_TAC);;

(* [local] *)
let SUBMAP_refs_clocks_eqs = prove
 (`SUBMAP_rel s1 s2 ==> closSem_state_refs s1 = closSem_state_refs s2
  /\ closSem_state_clock s1 = closSem_state_clock s2`,
  CHEAT_TAC);;

(* [local] *)
let SUBMAP_dec_clock = prove
 (`SUBMAP_rel s1 s2 ==> SUBMAP_rel (closSem_dec_clock 1 s1)
  (closSem_dec_clock 1 s2)`,
  CHEAT_TAC);;

let evaluate_code_SUBMAP = prove
 (`(!p x y (z1:('c,'ffi)closSem_state) r s1 s2 (z2:('c,'ffi)closSem_state).
    p = (x,y,z1) /\
    closSem_evaluate (x,y,z1) = (r,s1) /\ ~(r = Rerr (Rabort Rtype_error))
      /\
    SUBMAP_rel z1 z2 ==>
    (?s2.
    closSem_evaluate (x,y,z2) = (r,s2) /\
    SUBMAP_rel s1 s2)) /\
   (!w x y (z1:('c,'ffi)closSem_state) r s1 s2 (z2:('c,'ffi)closSem_state).
    evaluate_app w x y z1 = (r,s1) /\ ~(r = Rerr (Rabort Rtype_error)) /\
    SUBMAP_rel z1 z2 ==>
    (?s2.
    evaluate_app w x y z2 = (r,s2) /\
    SUBMAP_rel s1 s2))`,
  CHEAT_TAC);;

(* the clauses in three quotations: es is (exp list), ((num # exp) list) and
   (_#_)list, which one quotation cannot typecheck *)
let obeys_max_app_def,obeys_max_app_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(obeys_max_app m (clos_Var _ _) <=> T) /\
    (obeys_max_app m (clos_If _ e1 e2 e3) <=> obeys_max_app m e1
    /\ obeys_max_app m e2 /\ obeys_max_app m e3) /\
    (obeys_max_app m (clos_Let _ es e) <=> ALL (obeys_max_app m) es
    /\ obeys_max_app m e) /\
    (obeys_max_app m (clos_Raise _ e) <=> obeys_max_app m e) /\
    (obeys_max_app m (clos_Handle _ e1 e2) <=> obeys_max_app m e1
    /\ obeys_max_app m e2) /\
    (obeys_max_app m (clos_Tick _ e) <=> obeys_max_app m e) /\
    (obeys_max_app m (clos_Call _ _ _ es) <=> ALL (obeys_max_app m) es) /\
    (obeys_max_app m (clos_App _ _ e es) <=> LENGTH es <= m /\ obeys_max_app
    m e /\ ALL (obeys_max_app m) es) /\
    (obeys_max_app m (clos_Fn _ _ _ _ e) <=> obeys_max_app m e)`;
   `obeys_max_app m (clos_Letrec _ _ _ es e) <=> ALL (obeys_max_app m) (MAP
    SND es) /\ obeys_max_app m e`;
   `obeys_max_app m (clos_Op _ _ es) <=> ALL (obeys_max_app m) es`];;

(* HOL4 closPropsScript.sml:3562-3564: HOL4 computes this statement *)
(* obeys_max_app_def[compute,allow_rebind] *)
let closProps_obeys_max_app_def = prove
 (`obeys_max_app (m:num) (clos_Var (v0:tra) (v1:num)) /\ (obeys_max_app m
  (clos_If (v2:tra) (e1:clos_exp) (e2:clos_exp) (e3:clos_exp)) <=>
  obeys_max_app m e1 /\ obeys_max_app m e2 /\ obeys_max_app m e3)
  /\ (obeys_max_app m (clos_Let (v3:tra) (es:clos_exp list) (e:clos_exp)) <=>
  ALL (obeys_max_app m) es /\ obeys_max_app m e) /\ (obeys_max_app m
  (clos_Raise (v4:tra) e) <=> obeys_max_app m e) /\ (obeys_max_app m
  (clos_Handle (v5:tra) e1 e2) <=> obeys_max_app m e1 /\ obeys_max_app m e2)
  /\ (obeys_max_app m (clos_Tick (v6:tra) e) <=> obeys_max_app m e)
  /\ (obeys_max_app m (clos_Call (v7:tra) (v8:num) (v9:num) es) <=> ALL
  (obeys_max_app m) es) /\ (obeys_max_app m (clos_App (v10:tra) (v11:num
  option) e es) <=> LENGTH es <= m /\ obeys_max_app m e /\ ALL (obeys_max_app
  m) es) /\ (obeys_max_app m (clos_Fn (v12:mlstring) (v13:num option)
  (v14:(num list) option) (v15:num) e) <=> obeys_max_app m e)
  /\ (obeys_max_app m (clos_Letrec (v16:mlstring list) (v17:num option)
  (v18:(num list) option) (es1:(num#clos_exp) list) e) <=> ALL (obeys_max_app
  m) (MAP SND es1) /\ obeys_max_app m e) /\ (obeys_max_app m (clos_Op
  (v19:tra) (v20:clos_op) es) <=> ALL (obeys_max_app m) es)`,
  CHEAT_TAC);;
add_simp closProps_obeys_max_app_def;;

(* the clauses in three quotations: es is (exp list), ((num # exp) list) and
   (_#_)list, which one quotation cannot typecheck *)
let no_Labels_def,no_Labels_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(no_Labels (clos_Var _ _) <=> T) /\
    (no_Labels (clos_If _ e1 e2 e3) <=> no_Labels e1 /\ no_Labels e2
    /\ no_Labels e3) /\
    (no_Labels (clos_Let _ es e) <=> ALL no_Labels es /\ no_Labels e) /\
    (no_Labels (clos_Raise _ e) <=> no_Labels e) /\
    (no_Labels (clos_Handle _ e1 e2) <=> no_Labels e1 /\ no_Labels e2) /\
    (no_Labels (clos_Tick _ e) <=> no_Labels e) /\
    (no_Labels (clos_Call _ _ _ es) <=> ALL no_Labels es) /\
    (no_Labels (clos_App _ _ e es) <=> no_Labels e /\ ALL no_Labels es) /\
    (no_Labels (clos_Fn _ _ _ _ e) <=> no_Labels e)`;
   `no_Labels (clos_Letrec _ _ _ es e) <=> ALL no_Labels (MAP SND es)
    /\ no_Labels e`;
   `no_Labels (clos_Op _ op es) <=> (!n. ~(op = clos_Label n)) /\ ALL
    no_Labels es`];;

(* HOL4 closPropsScript.sml:3586-3588: HOL4 computes this statement *)
(* no_Labels_def[compute,allow_rebind] *)
let closProps_no_Labels_def = prove
 (`no_Labels (clos_Var (v0:tra) (v1:num)) /\ (no_Labels (clos_If (v2:tra)
  (e1:clos_exp) (e2:clos_exp) (e3:clos_exp)) <=> no_Labels e1 /\ no_Labels e2
  /\ no_Labels e3) /\ (no_Labels (clos_Let (v3:tra) (es:clos_exp list)
  (e:clos_exp)) <=> ALL no_Labels es /\ no_Labels e) /\ (no_Labels
  (clos_Raise (v4:tra) e) <=> no_Labels e) /\ (no_Labels (clos_Handle
  (v5:tra) e1 e2) <=> no_Labels e1 /\ no_Labels e2) /\ (no_Labels (clos_Tick
  (v6:tra) e) <=> no_Labels e) /\ (no_Labels (clos_Call (v7:tra) (v8:num)
  (v9:num) es) <=> ALL no_Labels es) /\ (no_Labels (clos_App (v10:tra)
  (v11:num option) e es) <=> no_Labels e /\ ALL no_Labels es) /\ (no_Labels
  (clos_Fn (v12:mlstring) (v13:num option) (v14:(num list) option) (v15:num)
  e) <=> no_Labels e) /\ (no_Labels (clos_Letrec (v16:mlstring list) (v17:num
  option) (v18:(num list) option) (es1:(num#clos_exp) list) e) <=> ALL
  no_Labels (MAP SND es1) /\ no_Labels e) /\ (no_Labels (clos_Op (v19:tra)
  (op:clos_op) es) <=> (!(n:num). ~(op = clos_Label n)) /\ ALL no_Labels es)`,
  CHEAT_TAC);;
add_simp closProps_no_Labels_def;;

let app_call_dests_def,app_call_dests_ind = assume_definition_rec
  "termination (CHEAT_TAC)"
  `(app_call_dests opt [] = {}) /\
   (app_call_dests opt (CONS x (CONS y xs)) =
         let c1 = app_call_dests opt [x] in
         let c2 = app_call_dests opt (CONS y xs) in
           c1 UNION c2) /\
   (app_call_dests opt [clos_Var _ v] = {}) /\
   (app_call_dests opt [clos_If _ x1 x2 x3] =
         let c1 = app_call_dests opt [x1] in
         let c2 = app_call_dests opt [x2] in
         let c3 = app_call_dests opt [x3] in
           c1 UNION c2 UNION c3) /\
   (app_call_dests opt [clos_Let _ xs x2] =
         let c1 = app_call_dests opt xs in
         let c2 = app_call_dests opt [x2] in
           c1 UNION c2) /\
   (app_call_dests opt [clos_Raise _ x1] =
         app_call_dests opt [x1]) /\
   (app_call_dests opt [clos_Tick _ x1] =
         app_call_dests opt [x1]) /\
   (app_call_dests opt [clos_Op _ op xs] =
         app_call_dests opt xs) /\
   (app_call_dests opt [clos_App _ loc_opt x1 xs] =
         let ll = (if opt = SOME T then {} else match loc_opt with SOME n
             -> {n} | _ -> {}) in
         let c1 = app_call_dests opt [x1] in
         let c2 = app_call_dests opt xs in
             ll UNION c1 UNION c2) /\
   (app_call_dests opt [clos_Fn _ loc_opt vs num_args x1] =
         let c1 = app_call_dests opt [x1] in c1) /\
   (app_call_dests opt [clos_Letrec _ loc_opt vs fns x1] =
         let c1 = app_call_dests opt (MAP SND fns) in
         let c2 = app_call_dests opt [x1] in
         c1 UNION c2) /\
   (app_call_dests opt [clos_Handle _ x1 x2] =
         let c1 = app_call_dests opt [x1] in
         let c2 = app_call_dests opt [x2] in
           c1 UNION c2) /\
   (app_call_dests opt [clos_Call _ ticks dest xs] =
         if opt = SOME F then app_call_dests opt xs else dest INSERT
             app_call_dests opt xs)`;;

(* [compute,allow_rebind] *)
let closProps_app_call_dests_def = app_call_dests_def;;
add_simp closProps_app_call_dests_def;;

(* HOL4 closPropsScript.sml:3639: the overload call_dests, which the port
   expands *)
(* HOL4 closPropsScript.sml:3640: the overload app_dests, which the port
   expands *)
(* HOL4 closPropsScript.sml:3641: the overload any_dests, which the port
   expands *)

(* HOL4 closPropsScript.sml:3643: ML code, not ported *)

let app_call_dests_cons = prove
 (`!y x. app_call_dests opt (CONS x y) =
         app_call_dests opt [x] UNION app_call_dests opt y`,
  CHEAT_TAC);;

let any_dest_cons = CAKE_INST [`NONE`,`opt`] app_call_dests_cons;;
let call_dest_cons = CAKE_INST [`SOME T`,`opt`] app_call_dests_cons;;
let app_dest_cons = CAKE_INST [`SOME F`,`opt`] app_call_dests_cons;;

let app_call_dests_append = prove
 (`!l1 l2. app_call_dests opt (APPEND l1 l2) =
           app_call_dests opt l1 UNION app_call_dests opt l2`,
  CHEAT_TAC);;

let any_dest_append = CAKE_INST [`NONE`,`opt`] app_call_dests_append;;
let call_dest_append = CAKE_INST [`SOME T`,`opt`] app_call_dests_append;;
let app_dest_append = CAKE_INST [`SOME F`,`opt`] app_call_dests_append;;

let app_call_dests_map = prove
 (`!ls. app_call_dests opt (MAP f ls) =
        UNIONS (set_of_list (MAP (\x. app_call_dests opt [f x]) ls))`,
  CHEAT_TAC);;

let any_dests_call_dests_app_dests = prove
 (`!xs. (app_call_dests NONE) xs = (app_call_dests (SOME T)) xs UNION
  (app_call_dests (SOME F)) xs`,
  CHEAT_TAC);;

(* the clauses in 4 quotations: es is (exp list), ((num # exp) list) and
   (_#_)list; l is num and (num option), which one quotation cannot typecheck
   *)
let closProps_get_code_labels_def,closProps_get_code_labels_ind =
  assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(closProps_get_code_labels (clos_Var _ _) = {}) /\
    (closProps_get_code_labels (clos_If _ e1 e2 e3) =
        closProps_get_code_labels e1 UNION
        closProps_get_code_labels e2 UNION
        closProps_get_code_labels e3) /\
    (closProps_get_code_labels (clos_Let _ es e) =
        UNIONS (set_of_list (MAP closProps_get_code_labels es)) UNION
        closProps_get_code_labels e) /\
    (closProps_get_code_labels (clos_Raise _ e) = closProps_get_code_labels
    e) /\
    (closProps_get_code_labels (clos_Handle _ e1 e2) =
        closProps_get_code_labels e1 UNION
        closProps_get_code_labels e2) /\
    (closProps_get_code_labels (clos_Tick _ e) = closProps_get_code_labels e)
      /\
    (closProps_get_code_labels (clos_Call _ _ l es) =
        {l} UNION UNIONS (set_of_list (MAP closProps_get_code_labels
            es)))`;
   `(closProps_get_code_labels (clos_App _ l e es) =
        (match l with NONE -> {} | SOME n -> {n}) UNION
        closProps_get_code_labels e UNION
        UNIONS (set_of_list (MAP closProps_get_code_labels es))) /\
    (closProps_get_code_labels (clos_Fn _ l _ _ e) =
       (match l with NONE -> {} | SOME n -> {n}) UNION
       closProps_get_code_labels e)`;
   `closProps_get_code_labels (clos_Letrec _ l _ es e) =
       (match l with NONE -> {} | SOME n ->
         IMAGE (\k. n + 2 * k) (count (LENGTH es))) UNION
        closProps_get_code_labels e UNION
        UNIONS (set_of_list (MAP closProps_get_code_labels (MAP SND
            es)))`;
   `closProps_get_code_labels (clos_Op _ op es) =
        UNIONS (set_of_list (MAP closProps_get_code_labels es)) UNION
        assign_get_code_label op`];;

(* HOL4 closPropsScript.sml:3733-3735: HOL4 computes this statement *)
(* get_code_labels_def[compute,allow_rebind] *)
let closProps_get_code_labels_def = prove
 (`closProps_get_code_labels (clos_Var (v0:tra) (v1:num)) = EMPTY
  /\ closProps_get_code_labels (clos_If (v2:tra) (e1:clos_exp) (e2:clos_exp)
  (e3:clos_exp)) = closProps_get_code_labels e1 UNION
  closProps_get_code_labels e2 UNION closProps_get_code_labels e3
  /\ closProps_get_code_labels (clos_Let (v3:tra) (es:clos_exp list)
  (e:clos_exp)) = UNIONS (set_of_list (MAP closProps_get_code_labels es))
  UNION closProps_get_code_labels e /\ closProps_get_code_labels (clos_Raise
  (v4:tra) e) = closProps_get_code_labels e /\ closProps_get_code_labels
  (clos_Handle (v5:tra) e1 e2) = closProps_get_code_labels e1 UNION
  closProps_get_code_labels e2 /\ closProps_get_code_labels (clos_Tick
  (v6:tra) e) = closProps_get_code_labels e /\ closProps_get_code_labels
  (clos_Call (v7:tra) (v8:num) (l1:num) es) = (l1 INSERT EMPTY) UNION UNIONS
  (set_of_list (MAP closProps_get_code_labels es))
  /\ closProps_get_code_labels (clos_App (v9:tra) (l:num option) e es) =
  (match l with NONE -> EMPTY | SOME n -> n INSERT EMPTY) UNION
  closProps_get_code_labels e UNION UNIONS (set_of_list (MAP
  closProps_get_code_labels es)) /\ closProps_get_code_labels (clos_Fn
  (v10:mlstring) l (v11:(num list) option) (v12:num) e) = (match l with NONE
  -> EMPTY | SOME n -> n INSERT EMPTY) UNION closProps_get_code_labels e
  /\ closProps_get_code_labels (clos_Letrec (v13:mlstring list) l (v14:(num
  list) option) (es1:(num#clos_exp) list) e) = (match l with NONE -> EMPTY |
  SOME n -> IMAGE (\(k:num). n + 2 * k) (count (LENGTH es1))) UNION
  closProps_get_code_labels e UNION UNIONS (set_of_list (MAP
  (closProps_get_code_labels o SND) es1)) /\ closProps_get_code_labels
  (clos_Op (v15:tra) (op:clos_op) es) = UNIONS (set_of_list (MAP
  closProps_get_code_labels es)) UNION assign_get_code_label op`,
  CHEAT_TAC);;
add_simp closProps_get_code_labels_def;;

(* HOL4 closPropsScript.sml:3737: ML code, not ported *)

let get_code_labels_code_locs = prove
 (`!xs. ALL no_Labels xs /\ every_Fn_SOME xs ==>
        UNIONS (set_of_list (MAP closProps_get_code_labels xs)) =
        set_of_list (code_locs xs) UNION (app_call_dests NONE) xs`,
  CHEAT_TAC);;

let initial_state_clock = prove
 (`closSem_state_clock
     (closSem_initial_state ffi max_app f co cc k) = k /\
     ((closSem_state_clock_fupd (K k) (closSem_initial_state ffi max_app f
       co cc k')) =
      closSem_initial_state ffi max_app f co cc k)`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["comp"];;

(* and the interface *)
let _ = unhide_overloads ();;
