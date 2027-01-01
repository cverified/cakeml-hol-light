(* ======================================================== *)
(*  flat_elimProof: ported from HOL4's
    compiler/backend/proofs/flat_elimProofScript.sml
    A proof theory about flat_elim.ml, with 9 definitions and 63
    theorems.  Needed by source_to_flatProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for flatLang dead code elimination
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/flatLang.ml";;
needs "compiler/backend/flat_elim.ml";;
needs "compiler/backend/semantics/flatProps.ml";;
needs "compiler/backend/semantics/flatSem.ml";;
needs "lib/spt_closure.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "flat_elimProof"
  ["ast"; "ffi"; "flatLang"; "flatProps"; "flatSem"; "flat_elim"; "misc"];;

(************************** LEMMAS ***************************)

(* HOL4 flat_elimProofScript.sml:15-56: code that the source has in a
   comment *)

let is_pure_EVERY_aconv = prove
 (`!es. ALL (\a. flat_elim_is_pure a) es = ALL flat_elim_is_pure es`,
  CHEAT_TAC);;

let find_lookupsL_MEM = prove
 (`!e es. MEM e es ==> sptree_domain (find_lookups e) SUBSET sptree_domain
  (find_lookupsL es)`,
  CHEAT_TAC);;

let find_lookupsL_APPEND = prove
 (`!l1 l2. find_lookupsL (APPEND l1 l2) =
      sptree_union (find_lookupsL l1) (find_lookupsL l2)`,
  CHEAT_TAC);;

let find_lookupsL_REVERSE = prove
 (`!l. find_lookupsL l = find_lookupsL (REVERSE l)`,
  CHEAT_TAC);;

let find_loc_EVERY_isEmpty = prove
 (`!l (reachable:1 spt).
      ALL (\e. (\t. t = LN) (inter (find_loc e) reachable)) l <=> (\t. t =
        LN) (inter (find_locL l) reachable)`,
  CHEAT_TAC);;


(************************** DEFINITIONS ***************************)

make_size "flatSem_v";;
make_size "mlstring";;
let SUM_MAP_v3_size = prove
 (`!xs. SUM (MAP (pair_size mlstring_size flatSem_v_size) xs) = LENGTH xs +
     SUM (MAP (mlstring_size o FST) xs) +
     SUM (MAP (flatSem_v_size o SND) xs)`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE (\e. match e with INL x -> flatSem_v_size x
                    | INR y -> list_size flatSem_v_size y)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 flat_elimProofScript.sml:118-126: the tactic that proves the
   termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let find_v_globals_def,find_v_globals_ind = define_guess_cheat
  `(find_v_globals (flatSem_Conv _ vl) = ((find_v_globalsL vl):1 spt)) /\
   (find_v_globals (flatSem_Closure env _ e) =
            ((sptree_union (find_v_globalsL (MAP SND
                (flatSem_environment_v env))) (find_lookups e)):1 spt)) /\
   (find_v_globals (flatSem_Recclosure env vves _) =
            ((sptree_union (find_v_globalsL (MAP SND (flatSem_environment_v
                env)))
                (find_lookupsL (MAP (SND o SND) vves))):1 spt)) /\
   (find_v_globals (flatSem_Vectorv vl) = ((find_v_globalsL vl):1 spt)) /\
   (find_v_globals _ = ((LN):1 spt)) /\
   (find_v_globalsL [] = LN) /\
   (find_v_globalsL (CONS h t) = sptree_union (find_v_globals h)
    (find_v_globalsL t))`;;

(* HOL4 flat_elimProofScript.sml:128: ML code, not ported *)

let find_v_globalsL_APPEND = prove
 (`!l1 l2. find_v_globalsL (APPEND l1 l2) =
      sptree_union (find_v_globalsL l1) (find_v_globalsL l2)`,
  CHEAT_TAC);;

let find_v_globalsL_REVERSE = prove
 (`!l. find_v_globalsL l = find_v_globalsL (REVERSE l)`,
  CHEAT_TAC);;

let find_v_globalsL_MEM = prove
 (`!k v vs.
   MEM (k,v) vs ==> sptree_domain (find_v_globals v) SUBSET sptree_domain
     (find_v_globalsL (MAP SND vs))`,
  CHEAT_TAC);;

let find_v_globalsL_EL = prove
 (`!n vs. n < LENGTH vs ==>
   sptree_domain (find_v_globals (EL n vs)) SUBSET sptree_domain
     (find_v_globalsL vs)`,
  CHEAT_TAC);;

(* [local] *)
let find_v_globalsL_EL_trans = prove
 (`n < LENGTH vs /\ sptree_domain (find_v_globalsL vs) SUBSET R ==>
   sptree_domain (find_v_globals (EL n vs)) SUBSET R`,
  CHEAT_TAC);;

let find_v_globals_MAP_Recclosure = prove
 (`!funs v l.
   sptree_domain (find_v_globalsL (MAP (\x. flatSem_Recclosure env l (f x))
     funs)) =
   (if NULL funs then {}
       else sptree_domain (find_v_globalsL (MAP SND (flatSem_environment_v
         env))) UNION
           sptree_domain (find_lookupsL (MAP (SND o SND) l)))`,
  CHEAT_TAC);;

let find_v_globalsL_REPLICATE = prove
 (`!n v vs. sptree_domain (find_v_globalsL (REPLICATE n v)) SUBSET
      sptree_domain (find_v_globals v)`,
  CHEAT_TAC);;

let find_v_globalsL_LUPDATE = prove
 (`!n vs (reachable:1 spt) v.
   n < LENGTH vs /\
   sptree_domain (find_v_globalsL vs) SUBSET sptree_domain reachable /\
   sptree_domain (find_v_globals v) SUBSET sptree_domain reachable ==>
     sptree_domain (find_v_globalsL (LUPDATE v n vs)) SUBSET sptree_domain
     reachable`,
  CHEAT_TAC);;

let find_v_globals_v_to_list = prove
 (`!x (reachable:1 spt) xs.
      sptree_domain (find_v_globals x) SUBSET sptree_domain reachable
        /\ flatSem_v_to_list x = SOME xs ==> sptree_domain (find_v_globalsL
        xs) SUBSET sptree_domain reachable`,
  CHEAT_TAC);;

let find_v_globals_list_to_v = prove
 (`!xs (reachable:1 spt) x.
      sptree_domain (find_v_globalsL xs) SUBSET sptree_domain reachable
        /\ flatSem_list_to_v xs = x ==> sptree_domain (find_v_globals x)
        SUBSET sptree_domain reachable`,
  CHEAT_TAC);;

make_size "store_v";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let find_refs_globals_def,find_refs_globals_ind = define_wf
  `MEASURE (\x0. list_size (store_v_size flatSem_v_size) x0)`
  `find_refs_globals x1 =
     match x1 with
       CONS (semanticPrimitives_Refv a) t ->
           sptree_union (find_v_globals a) (find_refs_globals t)
     | CONS (semanticPrimitives_Varray l) t ->
           sptree_union (find_v_globalsL l) (find_refs_globals t)
     | CONS (semanticPrimitives_Thunk _ a) t ->
           sptree_union (find_v_globals a) (find_refs_globals t)
     | CONS _ t -> find_refs_globals t
     | [] -> LN`;;

(* HOL4 flat_elimProofScript.sml:225: ML code, not ported *)

let find_refs_globals_MEM = prove
 (`!refs (reachable:1 spt).
      sptree_domain (find_refs_globals refs) SUBSET R ==> (!a.
          MEM (semanticPrimitives_Refv a) refs ==> sptree_domain
            (find_v_globals a) SUBSET R) /\
      (!vs.
          MEM (semanticPrimitives_Varray vs) refs ==> sptree_domain
            (find_v_globalsL vs) SUBSET R) /\
      (!m a.
          MEM (semanticPrimitives_Thunk m a) refs ==> sptree_domain
            (find_v_globals a) SUBSET R)`,
  CHEAT_TAC);;

let find_refs_globals_EL = prove
 (`n < LENGTH refs /\ sptree_domain (find_refs_globals refs) SUBSET R ==>
     (!a.
             EL n refs = semanticPrimitives_Refv a ==> sptree_domain
               (find_v_globals a) SUBSET R) /\
     (!vs.
             EL n refs = semanticPrimitives_Varray vs ==> sptree_domain
               (find_v_globalsL vs) SUBSET R) /\
     (!m a.
             EL n refs = semanticPrimitives_Thunk m a ==> sptree_domain
               (find_v_globals a) SUBSET R)`,
  CHEAT_TAC);;

let find_refs_globals_LUPDATE = prove
 (`!(reachable:1 spt) refs n.
      n < LENGTH refs /\ sptree_domain (find_refs_globals refs) SUBSET
        sptree_domain reachable ==>
      (!a.
          sptree_domain (find_v_globals a) SUBSET sptree_domain reachable
            ==>
              sptree_domain (find_refs_globals (LUPDATE
                (semanticPrimitives_Refv a) n refs)) SUBSET sptree_domain
                reachable) /\
   (!vs.
      sptree_domain (find_v_globalsL vs) SUBSET sptree_domain reachable ==>
          sptree_domain (find_refs_globals (LUPDATE
            (semanticPrimitives_Varray vs) n refs)) SUBSET sptree_domain
            reachable) /\
   (!ws.
      sptree_domain (find_refs_globals (LUPDATE (semanticPrimitives_W8array
        ws) n refs)) SUBSET sptree_domain reachable) /\
   (!m a.
      sptree_domain (find_v_globals a) SUBSET sptree_domain reachable ==>
          sptree_domain (find_refs_globals (LUPDATE
            (semanticPrimitives_Thunk m a) n refs)) SUBSET sptree_domain
            reachable)`,
  CHEAT_TAC);;

let find_refs_globals_APPEND = prove
 (`!refs new. find_refs_globals (APPEND refs new) =
      sptree_union (find_refs_globals refs) (find_refs_globals new)`,
  CHEAT_TAC);;

let find_env_globals_def = new_definition
  `find_env_globals env = find_v_globalsL (MAP SND (flatSem_environment_v
  env))`;;

let find_result_globals_def = new_definition
  `find_result_globals x1' =
     match x1' with
       SOME (Rraise v) -> find_v_globals v
     | _ -> LN`;;

(* HOL4 flat_elimProofScript.sml:294: ML code, not ported *)

(* the clauses in two quotations: e is ('b error_result) and 'a, which one
   quotation cannot typecheck *)
let find_sem_prim_res_globals_def = define_cases_clauses
  [`find_sem_prim_res_globals (Rerr e:(flatSem_v
    list,flatSem_v)semanticPrimitives_result) =
            find_result_globals (SOME e)`;
   `find_sem_prim_res_globals (Rval e) = find_v_globalsL e`];;

(* HOL4 flat_elimProofScript.sml:303-306: the ML values that the definitions
   below antiquote *)

(* the termination relation that HOL4 gives is
     MEASURE flatSem_v_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 flat_elimProofScript.sml:317-324: the tactic that proves the
   termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let v_has_Eval_def1,v_has_Eval_def1_ind = define_guess_cheat
  `v_has_Eval x1 =
     match x1 with
       flatSem_Closure env _ e -> (has_Eval e \/
       EX v_has_Eval (MAP SND (flatSem_environment_v env)))
     | flatSem_Conv _ vl -> EX v_has_Eval vl
     | flatSem_Recclosure env nm_es _ ->
       (EX v_has_Eval (MAP SND (flatSem_environment_v env)) \/
         EX has_Eval (MAP (SND o SND) nm_es))
     | flatSem_Vectorv vl -> EX v_has_Eval vl
     | _ -> F`;;

(* HOL4 flat_elimProofScript.sml:326: HOL4 computes this statement *)
let v_has_Eval_def = prove
 (`(!(v0:mlstring) (env:flatSem_v flatSem_environment) (e:flat_exp).
  v_has_Eval (flatSem_Closure env v0 e) <=> has_Eval e \/ EX v_has_Eval (MAP
  SND (flatSem_environment_v env))) /\ (!(vl:flatSem_v list) (v1:(num#num
  option) option). v_has_Eval (flatSem_Conv v1 vl) <=> EX v_has_Eval vl)
  /\ (!(v2:mlstring) (nm_es:(mlstring#mlstring#flat_exp) list) (env:flatSem_v
  flatSem_environment). v_has_Eval (flatSem_Recclosure env nm_es v2) <=> EX
  v_has_Eval (MAP SND (flatSem_environment_v env)) \/ EX has_Eval (MAP (SND o
  SND) nm_es)) /\ (!(vl:flatSem_v list). v_has_Eval (flatSem_Vectorv vl) <=>
  EX v_has_Eval vl) /\ (!(v:lit). v_has_Eval (flatSem_Litv v) <=> F)
  /\ (!(v13:num) (v12:bool). v_has_Eval (flatSem_Loc v12 v13) <=> F)`,
  CHEAT_TAC);;

(* s_g = state globals, t_g = removed state globals *)
let globals_rel_def = new_definition
  `globals_rel (reachable:1 spt) s_g t_g <=>
       LENGTH s_g = LENGTH t_g /\
       (!n.
         n IN sptree_domain reachable /\ n < LENGTH t_g ==> EL n s_g = EL n
           t_g) /\
       (!n x.
         n < LENGTH t_g /\ EL n t_g = SOME x ==> EL n s_g = SOME x) /\
       (!n.
         n < LENGTH t_g /\ EL n s_g = NONE ==> EL n t_g = NONE) /\
       (!n x.
           n IN sptree_domain reachable /\ n < LENGTH t_g /\
         EL n t_g = SOME x ==> ~(v_has_Eval x) /\ sptree_domain
           (find_v_globals x) SUBSET sptree_domain reachable)`;;

let globals_rel_trans = prove
 (`!reachable s1 s2 s3.
      globals_rel reachable s1 s2 /\ globals_rel reachable s2 s3 ==>
        globals_rel reachable s1 s3`,
  CHEAT_TAC);;

let decs_closed_def = new_definition
  `decs_closed (reachable:1 spt) decs <=> (!r t.
   analyse_code decs = (r,t) ==> sptree_domain r SUBSET sptree_domain
     reachable /\
     (!n m.
     n IN sptree_domain reachable /\ is_reachable t n m ==> m IN
       sptree_domain reachable))`;;

let decs_closed_reduce = prove
 (`!reachable e t. decs_closed reachable (CONS e t) ==> decs_closed reachable
  t`,
  CHEAT_TAC);;

let decs_closed_reduce_HD = prove
 (`!reachable e t.
      decs_closed reachable (CONS e t) ==> decs_closed reachable [e]`,
  CHEAT_TAC);;

(* s = state, t = removed state *)
let flat_state_rel_def = new_definition
  `flat_state_rel reachable (s:('c,'ffi)flatSem_state)
  (t:('c,'ffi)flatSem_state) <=> flatSem_state_clock
     s = flatSem_state_clock t /\ flatSem_state_refs s = flatSem_state_refs
       t /\ flatSem_state_ffi
     s = flatSem_state_ffi t /\ globals_rel reachable (flatSem_state_globals
       s) (flatSem_state_globals t) /\
     sptree_domain (find_refs_globals (flatSem_state_refs s)) SUBSET
       sptree_domain reachable /\
     ALL (ALL ((~) o v_has_Eval) o flatProps_store_v_vs)
       (flatSem_state_refs s)`;;

let flat_state_rel_trans = prove
 (`!reachable s1 s2 s3.
     flat_state_rel reachable s1 s2 /\
     flat_state_rel reachable s2 s3 ==> flat_state_rel reachable s1 s3`,
  CHEAT_TAC);;

(**************************** FLATLANG LEMMAS *****************************)

let pmatch_Match_reachable = prove
 (`(!(s:('c,'ffi)flatSem_state) p v l a (reachable:1 spt).
   flatSem_pmatch s p v l = Match a /\
      sptree_domain (find_v_globals v) SUBSET sptree_domain reachable /\
      sptree_domain (find_v_globalsL (MAP SND l)) SUBSET sptree_domain
        reachable /\
      sptree_domain (find_refs_globals (flatSem_state_refs s)) SUBSET
        sptree_domain reachable ==> sptree_domain (find_v_globalsL (MAP SND a))
        SUBSET sptree_domain reachable) /\
   (!(s:('c,'ffi)flatSem_state) p vs l a (reachable:1 spt).
      flatSem_pmatch_list s p vs l = Match a /\
      sptree_domain (find_v_globalsL vs) SUBSET sptree_domain reachable /\
      sptree_domain (find_v_globalsL (MAP SND l)) SUBSET sptree_domain
        reachable /\
      sptree_domain (find_refs_globals (flatSem_state_refs s)) SUBSET
        sptree_domain reachable ==> sptree_domain (find_v_globalsL (MAP SND
        a)) SUBSET sptree_domain reachable)`,
  CHEAT_TAC);;

let find_v_globals_list_to_v_APPEND = prove
 (`!xs (reachable:1 spt) ys.
      sptree_domain (find_v_globalsL xs) SUBSET sptree_domain reachable /\
      sptree_domain (find_v_globalsL ys) SUBSET sptree_domain reachable
        ==> sptree_domain (find_v_globals (flatSem_list_to_v (APPEND xs ys)))
        SUBSET sptree_domain reachable`,
  CHEAT_TAC);;

let find_v_globals_Unitv = prove
 (`find_v_globals Unitv = LN`,
  CHEAT_TAC);;
add_simp find_v_globals_Unitv;;

let EVERY_EL_IMP = prove
 (`ALL P xs /\ n < LENGTH xs ==> P (EL n xs)`,
  CHEAT_TAC);;

(* [local] *)
let not_v_has_Eval_EVERY_EL = prove
 (`ALL ((~) o v_has_Eval) xs /\ i < LENGTH xs ==> ~(v_has_Eval (EL i xs))`,
  CHEAT_TAC);;

(* HOL4 flat_elimProofScript.sml:462: the ML values that the definitions
   below antiquote *)

let v_has_Eval_list_to_v = prove
 (`v_has_Eval (flatSem_list_to_v xs) = EX v_has_Eval xs`,
  CHEAT_TAC);;

let v_has_Eval_v_to_list = prove
 (`!v xs. flatSem_v_to_list v = SOME xs ==> v_has_Eval v = EX v_has_Eval xs`,
  CHEAT_TAC);;

(* HOL4 flat_elimProofScript.sml:479-481: ML code, not ported *)

(* HOL4 flat_elimProofScript.sml:483: ML code, not ported *)

(* [local] *)
let fvg_map_char_empty = prove
 (`find_v_globals (flatSem_list_to_v (MAP (\c. flatSem_Litv (ast_Char c))
  ss)) = LN`,
  CHEAT_TAC);;

(* [local] *)
let not_LE_LESS_IMP = prove
 (`(~(x >= y)) ==> ((x:num) < y)`,
  CHEAT_TAC);;

(* [local] *)
let EL_REP_NONE_SOME_trivia = prove
 (`n < LENGTH xs + i ==>
   (EL n (APPEND xs (REPLICATE i NONE)) = SOME y <=>
     n < LENGTH xs /\ EL n xs = SOME y)`,
  CHEAT_TAC);;

(* pair_case_eq[local] *)
let flat_elimProof_pair_case_eq = prove
 (`pair_CASE x f = v <=> (?x1 x2. x = (x1,x2) /\ f x1 x2 = v)`,
  CHEAT_TAC);;

(* pair_lam_lem[local] *)
let flat_elimProof_pair_lam_lem = prove
 (`!f v z. (let (x,y) = z in f x y) = v <=> (?x1 x2. z = (x1,x2) /\ (f x1 x2
  = v))`,
  CHEAT_TAC);;

(* HOL4 flat_elimProofScript.sml:519: ML code, not ported *)

(* HOL4 flat_elimProofScript.sml:521-524: HOL4 computes this statement *)
(* do_app_cases *)
let flat_elimProof_do_app_cases = prove
 (`flatSem_do_app (st:('a,'b)flatSem_state) (op:flat_op) (vs:flatSem_v list)
  = SOME
  ((st':('a,'b)flatSem_state),(v:(flatSem_v
  ,flatSem_v)semanticPrimitives_result)) <=> (?(v45:ast_op). op = flat_Src
  v45 /\ (match v45 with ast_Arith a ty -> (if ALL
  (semanticPrimitives_check_type ty) (MAP flat_to_v vs) then (match
  semanticPrimitives_do_arith a ty (MAP flat_to_v vs) with NONE -> NONE |
  SOME v4 -> (match v4 with INL exn' -> SOME (st,Rerr (Rraise
  flatSem_div_exn_v)) | INR res -> SOME (st,Rval (v_to_flat res)))) else
  NONE) | ast_FromTo ty1 ty2 -> (match vs with [] -> NONE | (CONS v3 y1) ->
  COND (semanticPrimitives_check_type ty1 (flat_to_v v3)) (\(v93:flatSem_v
  list). (match v93 with [] -> (match do_conversion (flat_to_v v3) ty1 ty2
  with NONE -> NONE | SOME v4 -> (match v4 with INL exn' -> SOME (st,Rerr
  (Rraise flatSem_chr_exn_v)) | INR res -> SOME (st,Rval (v_to_flat res)))) |
  (CONS v98 v99) -> NONE)) (\(v93:flatSem_v list). (match v93 with [] -> NONE
  | (CONS v98 v99) -> NONE)) y1) | ast_Shift wz sh n -> (match vs with [] ->
  NONE | (CONS v104 v105) -> (match v104 with flatSem_Litv w -> (match v105
  with [] -> (match do_shift sh n wz w with NONE -> NONE | SOME w -> SOME
  (st,Rval (flatSem_Litv w))) | (CONS v146 v147) -> NONE) | flatSem_Conv v131
  v132 -> NONE | flatSem_Closure v133 v134 v135 -> NONE | flatSem_Recclosure
  v136 v137 v138 -> NONE | flatSem_Loc v139 v140 -> NONE | flatSem_Vectorv
  v141 -> NONE)) | ast_Equality -> (match vs with [] -> NONE | (CONS v18
  v153) -> (match v153 with [] -> NONE | (CONS v21 v159) -> (match v159 with
  [] -> (match flatSem_do_eq v18 v21 with Eq_val b -> SOME (st,Rval
  (flatSem_Boolv b)) | Eq_type_error -> NONE) | (CONS v164 v165) -> NONE))) |
  ast_Test test test_ty -> (match vs with [] -> NONE | (CONS v1' v171) ->
  (match v171 with [] -> NONE | (CONS v2' v177) -> (match v177 with [] ->
  (match flatSem_do_test test test_ty v1' v2' with Eq_val b -> SOME (st,Rval
  (flatSem_Boolv b)) | Eq_type_error -> NONE) | (CONS v182 v183) -> NONE))) |
  ast_Opapp -> NONE | ast_Opassign -> (match vs with [] -> NONE | (CONS v188
  v189) -> (match v188 with flatSem_Litv v214 -> NONE | flatSem_Conv v215
  v216 -> NONE | flatSem_Closure v217 v218 v219 -> NONE | flatSem_Recclosure
  v220 v221 v222 -> NONE | flatSem_Loc v223 lnum -> (match v189 with [] ->
  NONE | (CONS v' v231) -> (match v231 with [] -> (match store_assign lnum
  (semanticPrimitives_Refv v') (flatSem_state_refs st) with NONE -> NONE |
  SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval Unitv)) | (CONS
  v236 v237) -> NONE)) | flatSem_Vectorv v225 -> NONE)) | ast_Opref -> (match
  vs with [] -> NONE | (CONS v'' v243) -> (match v243 with [] -> UNCURRY
  (\(s':(flatSem_v store_v) list) (n:num). SOME (flatSem_state_refs_fupd (K
  s') st,Rval (flatSem_Loc T n))) (store_alloc (semanticPrimitives_Refv v'')
  (flatSem_state_refs st)) | (CONS v248 v249) -> NONE)) | ast_Opderef -> NONE
  | ast_Aw8alloc -> (match vs with [] -> NONE | (CONS v254 v255) -> (match
  v255 with [] -> NONE | (CONS v260 v261) -> (match v260 with flatSem_Litv
  v286 -> (match v286 with ast_IntLit v310 -> NONE | ast_Char v311 -> NONE |
  ast_StrLit v312 -> NONE | ast_Word8 w' -> (match v254 with flatSem_Litv
  v340 -> (match v340 with ast_IntLit n' -> (if n' < &0 then (match v261 with
  [] -> SOME (st,Rerr (Rraise subscript_exn_v)) | (CONS v374 v375) -> NONE)
  else (match v261 with [] -> UNCURRY (\(s':(flatSem_v store_v) list)
  (lnum:num). SOME (flatSem_state_refs_fupd (K s') st,Rval (flatSem_Loc T
  lnum))) (store_alloc (semanticPrimitives_W8array (REPLICATE (num_of_int
  (abs n')) w')) (flatSem_state_refs st)) | (CONS v374 v375) -> NONE)) |
  ast_Char v365 -> NONE | ast_StrLit v366 -> NONE | ast_Word8 v367 -> NONE |
  ast_Word64 v368 -> NONE | ast_Float64 v369 -> NONE) | flatSem_Conv v341
  v342 -> NONE | flatSem_Closure v343 v344 v345 -> NONE | flatSem_Recclosure
  v346 v347 v348 -> NONE | flatSem_Loc v349 v350 -> NONE | flatSem_Vectorv
  v351 -> NONE) | ast_Word64 v314 -> NONE | ast_Float64 v315 -> NONE) |
  flatSem_Conv v287 v288 -> NONE | flatSem_Closure v289 v290 v291 -> NONE |
  flatSem_Recclosure v292 v293 v294 -> NONE | flatSem_Loc v295 v296 -> NONE |
  flatSem_Vectorv v297 -> NONE))) | ast_Aw8sub -> (match vs with [] -> NONE |
  (CONS v380 v381) -> (match v380 with flatSem_Litv v406 -> NONE |
  flatSem_Conv v407 v408 -> NONE | flatSem_Closure v409 v410 v411 -> NONE |
  flatSem_Recclosure v412 v413 v414 -> NONE | flatSem_Loc v415 lnum' ->
  (match v381 with [] -> NONE | (CONS v422 v423) -> (match v422 with
  flatSem_Litv v448 -> (match v448 with ast_IntLit i -> (if i < &0 then
  (match v423 with [] -> (match store_lookup lnum' (flatSem_state_refs st)
  with NONE -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 ->
  NONE | semanticPrimitives_W8array ws -> SOME (st,Rerr (Rraise
  subscript_exn_v)) | semanticPrimitives_Varray v9 -> NONE |
  semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v482 v483) -> NONE) else
  (match v423 with [] -> (match store_lookup lnum' (flatSem_state_refs st)
  with NONE -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 ->
  NONE | semanticPrimitives_W8array ws -> (if num_of_int (abs i) >= LENGTH ws
  then SOME (st,Rerr (Rraise subscript_exn_v)) else SOME (st,Rval
  (flatSem_Litv (ast_Word8 (EL (num_of_int (abs i)) ws))))) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v482 v483) -> NONE)) | ast_Char v473 -> NONE | ast_StrLit
  v474 -> NONE | ast_Word8 v475 -> NONE | ast_Word64 v476 -> NONE |
  ast_Float64 v477 -> NONE) | flatSem_Conv v449 v450 -> NONE |
  flatSem_Closure v451 v452 v453 -> NONE | flatSem_Recclosure v454 v455 v456
  -> NONE | flatSem_Loc v457 v458 -> NONE | flatSem_Vectorv v459 -> NONE)) |
  flatSem_Vectorv v417 -> NONE)) | ast_Aw8length -> (match vs with [] -> NONE
  | (CONS v488 v489) -> (match v488 with flatSem_Litv v514 -> NONE |
  flatSem_Conv v515 v516 -> NONE | flatSem_Closure v517 v518 v519 -> NONE |
  flatSem_Recclosure v520 v521 v522 -> NONE | flatSem_Loc v523 n'' -> (match
  v489 with [] -> (match store_lookup n'' (flatSem_state_refs st) with NONE
  -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> SOME (st,Rval (flatSem_Litv (ast_IntLit
  (&(LENGTH ws))))) | semanticPrimitives_Varray v9 -> NONE |
  semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v530 v531) -> NONE) |
  flatSem_Vectorv v525 -> NONE)) | ast_Aw8update -> (match vs with [] -> NONE
  | (CONS v536 v537) -> (match v536 with flatSem_Litv v562 -> NONE |
  flatSem_Conv v563 v564 -> NONE | flatSem_Closure v565 v566 v567 -> NONE |
  flatSem_Recclosure v568 v569 v570 -> NONE | flatSem_Loc v571 lnum7 ->
  (match v537 with [] -> NONE | (CONS v578 v579) -> (match v579 with [] ->
  NONE | (CONS v584 v585) -> (match v584 with flatSem_Litv v610 -> (match
  v610 with ast_IntLit v634 -> NONE | ast_Char v635 -> NONE | ast_StrLit v636
  -> NONE | ast_Word8 w'' -> (match v578 with flatSem_Litv v664 -> (match
  v664 with ast_IntLit i'' -> (if i'' < &0 then (match v585 with [] -> (match
  store_lookup lnum7 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> SOME (st,Rerr (Rraise subscript_exn_v)) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v698 v699) -> NONE) else (match v585 with [] -> (match
  store_lookup lnum7 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> (if num_of_int (abs i'') >= LENGTH ws then
  SOME (st,Rerr (Rraise subscript_exn_v)) else (match store_assign lnum7
  (semanticPrimitives_W8array (LUPDATE w'' (num_of_int (abs i'')) ws))
  (flatSem_state_refs st) with NONE -> NONE | SOME s' -> SOME
  (flatSem_state_refs_fupd (K s') st,Rval Unitv))) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v698 v699) -> NONE)) | ast_Char v689 -> NONE | ast_StrLit
  v690 -> NONE | ast_Word8 v691 -> NONE | ast_Word64 v692 -> NONE |
  ast_Float64 v693 -> NONE) | flatSem_Conv v665 v666 -> NONE |
  flatSem_Closure v667 v668 v669 -> NONE | flatSem_Recclosure v670 v671 v672
  -> NONE | flatSem_Loc v673 v674 -> NONE | flatSem_Vectorv v675 -> NONE) |
  ast_Word64 v638 -> NONE | ast_Float64 v639 -> NONE) | flatSem_Conv v611
  v612 -> NONE | flatSem_Closure v613 v614 v615 -> NONE | flatSem_Recclosure
  v616 v617 v618 -> NONE | flatSem_Loc v619 v620 -> NONE | flatSem_Vectorv
  v621 -> NONE))) | flatSem_Vectorv v573 -> NONE)) | ast_CopyStrStr -> (match
  vs with [] -> NONE | (CONS v704 v705) -> (match v705 with [] -> NONE |
  (CONS v710 v711) -> (match v711 with [] -> NONE | (CONS v716 v717) ->
  (match v716 with flatSem_Litv v742 -> (match v742 with ast_IntLit len ->
  (match v710 with flatSem_Litv v796 -> (match v796 with ast_IntLit off ->
  (match v704 with flatSem_Litv v850 -> (match v850 with ast_IntLit v874 ->
  NONE | ast_Char v875 -> NONE | ast_StrLit str -> (match v717 with [] ->
  SOME (st,(match copy_array (explode str,off) len NONE with NONE -> Rerr
  (Rraise subscript_exn_v) | SOME cs -> Rval (flatSem_Litv (ast_StrLit
  (implode cs))))) | (CONS v884 v885) -> NONE) | ast_Word8 v877 -> NONE |
  ast_Word64 v878 -> NONE | ast_Float64 v879 -> NONE) | flatSem_Conv v851
  v852 -> NONE | flatSem_Closure v853 v854 v855 -> NONE | flatSem_Recclosure
  v856 v857 v858 -> NONE | flatSem_Loc v859 v860 -> NONE | flatSem_Vectorv
  v861 -> NONE) | ast_Char v821 -> NONE | ast_StrLit v822 -> NONE | ast_Word8
  v823 -> NONE | ast_Word64 v824 -> NONE | ast_Float64 v825 -> NONE) |
  flatSem_Conv v797 v798 -> NONE | flatSem_Closure v799 v800 v801 -> NONE |
  flatSem_Recclosure v802 v803 v804 -> NONE | flatSem_Loc v805 v806 -> NONE |
  flatSem_Vectorv v807 -> NONE) | ast_Char v767 -> NONE | ast_StrLit v768 ->
  NONE | ast_Word8 v769 -> NONE | ast_Word64 v770 -> NONE | ast_Float64 v771
  -> NONE) | flatSem_Conv v743 v744 -> NONE | flatSem_Closure v745 v746 v747
  -> NONE | flatSem_Recclosure v748 v749 v750 -> NONE | flatSem_Loc v751 v752
  -> NONE | flatSem_Vectorv v753 -> NONE)))) | ast_CopyStrAw8 -> (match vs
  with [] -> NONE | (CONS v890 v891) -> (match v891 with [] -> NONE | (CONS
  v896 v897) -> (match v897 with [] -> NONE | (CONS v902 v903) -> (match v903
  with [] -> NONE | (CONS v908 v909) -> (match v908 with flatSem_Litv v934 ->
  NONE | flatSem_Conv v935 v936 -> NONE | flatSem_Closure v937 v938 v939 ->
  NONE | flatSem_Recclosure v940 v941 v942 -> NONE | flatSem_Loc v943 dst ->
  (match v909 with [] -> NONE | (CONS v950 v951) -> (match v950 with
  flatSem_Litv v976 -> (match v976 with ast_IntLit dstoff -> (match v902 with
  flatSem_Litv v1030 -> (match v1030 with ast_IntLit len' -> (match v896 with
  flatSem_Litv v1084 -> (match v1084 with ast_IntLit off' -> (match v890 with
  flatSem_Litv v1138 -> (match v1138 with ast_IntLit v1162 -> NONE | ast_Char
  v1163 -> NONE | ast_StrLit str' -> (match v951 with [] -> (match
  store_lookup dst (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> (match copy_array (explode str',off') len'
  (SOME (ws_to_chars ws,dstoff)) with NONE -> SOME (st,Rerr (Rraise
  subscript_exn_v)) | SOME cs -> (match store_assign dst
  (semanticPrimitives_W8array (chars_to_ws cs)) (flatSem_state_refs st) with
  NONE -> NONE | SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval
  Unitv))) | semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk
  v10 v11 -> NONE)) | (CONS v1172 v1173) -> NONE) | ast_Word8 v1165 -> NONE |
  ast_Word64 v1166 -> NONE | ast_Float64 v1167 -> NONE) | flatSem_Conv v1139
  v1140 -> NONE | flatSem_Closure v1141 v1142 v1143 -> NONE |
  flatSem_Recclosure v1144 v1145 v1146 -> NONE | flatSem_Loc v1147 v1148 ->
  NONE | flatSem_Vectorv v1149 -> NONE) | ast_Char v1109 -> NONE | ast_StrLit
  v1110 -> NONE | ast_Word8 v1111 -> NONE | ast_Word64 v1112 -> NONE |
  ast_Float64 v1113 -> NONE) | flatSem_Conv v1085 v1086 -> NONE |
  flatSem_Closure v1087 v1088 v1089 -> NONE | flatSem_Recclosure v1090 v1091
  v1092 -> NONE | flatSem_Loc v1093 v1094 -> NONE | flatSem_Vectorv v1095 ->
  NONE) | ast_Char v1055 -> NONE | ast_StrLit v1056 -> NONE | ast_Word8 v1057
  -> NONE | ast_Word64 v1058 -> NONE | ast_Float64 v1059 -> NONE) |
  flatSem_Conv v1031 v1032 -> NONE | flatSem_Closure v1033 v1034 v1035 ->
  NONE | flatSem_Recclosure v1036 v1037 v1038 -> NONE | flatSem_Loc v1039
  v1040 -> NONE | flatSem_Vectorv v1041 -> NONE) | ast_Char v1001 -> NONE |
  ast_StrLit v1002 -> NONE | ast_Word8 v1003 -> NONE | ast_Word64 v1004 ->
  NONE | ast_Float64 v1005 -> NONE) | flatSem_Conv v977 v978 -> NONE |
  flatSem_Closure v979 v980 v981 -> NONE | flatSem_Recclosure v982 v983 v984
  -> NONE | flatSem_Loc v985 v986 -> NONE | flatSem_Vectorv v987 -> NONE)) |
  flatSem_Vectorv v945 -> NONE))))) | ast_CopyAw8Str -> (match vs with [] ->
  NONE | (CONS v1178 v1179) -> (match v1178 with flatSem_Litv v1204 -> NONE |
  flatSem_Conv v1205 v1206 -> NONE | flatSem_Closure v1207 v1208 v1209 ->
  NONE | flatSem_Recclosure v1210 v1211 v1212 -> NONE | flatSem_Loc v1213 src
  -> (match v1179 with [] -> NONE | (CONS v1220 v1221) -> (match v1221 with
  [] -> NONE | (CONS v1226 v1227) -> (match v1226 with flatSem_Litv v1252 ->
  (match v1252 with ast_IntLit len'' -> (match v1220 with flatSem_Litv v1306
  -> (match v1306 with ast_IntLit off'' -> (match v1227 with [] -> (match
  store_lookup src (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> SOME (st,(match copy_array (ws,off'')
  len'' NONE with NONE -> Rerr (Rraise subscript_exn_v) | SOME ws -> Rval
  (flatSem_Litv (ast_StrLit (implode (ws_to_chars ws)))))) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v1340 v1341) -> NONE) | ast_Char v1331 -> NONE | ast_StrLit
  v1332 -> NONE | ast_Word8 v1333 -> NONE | ast_Word64 v1334 -> NONE |
  ast_Float64 v1335 -> NONE) | flatSem_Conv v1307 v1308 -> NONE |
  flatSem_Closure v1309 v1310 v1311 -> NONE | flatSem_Recclosure v1312 v1313
  v1314 -> NONE | flatSem_Loc v1315 v1316 -> NONE | flatSem_Vectorv v1317 ->
  NONE) | ast_Char v1277 -> NONE | ast_StrLit v1278 -> NONE | ast_Word8 v1279
  -> NONE | ast_Word64 v1280 -> NONE | ast_Float64 v1281 -> NONE) |
  flatSem_Conv v1253 v1254 -> NONE | flatSem_Closure v1255 v1256 v1257 ->
  NONE | flatSem_Recclosure v1258 v1259 v1260 -> NONE | flatSem_Loc v1261
  v1262 -> NONE | flatSem_Vectorv v1263 -> NONE))) | flatSem_Vectorv v1215 ->
  NONE)) | ast_CopyAw8Aw8 -> (match vs with [] -> NONE | (CONS v1346 v1347)
  -> (match v1346 with flatSem_Litv v1372 -> NONE | flatSem_Conv v1373 v1374
  -> NONE | flatSem_Closure v1375 v1376 v1377 -> NONE | flatSem_Recclosure
  v1378 v1379 v1380 -> NONE | flatSem_Loc v1381 src' -> (match v1347 with []
  -> NONE | (CONS v1388 v1389) -> (match v1389 with [] -> NONE | (CONS v1394
  v1395) -> (match v1395 with [] -> NONE | (CONS v1400 v1401) -> (match v1400
  with flatSem_Litv v1426 -> NONE | flatSem_Conv v1427 v1428 -> NONE |
  flatSem_Closure v1429 v1430 v1431 -> NONE | flatSem_Recclosure v1432 v1433
  v1434 -> NONE | flatSem_Loc v1435 dst' -> (match v1401 with [] -> NONE |
  (CONS v1442 v1443) -> (match v1442 with flatSem_Litv v1468 -> (match v1468
  with ast_IntLit dstoff' -> (match v1394 with flatSem_Litv v1522 -> (match
  v1522 with ast_IntLit len1 -> (match v1388 with flatSem_Litv v1576 ->
  (match v1576 with ast_IntLit off1 -> (match v1443 with [] -> (match
  store_lookup src' (flatSem_state_refs st) with NONE -> NONE | SOME v5 ->
  (match v5 with semanticPrimitives_Refv v11 -> NONE |
  semanticPrimitives_W8array ws -> (match store_lookup dst'
  (flatSem_state_refs st) with NONE -> NONE | SOME v17 -> (match v17 with
  semanticPrimitives_Refv v23 -> NONE | semanticPrimitives_W8array ds ->
  (match copy_array (ws,off1) len1 (SOME (ds,dstoff')) with NONE -> SOME
  (st,Rerr (Rraise subscript_exn_v)) | SOME ws -> (match store_assign dst'
  (semanticPrimitives_W8array ws) (flatSem_state_refs st) with NONE -> NONE |
  SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval Unitv))) |
  semanticPrimitives_Varray v25 -> NONE | semanticPrimitives_Thunk v26 v27 ->
  NONE)) | semanticPrimitives_Varray v13 -> NONE | semanticPrimitives_Thunk
  v14 v15 -> NONE)) | (CONS v1610 v1611) -> NONE) | ast_Char v1601 -> NONE |
  ast_StrLit v1602 -> NONE | ast_Word8 v1603 -> NONE | ast_Word64 v1604 ->
  NONE | ast_Float64 v1605 -> NONE) | flatSem_Conv v1577 v1578 -> NONE |
  flatSem_Closure v1579 v1580 v1581 -> NONE | flatSem_Recclosure v1582 v1583
  v1584 -> NONE | flatSem_Loc v1585 v1586 -> NONE | flatSem_Vectorv v1587 ->
  NONE) | ast_Char v1547 -> NONE | ast_StrLit v1548 -> NONE | ast_Word8 v1549
  -> NONE | ast_Word64 v1550 -> NONE | ast_Float64 v1551 -> NONE) |
  flatSem_Conv v1523 v1524 -> NONE | flatSem_Closure v1525 v1526 v1527 ->
  NONE | flatSem_Recclosure v1528 v1529 v1530 -> NONE | flatSem_Loc v1531
  v1532 -> NONE | flatSem_Vectorv v1533 -> NONE) | ast_Char v1493 -> NONE |
  ast_StrLit v1494 -> NONE | ast_Word8 v1495 -> NONE | ast_Word64 v1496 ->
  NONE | ast_Float64 v1497 -> NONE) | flatSem_Conv v1469 v1470 -> NONE |
  flatSem_Closure v1471 v1472 v1473 -> NONE | flatSem_Recclosure v1474 v1475
  v1476 -> NONE | flatSem_Loc v1477 v1478 -> NONE | flatSem_Vectorv v1479 ->
  NONE)) | flatSem_Vectorv v1437 -> NONE)))) | flatSem_Vectorv v1383 ->
  NONE)) | ast_XorAw8Str_unsafe -> (match vs with [] -> NONE | (CONS v1616
  v1617) -> (match v1616 with flatSem_Litv v1642 -> NONE | flatSem_Conv v1643
  v1644 -> NONE | flatSem_Closure v1645 v1646 v1647 -> NONE |
  flatSem_Recclosure v1648 v1649 v1650 -> NONE | flatSem_Loc v1651 dst'' ->
  (match v1617 with [] -> NONE | (CONS v1658 v1659) -> (match v1658 with
  flatSem_Litv v1684 -> (match v1684 with ast_IntLit v1708 -> NONE | ast_Char
  v1709 -> NONE | ast_StrLit str_arg -> (match v1659 with [] -> (match
  store_lookup dst'' (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ds -> (match xor_bytes (MAP (n2w o ORD) (explode
  str_arg)) ds with NONE -> NONE | SOME new_bs -> (match store_assign dst''
  (semanticPrimitives_W8array new_bs) (flatSem_state_refs st) with NONE ->
  NONE | SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval Unitv))) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v1718 v1719) -> NONE) | ast_Word8 v1711 -> NONE | ast_Word64
  v1712 -> NONE | ast_Float64 v1713 -> NONE) | flatSem_Conv v1685 v1686 ->
  NONE | flatSem_Closure v1687 v1688 v1689 -> NONE | flatSem_Recclosure v1690
  v1691 v1692 -> NONE | flatSem_Loc v1693 v1694 -> NONE | flatSem_Vectorv
  v1695 -> NONE)) | flatSem_Vectorv v1653 -> NONE)) | ast_Implode -> (match
  vs with [] -> NONE | (CONS v30 v1725) -> (match v1725 with [] -> (match
  flatSem_v_to_char_list v30 with NONE -> NONE | SOME ls -> SOME (st,Rval
  (flatSem_Litv (ast_StrLit (implode ls))))) | (CONS v1730 v1731) -> NONE)) |
  ast_Explode -> (match vs with [] -> NONE | (CONS v1736 v1737) -> (match
  v1736 with flatSem_Litv v1762 -> (match v1762 with ast_IntLit v1786 -> NONE
  | ast_Char v1787 -> NONE | ast_StrLit str'' -> (match v1737 with [] -> SOME
  (st,Rval (flatSem_list_to_v (MAP (\(c:char). flatSem_Litv (ast_Char c))
  (explode str'')))) | (CONS v1796 v1797) -> NONE) | ast_Word8 v1789 -> NONE
  | ast_Word64 v1790 -> NONE | ast_Float64 v1791 -> NONE) | flatSem_Conv
  v1763 v1764 -> NONE | flatSem_Closure v1765 v1766 v1767 -> NONE |
  flatSem_Recclosure v1768 v1769 v1770 -> NONE | flatSem_Loc v1771 v1772 ->
  NONE | flatSem_Vectorv v1773 -> NONE)) | ast_Strsub -> (match vs with [] ->
  NONE | (CONS v1802 v1803) -> (match v1803 with [] -> NONE | (CONS v1808
  v1809) -> (match v1808 with flatSem_Litv v1834 -> (match v1834 with
  ast_IntLit i8 -> (if i8 < &0 then (match v1802 with flatSem_Litv v1888 ->
  (match v1888 with ast_IntLit v1912 -> NONE | ast_Char v1913 -> NONE |
  ast_StrLit str2 -> (match v1809 with [] -> SOME (st,Rerr (Rraise
  subscript_exn_v)) | (CONS v1922 v1923) -> NONE) | ast_Word8 v1915 -> NONE |
  ast_Word64 v1916 -> NONE | ast_Float64 v1917 -> NONE) | flatSem_Conv v1889
  v1890 -> NONE | flatSem_Closure v1891 v1892 v1893 -> NONE |
  flatSem_Recclosure v1894 v1895 v1896 -> NONE | flatSem_Loc v1897 v1898 ->
  NONE | flatSem_Vectorv v1899 -> NONE) else (match v1802 with flatSem_Litv
  v1888 -> (match v1888 with ast_IntLit v1912 -> NONE | ast_Char v1913 ->
  NONE | ast_StrLit str2 -> (if num_of_int (abs i8) >= strlen str2 then
  (match v1809 with [] -> SOME (st,Rerr (Rraise subscript_exn_v)) | (CONS
  v1922 v1923) -> NONE) else (match v1809 with [] -> SOME (st,Rval
  (flatSem_Litv (ast_Char (strsub str2 (num_of_int (abs i8)))))) | (CONS
  v1922 v1923) -> NONE)) | ast_Word8 v1915 -> NONE | ast_Word64 v1916 -> NONE
  | ast_Float64 v1917 -> NONE) | flatSem_Conv v1889 v1890 -> NONE |
  flatSem_Closure v1891 v1892 v1893 -> NONE | flatSem_Recclosure v1894 v1895
  v1896 -> NONE | flatSem_Loc v1897 v1898 -> NONE | flatSem_Vectorv v1899 ->
  NONE)) | ast_Char v1859 -> NONE | ast_StrLit v1860 -> NONE | ast_Word8
  v1861 -> NONE | ast_Word64 v1862 -> NONE | ast_Float64 v1863 -> NONE) |
  flatSem_Conv v1835 v1836 -> NONE | flatSem_Closure v1837 v1838 v1839 ->
  NONE | flatSem_Recclosure v1840 v1841 v1842 -> NONE | flatSem_Loc v1843
  v1844 -> NONE | flatSem_Vectorv v1845 -> NONE))) | ast_Strlen -> (match vs
  with [] -> NONE | (CONS v1928 v1929) -> (match v1928 with flatSem_Litv
  v1954 -> (match v1954 with ast_IntLit v1978 -> NONE | ast_Char v1979 ->
  NONE | ast_StrLit str1 -> (match v1929 with [] -> SOME (st,Rval
  (flatSem_Litv (ast_IntLit (&(strlen str1))))) | (CONS v1988 v1989) -> NONE)
  | ast_Word8 v1981 -> NONE | ast_Word64 v1982 -> NONE | ast_Float64 v1983 ->
  NONE) | flatSem_Conv v1955 v1956 -> NONE | flatSem_Closure v1957 v1958
  v1959 -> NONE | flatSem_Recclosure v1960 v1961 v1962 -> NONE | flatSem_Loc
  v1963 v1964 -> NONE | flatSem_Vectorv v1965 -> NONE)) | ast_Strcat ->
  (match vs with [] -> NONE | (CONS v29 v1995) -> (match v1995 with [] ->
  (match flatSem_v_to_list v29 with NONE -> NONE | SOME vs -> (match
  flatSem_vs_to_string vs with NONE -> NONE | SOME str -> SOME (st,Rval
  (flatSem_Litv (ast_StrLit str))))) | (CONS v2000 v2001) -> NONE)) |
  ast_VfromList -> (match vs with [] -> NONE | (CONS v28 v2007) -> (match
  v2007 with [] -> (match flatSem_v_to_list v28 with NONE -> NONE | SOME vs
  -> SOME (st,Rval (flatSem_Vectorv vs))) | (CONS v2012 v2013) -> NONE)) |
  ast_Vsub -> (match vs with [] -> NONE | (CONS v2018 v2019) -> (match v2019
  with [] -> NONE | (CONS v2024 v2025) -> (match v2024 with flatSem_Litv
  v2050 -> (match v2050 with ast_IntLit i7 -> (if i7 < &0 then (match v2018
  with flatSem_Litv v2104 -> NONE | flatSem_Conv v2105 v2106 -> NONE |
  flatSem_Closure v2107 v2108 v2109 -> NONE | flatSem_Recclosure v2110 v2111
  v2112 -> NONE | flatSem_Loc v2113 v2114 -> NONE | flatSem_Vectorv vs' ->
  (match v2025 with [] -> SOME (st,Rerr (Rraise subscript_exn_v)) | (CONS
  v2120 v2121) -> NONE)) else (match v2018 with flatSem_Litv v2104 -> NONE |
  flatSem_Conv v2105 v2106 -> NONE | flatSem_Closure v2107 v2108 v2109 ->
  NONE | flatSem_Recclosure v2110 v2111 v2112 -> NONE | flatSem_Loc v2113
  v2114 -> NONE | flatSem_Vectorv vs' -> (if num_of_int (abs i7) >= LENGTH
  vs' then (match v2025 with [] -> SOME (st,Rerr (Rraise subscript_exn_v)) |
  (CONS v2120 v2121) -> NONE) else (match v2025 with [] -> SOME (st,Rval (EL
  (num_of_int (abs i7)) vs')) | (CONS v2120 v2121) -> NONE)))) | ast_Char
  v2075 -> NONE | ast_StrLit v2076 -> NONE | ast_Word8 v2077 -> NONE |
  ast_Word64 v2078 -> NONE | ast_Float64 v2079 -> NONE) | flatSem_Conv v2051
  v2052 -> NONE | flatSem_Closure v2053 v2054 v2055 -> NONE |
  flatSem_Recclosure v2056 v2057 v2058 -> NONE | flatSem_Loc v2059 v2060 ->
  NONE | flatSem_Vectorv v2061 -> NONE))) | ast_Vlength -> (match vs with []
  -> NONE | (CONS v2126 v2127) -> (match v2126 with flatSem_Litv v2152 ->
  NONE | flatSem_Conv v2153 v2154 -> NONE | flatSem_Closure v2155 v2156 v2157
  -> NONE | flatSem_Recclosure v2158 v2159 v2160 -> NONE | flatSem_Loc v2161
  v2162 -> NONE | flatSem_Vectorv vs2 -> (match v2127 with [] -> SOME
  (st,Rval (flatSem_Litv (ast_IntLit (&(LENGTH vs2))))) | (CONS v2168 v2169)
  -> NONE))) | ast_Aalloc -> (match vs with [] -> NONE | (CONS v2174 v2175)
  -> (match v2175 with [] -> NONE | (CONS v24 v2181) -> (match v2174 with
  flatSem_Litv v2206 -> (match v2206 with ast_IntLit n10 -> (if n10 < &0 then
  (match v2181 with [] -> SOME (st,Rerr (Rraise subscript_exn_v)) | (CONS
  v2240 v2241) -> NONE) else (match v2181 with [] -> UNCURRY (\(s':(flatSem_v
  store_v) list) (lnum:num). SOME (flatSem_state_refs_fupd (K s') st,Rval
  (flatSem_Loc T lnum))) (store_alloc (semanticPrimitives_Varray (REPLICATE
  (num_of_int (abs n10)) v24)) (flatSem_state_refs st)) | (CONS v2240 v2241)
  -> NONE)) | ast_Char v2231 -> NONE | ast_StrLit v2232 -> NONE | ast_Word8
  v2233 -> NONE | ast_Word64 v2234 -> NONE | ast_Float64 v2235 -> NONE) |
  flatSem_Conv v2207 v2208 -> NONE | flatSem_Closure v2209 v2210 v2211 ->
  NONE | flatSem_Recclosure v2212 v2213 v2214 -> NONE | flatSem_Loc v2215
  v2216 -> NONE | flatSem_Vectorv v2217 -> NONE))) | ast_AallocEmpty -> NONE
  | ast_AallocFixed -> UNCURRY (\(s':(flatSem_v store_v) list) (lnum:num).
  SOME (flatSem_state_refs_fupd (K s') st,Rval (flatSem_Loc T lnum)))
  (store_alloc (semanticPrimitives_Varray vs) (flatSem_state_refs st)) |
  ast_Asub -> (match vs with [] -> NONE | (CONS v2246 v2247) -> (match v2246
  with flatSem_Litv v2272 -> NONE | flatSem_Conv v2273 v2274 -> NONE |
  flatSem_Closure v2275 v2276 v2277 -> NONE | flatSem_Recclosure v2278 v2279
  v2280 -> NONE | flatSem_Loc v2281 lnum6 -> (match v2247 with [] -> NONE |
  (CONS v2288 v2289) -> (match v2288 with flatSem_Litv v2314 -> (match v2314
  with ast_IntLit i6 -> (if i6 < &0 then (match v2289 with [] -> (match
  store_lookup lnum6 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array v82 -> NONE | semanticPrimitives_Varray vs ->
  SOME (st,Rerr (Rraise subscript_exn_v)) | semanticPrimitives_Thunk v10 v11
  -> NONE)) | (CONS v2348 v2349) -> NONE) else (match v2289 with [] -> (match
  store_lookup lnum6 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array v82 -> NONE | semanticPrimitives_Varray vs ->
  (if num_of_int (abs i6) >= LENGTH vs then SOME (st,Rerr (Rraise
  subscript_exn_v)) else SOME (st,Rval (EL (num_of_int (abs i6)) vs))) |
  semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v2348 v2349) -> NONE)) |
  ast_Char v2339 -> NONE | ast_StrLit v2340 -> NONE | ast_Word8 v2341 -> NONE
  | ast_Word64 v2342 -> NONE | ast_Float64 v2343 -> NONE) | flatSem_Conv
  v2315 v2316 -> NONE | flatSem_Closure v2317 v2318 v2319 -> NONE |
  flatSem_Recclosure v2320 v2321 v2322 -> NONE | flatSem_Loc v2323 v2324 ->
  NONE | flatSem_Vectorv v2325 -> NONE)) | flatSem_Vectorv v2283 -> NONE)) |
  ast_Alength -> (match vs with [] -> NONE | (CONS v2354 v2355) -> (match
  v2354 with flatSem_Litv v2380 -> NONE | flatSem_Conv v2381 v2382 -> NONE |
  flatSem_Closure v2383 v2384 v2385 -> NONE | flatSem_Recclosure v2386 v2387
  v2388 -> NONE | flatSem_Loc v2389 n9 -> (match v2355 with [] -> (match
  store_lookup n9 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array v82 -> NONE | semanticPrimitives_Varray ws1 ->
  SOME (st,Rval (flatSem_Litv (ast_IntLit (&(LENGTH ws1))))) |
  semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v2396 v2397) -> NONE) |
  flatSem_Vectorv v2391 -> NONE)) | ast_Aupdate -> (match vs with [] -> NONE
  | (CONS v2402 v2403) -> (match v2402 with flatSem_Litv v2428 -> NONE |
  flatSem_Conv v2429 v2430 -> NONE | flatSem_Closure v2431 v2432 v2433 ->
  NONE | flatSem_Recclosure v2434 v2435 v2436 -> NONE | flatSem_Loc v2437
  lnum5 -> (match v2403 with [] -> NONE | (CONS v2444 v2445) -> (match v2445
  with [] -> NONE | (CONS v22 v2451) -> (match v2444 with flatSem_Litv v2476
  -> (match v2476 with ast_IntLit i5 -> (if i5 < &0 then (match v2451 with []
  -> (match store_lookup lnum5 (flatSem_state_refs st) with NONE -> NONE |
  SOME v2 -> (match v2 with semanticPrimitives_Refv v81 -> NONE |
  semanticPrimitives_W8array v91 -> NONE | semanticPrimitives_Varray vs ->
  SOME (st,Rerr (Rraise subscript_exn_v)) | semanticPrimitives_Thunk v111 v12
  -> NONE)) | (CONS v2510 v2511) -> NONE) else (match v2451 with [] -> (match
  store_lookup lnum5 (flatSem_state_refs st) with NONE -> NONE | SOME v2 ->
  (match v2 with semanticPrimitives_Refv v81 -> NONE |
  semanticPrimitives_W8array v91 -> NONE | semanticPrimitives_Varray vs ->
  (if num_of_int (abs i5) >= LENGTH vs then SOME (st,Rerr (Rraise
  subscript_exn_v)) else (match store_assign lnum5 (semanticPrimitives_Varray
  (LUPDATE v22 (num_of_int (abs i5)) vs)) (flatSem_state_refs st) with NONE
  -> NONE | SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval Unitv)))
  | semanticPrimitives_Thunk v111 v12 -> NONE)) | (CONS v2510 v2511) ->
  NONE)) | ast_Char v2501 -> NONE | ast_StrLit v2502 -> NONE | ast_Word8
  v2503 -> NONE | ast_Word64 v2504 -> NONE | ast_Float64 v2505 -> NONE) |
  flatSem_Conv v2477 v2478 -> NONE | flatSem_Closure v2479 v2480 v2481 ->
  NONE | flatSem_Recclosure v2482 v2483 v2484 -> NONE | flatSem_Loc v2485
  v2486 -> NONE | flatSem_Vectorv v2487 -> NONE))) | flatSem_Vectorv v2439 ->
  NONE)) | ast_Vsub_unsafe -> (match vs with [] -> NONE | (CONS v2516 v2517)
  -> (match v2517 with [] -> NONE | (CONS v2522 v2523) -> (match v2522 with
  flatSem_Litv v2548 -> (match v2548 with ast_IntLit i4 -> (match v2516 with
  flatSem_Litv v2602 -> NONE | flatSem_Conv v2603 v2604 -> NONE |
  flatSem_Closure v2605 v2606 v2607 -> NONE | flatSem_Recclosure v2608 v2609
  v2610 -> NONE | flatSem_Loc v2611 v2612 -> NONE | flatSem_Vectorv vs'' ->
  (if &0 <= i4 /\ num_of_int i4 < LENGTH vs'' then (match v2523 with [] ->
  SOME (st,Rval (EL (num_of_int i4) vs'')) | (CONS v2618 v2619) -> NONE) else
  (match v2523 with [] -> NONE | (CONS v2618 v2619) -> NONE))) | ast_Char
  v2573 -> NONE | ast_StrLit v2574 -> NONE | ast_Word8 v2575 -> NONE |
  ast_Word64 v2576 -> NONE | ast_Float64 v2577 -> NONE) | flatSem_Conv v2549
  v2550 -> NONE | flatSem_Closure v2551 v2552 v2553 -> NONE |
  flatSem_Recclosure v2554 v2555 v2556 -> NONE | flatSem_Loc v2557 v2558 ->
  NONE | flatSem_Vectorv v2559 -> NONE))) | ast_Asub_unsafe -> (match vs with
  [] -> NONE | (CONS v2624 v2625) -> (match v2624 with flatSem_Litv v2650 ->
  NONE | flatSem_Conv v2651 v2652 -> NONE | flatSem_Closure v2653 v2654 v2655
  -> NONE | flatSem_Recclosure v2656 v2657 v2658 -> NONE | flatSem_Loc v2659
  lnum4 -> (match v2625 with [] -> NONE | (CONS v2666 v2667) -> (match v2666
  with flatSem_Litv v2692 -> (match v2692 with ast_IntLit i3 -> (if i3 < &0
  then (match v2667 with [] -> (match store_lookup lnum4 (flatSem_state_refs
  st) with NONE -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv
  v7 -> NONE | semanticPrimitives_W8array v82 -> NONE |
  semanticPrimitives_Varray vs -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v2726 v2727) -> NONE) else (match v2667 with [] -> (match
  store_lookup lnum4 (flatSem_state_refs st) with NONE -> NONE | SOME v1 ->
  (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array v82 -> NONE | semanticPrimitives_Varray vs ->
  (if num_of_int (abs i3) >= LENGTH vs then NONE else SOME (st,Rval (EL
  (num_of_int (abs i3)) vs))) | semanticPrimitives_Thunk v10 v11 -> NONE)) |
  (CONS v2726 v2727) -> NONE)) | ast_Char v2717 -> NONE | ast_StrLit v2718 ->
  NONE | ast_Word8 v2719 -> NONE | ast_Word64 v2720 -> NONE | ast_Float64
  v2721 -> NONE) | flatSem_Conv v2693 v2694 -> NONE | flatSem_Closure v2695
  v2696 v2697 -> NONE | flatSem_Recclosure v2698 v2699 v2700 -> NONE |
  flatSem_Loc v2701 v2702 -> NONE | flatSem_Vectorv v2703 -> NONE)) |
  flatSem_Vectorv v2661 -> NONE)) | ast_Aupdate_unsafe -> (match vs with []
  -> NONE | (CONS v2732 v2733) -> (match v2732 with flatSem_Litv v2758 ->
  NONE | flatSem_Conv v2759 v2760 -> NONE | flatSem_Closure v2761 v2762 v2763
  -> NONE | flatSem_Recclosure v2764 v2765 v2766 -> NONE | flatSem_Loc v2767
  lnum3 -> (match v2733 with [] -> NONE | (CONS v2774 v2775) -> (match v2775
  with [] -> NONE | (CONS v19 v2781) -> (match v2774 with flatSem_Litv v2806
  -> (match v2806 with ast_IntLit i2 -> (if i2 < &0 then (match v2781 with []
  -> (match store_lookup lnum3 (flatSem_state_refs st) with NONE -> NONE |
  SOME v2 -> (match v2 with semanticPrimitives_Refv v81 -> NONE |
  semanticPrimitives_W8array v91 -> NONE | semanticPrimitives_Varray vs ->
  NONE | semanticPrimitives_Thunk v111 v12 -> NONE)) | (CONS v2840 v2841) ->
  NONE) else (match v2781 with [] -> (match store_lookup lnum3
  (flatSem_state_refs st) with NONE -> NONE | SOME v2 -> (match v2 with
  semanticPrimitives_Refv v81 -> NONE | semanticPrimitives_W8array v91 ->
  NONE | semanticPrimitives_Varray vs -> (if num_of_int (abs i2) >= LENGTH vs
  then NONE else (match store_assign lnum3 (semanticPrimitives_Varray
  (LUPDATE v19 (num_of_int (abs i2)) vs)) (flatSem_state_refs st) with NONE
  -> NONE | SOME s' -> SOME (flatSem_state_refs_fupd (K s') st,Rval Unitv)))
  | semanticPrimitives_Thunk v111 v12 -> NONE)) | (CONS v2840 v2841) ->
  NONE)) | ast_Char v2831 -> NONE | ast_StrLit v2832 -> NONE | ast_Word8
  v2833 -> NONE | ast_Word64 v2834 -> NONE | ast_Float64 v2835 -> NONE) |
  flatSem_Conv v2807 v2808 -> NONE | flatSem_Closure v2809 v2810 v2811 ->
  NONE | flatSem_Recclosure v2812 v2813 v2814 -> NONE | flatSem_Loc v2815
  v2816 -> NONE | flatSem_Vectorv v2817 -> NONE))) | flatSem_Vectorv v2769 ->
  NONE)) | ast_Aw8sub_unsafe -> (match vs with [] -> NONE | (CONS v2846
  v2847) -> (match v2846 with flatSem_Litv v2872 -> NONE | flatSem_Conv v2873
  v2874 -> NONE | flatSem_Closure v2875 v2876 v2877 -> NONE |
  flatSem_Recclosure v2878 v2879 v2880 -> NONE | flatSem_Loc v2881 lnum'' ->
  (match v2847 with [] -> NONE | (CONS v2888 v2889) -> (match v2888 with
  flatSem_Litv v2914 -> (match v2914 with ast_IntLit i' -> (if i' < &0 then
  (match v2889 with [] -> (match store_lookup lnum'' (flatSem_state_refs st)
  with NONE -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 ->
  NONE | semanticPrimitives_W8array ws -> NONE | semanticPrimitives_Varray v9
  -> NONE | semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v2948 v2949)
  -> NONE) else (match v2889 with [] -> (match store_lookup lnum''
  (flatSem_state_refs st) with NONE -> NONE | SOME v1 -> (match v1 with
  semanticPrimitives_Refv v7 -> NONE | semanticPrimitives_W8array ws -> (if
  num_of_int (abs i') >= LENGTH ws then NONE else SOME (st,Rval (flatSem_Litv
  (ast_Word8 (EL (num_of_int (abs i')) ws))))) | semanticPrimitives_Varray v9
  -> NONE | semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v2948 v2949)
  -> NONE)) | ast_Char v2939 -> NONE | ast_StrLit v2940 -> NONE | ast_Word8
  v2941 -> NONE | ast_Word64 v2942 -> NONE | ast_Float64 v2943 -> NONE) |
  flatSem_Conv v2915 v2916 -> NONE | flatSem_Closure v2917 v2918 v2919 ->
  NONE | flatSem_Recclosure v2920 v2921 v2922 -> NONE | flatSem_Loc v2923
  v2924 -> NONE | flatSem_Vectorv v2925 -> NONE)) | flatSem_Vectorv v2883 ->
  NONE)) | ast_Aw8update_unsafe -> (match vs with [] -> NONE | (CONS v2954
  v2955) -> (match v2954 with flatSem_Litv v2980 -> NONE | flatSem_Conv v2981
  v2982 -> NONE | flatSem_Closure v2983 v2984 v2985 -> NONE |
  flatSem_Recclosure v2986 v2987 v2988 -> NONE | flatSem_Loc v2989 lnum2 ->
  (match v2955 with [] -> NONE | (CONS v2996 v2997) -> (match v2997 with []
  -> NONE | (CONS v3002 v3003) -> (match v3002 with flatSem_Litv v3028 ->
  (match v3028 with ast_IntLit v3052 -> NONE | ast_Char v3053 -> NONE |
  ast_StrLit v3054 -> NONE | ast_Word8 w1 -> (match v2996 with flatSem_Litv
  v3082 -> (match v3082 with ast_IntLit i1 -> (if i1 < &0 then (match v3003
  with [] -> (match store_lookup lnum2 (flatSem_state_refs st) with NONE ->
  NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 -> NONE |
  semanticPrimitives_W8array ws -> NONE | semanticPrimitives_Varray v9 ->
  NONE | semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v3116 v3117) ->
  NONE) else (match v3003 with [] -> (match store_lookup lnum2
  (flatSem_state_refs st) with NONE -> NONE | SOME v1 -> (match v1 with
  semanticPrimitives_Refv v7 -> NONE | semanticPrimitives_W8array ws -> (if
  num_of_int (abs i1) >= LENGTH ws then NONE else (match store_assign lnum2
  (semanticPrimitives_W8array (LUPDATE w1 (num_of_int (abs i1)) ws))
  (flatSem_state_refs st) with NONE -> NONE | SOME s' -> SOME
  (flatSem_state_refs_fupd (K s') st,Rval Unitv))) |
  semanticPrimitives_Varray v9 -> NONE | semanticPrimitives_Thunk v10 v11 ->
  NONE)) | (CONS v3116 v3117) -> NONE)) | ast_Char v3107 -> NONE | ast_StrLit
  v3108 -> NONE | ast_Word8 v3109 -> NONE | ast_Word64 v3110 -> NONE |
  ast_Float64 v3111 -> NONE) | flatSem_Conv v3083 v3084 -> NONE |
  flatSem_Closure v3085 v3086 v3087 -> NONE | flatSem_Recclosure v3088 v3089
  v3090 -> NONE | flatSem_Loc v3091 v3092 -> NONE | flatSem_Vectorv v3093 ->
  NONE) | ast_Word64 v3056 -> NONE | ast_Float64 v3057 -> NONE) |
  flatSem_Conv v3029 v3030 -> NONE | flatSem_Closure v3031 v3032 v3033 ->
  NONE | flatSem_Recclosure v3034 v3035 v3036 -> NONE | flatSem_Loc v3037
  v3038 -> NONE | flatSem_Vectorv v3039 -> NONE))) | flatSem_Vectorv v2991 ->
  NONE)) | ast_ThunkOp v86 -> (match vs with [] -> NONE | (CONS v3 v8) ->
  (match v86 with AllocThunk m -> (if flatSem_bad_thunk_update m v3
  (flatSem_state_refs st) then (match v8 with [] -> NONE | (CONS v15 v16) ->
  NONE) else (match v8 with [] -> UNCURRY (\(r:(flatSem_v store_v) list)
  (n:num). SOME (flatSem_state_refs_fupd (K r) st,Rval (flatSem_Loc F n)))
  (store_alloc (semanticPrimitives_Thunk m v3) (flatSem_state_refs st)) |
  (CONS v15 v16) -> NONE)) | UpdateThunk m' -> (match v8 with [] -> NONE |
  (CONS v' v20) -> (match v3 with flatSem_Litv v33 -> NONE | flatSem_Conv v34
  v35 -> NONE | flatSem_Closure v36 v37 v38 -> NONE | flatSem_Recclosure v39
  v40 v41 -> NONE | flatSem_Loc v42 y1 -> COND v42 (\(lnum:num). (match v20
  with [] -> NONE | (CONS v47 v48) -> NONE)) (if flatSem_bad_thunk_update m'
  v' (flatSem_state_refs st) then \(lnum:num). (match v20 with [] -> NONE |
  (CONS v47 v48) -> NONE) else \(lnum:num). (match v20 with [] -> (match
  store_assign lnum (semanticPrimitives_Thunk m' v') (flatSem_state_refs st)
  with NONE -> NONE | SOME r -> SOME (flatSem_state_refs_fupd (K r) st,Rval
  (flatSem_Conv NONE []))) | (CONS v47 v48) -> NONE)) y1 | flatSem_Vectorv
  v44 -> NONE)) | ForceThunk -> NONE)) | ast_ListAppend -> (match vs with []
  -> NONE | (CONS x1 v3123) -> (match v3123 with [] -> NONE | (CONS x2 v3129)
  -> (match v3129 with [] -> (match flatSem_v_to_list x1 with NONE -> NONE |
  SOME xs -> (match flatSem_v_to_list x2 with NONE -> NONE | SOME ys -> SOME
  (st,Rval (flatSem_list_to_v (APPEND xs ys))))) | (CONS v3134 v3135) ->
  NONE))) | ast_ConfigGC -> (match vs with [] -> NONE | (CONS v3140 v3141) ->
  (match v3141 with [] -> NONE | (CONS v3146 v3147) -> (match v3146 with
  flatSem_Litv v3172 -> (match v3172 with ast_IntLit n2 -> (match v3140 with
  flatSem_Litv v3226 -> (match v3226 with ast_IntLit n1 -> (match v3147 with
  [] -> SOME (st,Rval Unitv) | (CONS v3260 v3261) -> NONE) | ast_Char v3251
  -> NONE | ast_StrLit v3252 -> NONE | ast_Word8 v3253 -> NONE | ast_Word64
  v3254 -> NONE | ast_Float64 v3255 -> NONE) | flatSem_Conv v3227 v3228 ->
  NONE | flatSem_Closure v3229 v3230 v3231 -> NONE | flatSem_Recclosure v3232
  v3233 v3234 -> NONE | flatSem_Loc v3235 v3236 -> NONE | flatSem_Vectorv
  v3237 -> NONE) | ast_Char v3197 -> NONE | ast_StrLit v3198 -> NONE |
  ast_Word8 v3199 -> NONE | ast_Word64 v3200 -> NONE | ast_Float64 v3201 ->
  NONE) | flatSem_Conv v3173 v3174 -> NONE | flatSem_Closure v3175 v3176
  v3177 -> NONE | flatSem_Recclosure v3178 v3179 v3180 -> NONE | flatSem_Loc
  v3181 v3182 -> NONE | flatSem_Vectorv v3183 -> NONE))) | ast_FFI n8 ->
  (match vs with [] -> NONE | (CONS v3266 v3267) -> (match v3267 with [] ->
  NONE | (CONS v3272 v3273) -> (match v3272 with flatSem_Litv v3298 -> NONE |
  flatSem_Conv v3299 v3300 -> NONE | flatSem_Closure v3301 v3302 v3303 ->
  NONE | flatSem_Recclosure v3304 v3305 v3306 -> NONE | flatSem_Loc v3307
  lnum1 -> (match v3266 with flatSem_Litv v3334 -> (match v3334 with
  ast_IntLit v3358 -> NONE | ast_Char v3359 -> NONE | ast_StrLit conf ->
  (match v3273 with [] -> (match store_lookup lnum1 (flatSem_state_refs st)
  with NONE -> NONE | SOME v1 -> (match v1 with semanticPrimitives_Refv v7 ->
  NONE | semanticPrimitives_W8array ws -> (match call_FFI (flatSem_state_ffi
  st) (ffi_ExtCall n8) (MAP (\(c:char). n2w (ORD c)) (explode conf)) ws with
  FFI_return t' ws' -> (match store_assign lnum1 (semanticPrimitives_W8array
  ws') (flatSem_state_refs st) with NONE -> NONE | SOME s' -> SOME
  (flatSem_state_refs_fupd (K s') (flatSem_state_ffi_fupd (K t') st),Rval
  Unitv)) | FFI_final outcome -> SOME (st,Rerr (Rabort (Rffi_error
  outcome)))) | semanticPrimitives_Varray v9 -> NONE |
  semanticPrimitives_Thunk v10 v11 -> NONE)) | (CONS v3368 v3369) -> NONE) |
  ast_Word8 v3361 -> NONE | ast_Word64 v3362 -> NONE | ast_Float64 v3363 ->
  NONE) | flatSem_Conv v3335 v3336 -> NONE | flatSem_Closure v3337 v3338
  v3339 -> NONE | flatSem_Recclosure v3340 v3341 v3342 -> NONE | flatSem_Loc
  v3343 v3344 -> NONE | flatSem_Vectorv v3345 -> NONE) | flatSem_Vectorv
  v3309 -> NONE))) | ast_Eval -> NONE | ast_Env_id -> NONE) = SOME (st',v))
  \/ (?(n7:num). op = flat_GlobalVarAlloc n7 /\ vs = []
  /\ flatSem_state_globals_fupd (K (APPEND (flatSem_state_globals st)
  (REPLICATE n7 NONE))) st = st' /\ v = Rval Unitv) \/ (?(n6:num). op =
  flat_GlobalVarInit n6 /\ ((~(n6 < LENGTH (flatSem_state_globals st)) \/
  ~(EL n6 (flatSem_state_globals st) = NONE)) \/ (?(v6:flatSem_v). vs = [v6]
  /\ flatSem_state_globals_fupd (K (LUPDATE (SOME v6) n6
  (flatSem_state_globals st))) st = st' /\ v = Rval Unitv)) /\ n6 < LENGTH
  (flatSem_state_globals st) /\ EL n6 (flatSem_state_globals st) = NONE) \/
  (?(n5:num). op = flat_GlobalVarLookup n5 /\ ((~(n5 < LENGTH
  (flatSem_state_globals st)) \/ EL n5 (flatSem_state_globals st) = NONE) \/
  vs = [] /\ st = st' /\ Rval (THE (EL n5 (flatSem_state_globals st))) = v)
  /\ n5 < LENGTH (flatSem_state_globals st) /\ IS_SOME (EL n5
  (flatSem_state_globals st))) \/ (?(n4:num) (l:num) (xs:flatSem_v list)
  (tag:num) (v3423:num option). op = flat_TagLenEq n4 l /\ vs = [flatSem_Conv
  (SOME (tag,v3423)) xs] /\ st = st' /\ Rval (flatSem_Boolv (tag = n4
  /\ LENGTH xs = l)) = v) \/ (?(l':num) (v3441:(num#num option) option)
  (xs':flatSem_v list). op = flat_LenEq l' /\ vs = [flatSem_Conv v3441 xs']
  /\ st = st' /\ Rval (flatSem_Boolv (LENGTH xs' = l')) = v) \/ (?(n3:num).
  op = flat_El n3 /\ (n3 = 0 \/ (?(v3477:(num#num option) option)
  (vs1:flatSem_v list). vs = [flatSem_Conv v3477 vs1] /\ n3 < LENGTH vs1
  /\ st = st' /\ Rval (EL n3 vs1) = v)) /\ (~(n3 = 0) \/ (?(v3458:flatSem_v).
  vs = [v3458] /\ ((?(v3477:(num#num option) option) (vs1:flatSem_v list).
  v3458 = flatSem_Conv v3477 vs1 /\ 0 < LENGTH vs1 /\ st = st' /\ Rval (HD
  vs1) = v) \/ (?(v3485:bool) (p:num) (v':flatSem_v). v3458 = flatSem_Loc
  v3485 p /\ store_lookup p (flatSem_state_refs st) = SOME
  (semanticPrimitives_Refv v') /\ st = st' /\ Rval v' = v))))) \/
  (?(v1'':flatSem_v). op = flat_Id /\ vs = [v1''] /\ st = st' /\ Rval v1'' =
  v)`,
  CHEAT_TAC);;


(* [local] *)
let fvg_v_to_flat = prove
 (`sptree_domain (find_v_globals (v_to_flat v)) SUBSET sptree_domain reachable
  /\
   ~(v_has_Eval (v_to_flat v))`,
  CHEAT_TAC);;
add_simp fvg_v_to_flat;;

let do_app_SOME_flat_state_rel = prove
 (`!reachable state removed_state op l new_state result new_removed_state.
      flat_state_rel reachable state removed_state /\ ~(op = flat_Src
        ast_Opapp) /\
      sptree_domain (find_v_globalsL l) SUBSET sptree_domain reachable /\
      sptree_domain (find_lookups (flat_App tra op [])) SUBSET sptree_domain
        reachable /\
      ALL ((~) o v_has_Eval) l ==>
          flatSem_do_app state op l = SOME (new_state,result) /\ ~(result =
            Rerr (Rabort Rtype_error)) ==> (?new_removed_state.
              flat_state_rel reachable new_state new_removed_state /\
              flatSem_do_app removed_state op l =
                  SOME (new_removed_state,result) /\
              sptree_domain (find_sem_prim_res_globals (list_result result))
                SUBSET
                  sptree_domain reachable /\
              ALL ((~) o v_has_Eval) (result_vs (list_result result)))`,
  CHEAT_TAC);;


(**************************** MAIN LEMMAS *****************************)

let flat_state_rel_pmatch = prove
 (`(!((new_state:('c,'ffi)flatSem_state)) p a env.
     flat_state_rel reachable new_state new_removed_state ==>
     flatSem_pmatch new_removed_state p a env =
     flatSem_pmatch new_state p a env) /\
   (!((new_state:('c,'ffi)flatSem_state)) p a env.
     flat_state_rel reachable new_state new_removed_state ==>
     flatSem_pmatch_list new_removed_state p a env =
     flatSem_pmatch_list new_state p a env)`,
  CHEAT_TAC);;

let flat_state_rel_pmatch_rows = prove
 (`flat_state_rel reachable new_state new_removed_state ==>
   pmatch_rows (pes:(flat_pat#flat_exp) list) new_removed_state a =
   pmatch_rows pes new_state a`,
  CHEAT_TAC);;

let pmatch_rows_find_lookups = prove
 (`pmatch_rows pes q a = Match (env',p',e') /\
   sptree_domain (find_lookupsL (MAP SND pes)) SUBSET sptree_domain
     reachable ==>
   sptree_domain (find_lookups e') SUBSET sptree_domain reachable`,
  CHEAT_TAC);;

let pmatch_not_has_Eval = prove
 (`(
   !(s:('c,'ffi)flatSem_state) p v bindings env.
   flatSem_pmatch s p v bindings = Match env /\ ~(v_has_Eval v) /\
   ALL (ALL ((~) o v_has_Eval) o flatProps_store_v_vs) (flatSem_state_refs
     s) /\
   ALL ((~) o v_has_Eval o SND) bindings ==>
   ALL ((~) o v_has_Eval o SND) env) /\ (
   !(s:('c,'ffi)flatSem_state) ps vs bindings env.
   flatSem_pmatch_list s ps vs bindings = Match env /\
   ALL ((~) o v_has_Eval) vs /\
   ALL (ALL ((~) o v_has_Eval) o flatProps_store_v_vs) (flatSem_state_refs
     s) /\
   ALL ((~) o v_has_Eval o SND) bindings ==>
   ALL ((~) o v_has_Eval o SND) env)`,
  CHEAT_TAC);;

(* has_Eval_def[local] *)
let flat_elimProof_has_Eval_def = prove
 (`(has_Eval (flat_Handle _ e pes) = (has_Eval e \/ EX has_Eval (MAP SND pes)))
  /\
   (has_Eval (flat_Con _ _ es) = EX has_Eval es) /\
   (has_Eval (flat_Fun _ _ e) = has_Eval e) /\
   (has_Eval (flat_App t op es) = (op = flat_Src ast_Eval \/ EX has_Eval
     es)) /\
   (has_Eval (flat_If t e1 e2 e3) = (has_Eval e1 \/ has_Eval e2 \/ has_Eval
     e3)) /\
   (has_Eval (flat_Mat t e pes) = (has_Eval e \/ EX has_Eval (MAP SND pes)))
     /\
   (has_Eval (flat_Let _ opt e1 e2) = (has_Eval e1 \/ has_Eval e2)) /\
   (has_Eval (flat_Letrec _ funs e) = (has_Eval e \/ EX has_Eval (MAP (SND o
     SND) funs))) /\
   (has_Eval (flat_Raise _ e) = has_Eval e) /\
   (has_Eval (flat_Var_local _ _) = F) /\
   (has_Eval (flat_Lit _ v) = F)`,
  CHEAT_TAC);;

(******** EVALUATE INDUCTION ********)

(* HOL4 flat_elimProofScript.sml:773-776: ML code, not ported *)

let evaluate_keep_flat_state_rel_eq_lemma = prove
 (`(!env ((state:('c,'ffi)flatSem_state)) exprL new_state
       result (reachable:1 spt) removed_state.
       flatSem_evaluate env state exprL = (new_state,result) /\
       sptree_domain (find_lookupsL exprL) SUBSET sptree_domain reachable /\
       flat_state_rel reachable state removed_state /\
       sptree_domain (find_env_globals env) SUBSET sptree_domain reachable
         /\
       ALL (((~)) o v_has_Eval o SND) (flatSem_environment_v env) /\
       ALL (((~)) o has_Eval) exprL /\ ~(result = Rerr (Rabort Rtype_error))
         ==> (?new_removed_state.
       flatSem_evaluate env removed_state exprL = (new_removed_state,result)
         /\
       flat_state_rel reachable new_state new_removed_state /\
       sptree_domain (find_sem_prim_res_globals result) SUBSET sptree_domain
         reachable /\
       ALL (((~)) o v_has_Eval) (result_vs result)))`,
  CHEAT_TAC);;

(******** EVALUATE SPECIALISATION ********)

let evaluate_sing_keep_flat_state_rel_eq = prove
 (`!env ((state:('c,'ffi)flatSem_state)) exprL new_state result expr
     reachable removed_state.
     flatSem_evaluate (flatSem_environment_v_fupd (K []) env) state exprL =
       (new_state,result) /\
     flat_state_rel reachable state removed_state /\
     exprL = [expr] /\
     keep reachable expr /\
     sptree_domain (find_lookups expr) SUBSET sptree_domain reachable /\
     ~(has_Eval expr) /\ ~(result = Rerr (Rabort Rtype_error)) ==>
       (?new_removed_state.
       flatSem_evaluate (flatSem_environment_v_fupd (K []) env)
         removed_state exprL = (new_removed_state,result) /\
       flat_state_rel reachable new_state new_removed_state)`,
  CHEAT_TAC);;

(******** EVALUATE_DEC ********)

let evaluate_dec_flat_state_rel = prove
 (`!((state:('c,'ffi)flatSem_state)) dec new_state result
     reachable removed_state.
     evaluate_dec state dec = (new_state,result) /\
     decs_closed reachable [dec] /\
     flat_state_rel reachable state removed_state /\ keep reachable dec /\
     ~(has_Eval_dec dec) /\ ~(result = SOME (Rabort Rtype_error)) ==>
       (?new_removed_state.
       evaluate_dec removed_state dec =
           (new_removed_state,result) /\
       flat_state_rel reachable new_state new_removed_state)`,
  CHEAT_TAC);;

let total_pat_IMP = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env res.
      flatSem_pmatch s p v env = res /\ total_pat p ==> ~(res = No_match))
        /\
   (!(s:('c,'ffi)flatSem_state) ps vs env res.
      LENGTH ps = LENGTH vs /\
      flatSem_pmatch_list s ps vs env = res /\
      total_pat_list ps ==> ~(res = No_match))`,
  CHEAT_TAC);;

let EXISTS_total_pat = prove
 (`EX total_pat (MAP FST pes) ==> ~(pmatch_rows pes new_state v = No_match)`,
  CHEAT_TAC);;


(********************** CASE: *NOT* keep reachable h ***********************)

(******** EVALUATE MUTUAL INDUCTION ********)

let evaluate_flat_state_rel_lemma = prove
 (`(!env ((state:('c,'ffi)flatSem_state)) exprL new_state result
       reachable removed_state.
       flatSem_evaluate env state exprL = (new_state,result) /\
       ALL flat_elim_is_pure exprL /\
       ALL (((~)) o v_has_Eval o SND) (flatSem_environment_v env) /\
       ALL (((~)) o has_Eval) exprL /\
       ALL (\e. (\t. t = LN) (inter (find_loc e) reachable)) exprL /\
       flat_state_rel reachable state removed_state /\ ~(result = Rerr
         (Rabort Rtype_error)) ==> (?values. flat_state_rel reachable new_state
         removed_state /\
       result = Rval values /\
       ALL (((~)) o v_has_Eval) values))`,
  CHEAT_TAC);;

(******** EVALUATE SPECIALISATION ********)

let evaluate_sing_notKeep_flat_state_rel = prove
 (`!env state exprL new_state result expr
       reachable removed_state.
       flatSem_evaluate (flatSem_environment_v_fupd (K []) env) state exprL
         = (new_state,result) /\
       exprL = [expr] /\
       ~(has_Eval expr) /\
       ~(keep reachable expr) /\
       flat_state_rel reachable state removed_state /\ ~(result = Rerr
         (Rabort Rtype_error)) ==> flat_state_rel reachable new_state
         removed_state /\
       (?(value:flatSem_v). result = Rval [value])`,
  CHEAT_TAC);;


(******************************* MAIN PROOFS ******************************)

let flat_decs_removal_lemma = prove
 (`!((state:('c,'ffi)flatSem_state)) decs new_state result
      reachable removed_decs removed_state.
      flatSem_evaluate_decs state decs = (new_state,result) /\ ~(result =
        SOME (Rabort Rtype_error)) /\
      remove_unreachable reachable decs = removed_decs /\
      flat_state_rel reachable state removed_state /\
      ALL ((~) o has_Eval_dec) decs /\
      decs_closed reachable decs ==> (?new_removed_state. flatSem_state_ffi
      new_removed_state = flatSem_state_ffi new_state /\
      flatSem_evaluate_decs removed_state removed_decs =
          (new_removed_state,result))`,
  CHEAT_TAC);;

let flat_removal_thm = prove
 (`!ffi k decs new_state result roots tree
       reachable removed_decs.
       flatSem_evaluate_decs (flatSem_initial_state ffi k ec) decs =
         (new_state,result) /\ ~(result = SOME (Rabort Rtype_error)) /\
       (roots,tree) = analyse_code decs /\
       reachable = closure_spt roots tree /\
       ~(EX has_Eval_dec decs) /\
       remove_unreachable reachable decs = removed_decs ==> (?s.
         flatSem_state_ffi
       s = flatSem_state_ffi new_state /\
       flatSem_evaluate_decs (flatSem_initial_state ffi k ec) removed_decs
         = (s,result))`,
  CHEAT_TAC);;

let flat_remove_eval_sim = prove
 (`flatProps_eval_sim ffi ds1 (remove_flat_prog ds1) ec ec
                    (\d1 d2. d2 = remove_flat_prog d1) F`,
  CHEAT_TAC);;

let flat_remove_semantics =
  SIMP_RULE [] (MATCH_MP (REWRITE_RULE [GSYM IMP_IMP]
  flatProps_IMP_semantics_eq) flat_remove_eval_sim);;

(* syntactic results *)

(* [local] *)
let elist_globals_filter = prove
 (`flatProps_elist_globals ds = EMPTY_BAG ==>
    flatProps_elist_globals (FILTER P ds) = EMPTY_BAG`,
  CHEAT_TAC);;

(* [local] *)
let esgc_free_filter = prove
 (`ALL flatProps_esgc_free ds ==>
    ALL flatProps_esgc_free (FILTER P ds)`,
  CHEAT_TAC);;

(* [local] *)
let elist_globals_filter_SUB_BAG = prove
 (`flatProps_elist_globals (FILTER P ds) <=
    flatProps_elist_globals ds`,
  CHEAT_TAC);;

let remove_flat_prog_elist_globals_eq_empty = prove
 (`flatProps_elist_globals ds = EMPTY_BAG ==>
   flatProps_elist_globals (remove_flat_prog ds) = EMPTY_BAG`,
  CHEAT_TAC);;

let remove_flat_prog_esgc_free = prove
 (`ALL flatProps_esgc_free ds ==>
   ALL flatProps_esgc_free (remove_flat_prog ds)`,
  CHEAT_TAC);;

let remove_flat_prog_sub_bag = prove
 (`flatProps_elist_globals (remove_flat_prog ds) <=
   flatProps_elist_globals ds`,
  CHEAT_TAC);;

let remove_flat_prog_distinct_globals = prove
 (`BAG_ALL_DISTINCT (flatProps_elist_globals ds) ==>
   BAG_ALL_DISTINCT (flatProps_elist_globals (remove_flat_prog ds))`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
