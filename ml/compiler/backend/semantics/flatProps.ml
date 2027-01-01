(* ======================================================== *)
(*  flatProps: ported from HOL4's
    compiler/backend/semantics/flatPropsScript.sml
    A proof theory, with 16 definitions and 79 theorems.  Needed by
    backendProof.ml, flat_elimProof.ml, flat_patternProof.ml,
    flat_to_closProof.ml and source_to_flatProof.ml.  *)
(* ======================================================== *)

(*
  Properties about flatLang and its semantics
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/flatLang.ml";;
needs "compiler/backend/semantics/flatSem.ml";;
needs "lib/lprefix_lub.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "flatProps"
  ["ast"; "evaluateProps"; "flatLang"; "flatSem"; "semanticPrimitivesProps"];;

let _ = do_list hide_constant ["C"];;

let ctor_same_type_OPTREL = prove
 (`!c1 c2. flatSem_ctor_same_type c1 c2 <=> OPTREL (inv_image (=) SND) c1 c2`,
  CHEAT_TAC);;

let pats_bindings_FLAT_MAP = prove
 (`!ps. flat_pats_bindings ps = FLAT (REVERSE (MAP (\p. flat_pat_bindings p)
  ps))`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:31-33: the ML values that the definitions below
   antiquote *)

let pmatch_state = prove
 (`(!(st) p v l (st') res.
     flatSem_pmatch st p v l = res /\ flatSem_state_refs
     st = flatSem_state_refs st' ==> flatSem_pmatch st' p v l = res) /\
   (!(st) p vs l (st') res.
     flatSem_pmatch_list st p vs l = res /\ flatSem_state_refs
     st = flatSem_state_refs st' ==> flatSem_pmatch_list st' p vs l = res)`,
  CHEAT_TAC);;

(* pmatch_extend *)
let flatProps_pmatch_extend = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env env' env''.
    flatSem_pmatch s p v env = Match env' ==>
    (?env''. env' = APPEND env'' env /\ MAP FST env'' = flat_pat_bindings
      p)) /\
   (!(s:('c,'ffi)flatSem_state) ps vs env env' env''.
    flatSem_pmatch_list s ps vs env = Match env' ==>
    (?env''. env' = APPEND env'' env /\ MAP FST env'' = flat_pats_bindings
      ps))`,
  CHEAT_TAC);;

let pmatch_bindings = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env r.
      flatSem_pmatch s p v env = Match r ==>
      MAP FST r = APPEND (flat_pat_bindings p) (MAP FST env)) /\
   (!(s:('c,'ffi)flatSem_state) ps vs env r.
     flatSem_pmatch_list s ps vs env = Match r ==>
     MAP FST r = APPEND (flat_pats_bindings ps) (MAP FST env))`,
  CHEAT_TAC);;

let pmatch_length = prove
 (`!(s:('c,'ffi)flatSem_state) p v env r.
      flatSem_pmatch s p v env = Match r ==>
      LENGTH r = LENGTH (flat_pat_bindings p) + LENGTH env`,
  CHEAT_TAC);;

let pmatch_any_match = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env env'. flatSem_pmatch s p v env = Match
  env' ==>
      (!env. ?env'. flatSem_pmatch s p v env = Match env')) /\
   (!(s:('c,'ffi)flatSem_state) ps vs env env'. flatSem_pmatch_list s ps vs
     env = Match env' ==>
      (!env. ?env'. flatSem_pmatch_list s ps vs env = Match env'))`,
  CHEAT_TAC);;

let pmatch_any_no_match = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env. flatSem_pmatch s p v env = No_match
  ==>
       (!env. flatSem_pmatch s p v env = No_match)) /\
    (!(s:('c,'ffi)flatSem_state) ps vs env. flatSem_pmatch_list s ps vs env
      = No_match ==>
       (!env. flatSem_pmatch_list s ps vs env = No_match))`,
  CHEAT_TAC);;

let pmatch_any_match_error = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env. flatSem_pmatch s p v env =
  Match_type_error ==>
       (!env. flatSem_pmatch s p v env = Match_type_error)) /\
   (!(s:('c,'ffi)flatSem_state) ps vs env. flatSem_pmatch_list s ps vs env =
     Match_type_error ==>
       (!env. flatSem_pmatch_list s ps vs env = Match_type_error))`,
  CHEAT_TAC);;

let pmatch_list_pairwise = prove
 (`!ps vs (s:('c,'ffi)flatSem_state) env env'.
      flatSem_pmatch_list s ps vs env = Match env' ==>
      ALL2 (\p v. !env. ?env'. flatSem_pmatch s p v env = Match env') ps
        vs`,
  CHEAT_TAC);;

let pmatch_list_snoc_nil = prove
 (`!p ps v vs (s:('c,'ffi)flatSem_state) env.
       (flatSem_pmatch_list s [] (SNOC v vs) env = Match_type_error) /\
       (flatSem_pmatch_list s (SNOC p ps) [] env = Match_type_error)`,
  CHEAT_TAC);;
add_simp pmatch_list_snoc_nil;;

(* pmatch_list_append *)
let flatProps_pmatch_list_append = prove
 (`!ps vs ps' vs' s env. LENGTH ps = LENGTH vs ==>
      flatSem_pmatch_list s (APPEND ps ps') (APPEND vs vs') env =
      (match flatSem_pmatch_list s ps vs env with Match env' ->
        flatSem_pmatch_list s ps' vs' env'
      | Match_type_error -> Match_type_error
      | No_match ->
          (match flatSem_pmatch_list s ps' vs' env with Match_type_error ->
            Match_type_error
          | _ -> No_match))`,
  CHEAT_TAC);;

let pmatch_list_snoc = prove
 (`!ps vs p v (s:('c,'ffi)flatSem_state) env. LENGTH ps = LENGTH vs ==>
      flatSem_pmatch_list s (SNOC p ps) (SNOC v vs) env =
      (match flatSem_pmatch_list s ps vs env with Match env' ->
        flatSem_pmatch s p v env'
      | Match_type_error -> Match_type_error
      | No_match ->
          (match flatSem_pmatch s p v env with Match_type_error ->
            Match_type_error
          | _ -> No_match))`,
  CHEAT_TAC);;

let map_match_eq_case = prove
 (`map_match f v = (match v with Match m -> Match (f m) | _ -> v)`,
  CHEAT_TAC);;

(* pmatch_append *)
let flatProps_pmatch_append = prove
 (`(!(s:('c,'ffi)flatSem_state) p v env pred_env.
     map_match (\l. APPEND l tail_env) (flatSem_pmatch s p v env) =
       flatSem_pmatch s p v (APPEND env tail_env)) /\
   (!(s:('c,'ffi)flatSem_state) ps vs env n.
     map_match (\l. APPEND l tail_env) (flatSem_pmatch_list s ps vs env) =
      flatSem_pmatch_list s ps vs (APPEND env tail_env))`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:217-221: HOL4 computes this statement *)
let pmatch_nil = prove
 (`(!(v:flatSem_v) (tail_env:(mlstring#flatSem_v) list)
  (s:('c,'ffi)flatSem_state) (p:flat_pat). flatSem_pmatch s p v tail_env =
  map_match (\(c_y:(mlstring#flatSem_v) list). APPEND c_y tail_env)
  (flatSem_pmatch s p v [])) /\ (!(vs:flatSem_v list)
  (tail_env:(mlstring#flatSem_v) list) (s:('c,'ffi)flatSem_state)
  (ps:flat_pat list). flatSem_pmatch_list s ps vs tail_env = map_match
  (\(c_y:(mlstring#flatSem_v) list). APPEND c_y tail_env)
  (flatSem_pmatch_list s ps vs []))`,
  CHEAT_TAC);;

let pmatch_ignore_clock = prove
 (`flatSem_pmatch (flatSem_state_clock_fupd (K s') s) p v env = flatSem_pmatch
  s p v env /\
   flatSem_pmatch_list (flatSem_state_clock_fupd (K s') s) ps vs env =
     flatSem_pmatch_list s ps vs env`,
  CHEAT_TAC);;

let pmatch_rows_ignore_clock = prove
 (`!pes s v c.
     pmatch_rows pes (flatSem_state_clock_fupd (K c) s) v = pmatch_rows
       pes s v`,
  CHEAT_TAC);;
add_simp pmatch_rows_ignore_clock;;

let pmatch_rows_IMP_pmatch = prove
 (`pmatch_rows pes s v = Match (env',p',e') ==>
   flatSem_pmatch s p' v [] = Match env' /\ MEM (p',e') pes`,
  CHEAT_TAC);;

(* build_rec_env_help_lem[local] *)
let flatProps_build_rec_env_help_lem = prove
 (`!funs env funs'.
   ITLIST (\(f,x,e) env'. CONS (f,flatSem_Recclosure env funs' f) env')
     funs env' = APPEND (MAP (\(fn,n,e). (fn,flatSem_Recclosure env funs'
     fn)) funs) env'`,
  CHEAT_TAC);;

(* Alternate definition for build_rec_env *)
(* build_rec_env_merge *)
let flatProps_build_rec_env_merge = prove
 (`!funs funs' env env'.
    flatSem_build_rec_env funs env env' = APPEND (MAP (\(fn,n,e).
      (fn,flatSem_Recclosure env funs fn)) funs) env'`,
  CHEAT_TAC);;

(* evaluate_length *)
let flatProps_evaluate_length = prove
 (`(!env (s:('c,'ffi)flatSem_state) ls s' vs.
      flatSem_evaluate env s ls = (s',Rval vs) ==> LENGTH vs = LENGTH ls)`,
  CHEAT_TAC);;

(* evaluate_cons *)
let flatProps_evaluate_cons = prove
 (`flatSem_evaluate env s (CONS e es) =
   (match flatSem_evaluate env s [e] with (s,Rval v) ->
      (match flatSem_evaluate env s es with (s,Rval vs) -> (s,Rval (APPEND v
        vs))
       | r -> r)
    | r -> r)`,
  CHEAT_TAC);;

(* evaluate_sing *)
let flatProps_evaluate_sing = prove
 (`(flatSem_evaluate env s [e] = (s',Rval vs) ==> (?y. vs = [y]))`,
  CHEAT_TAC);;

(* evaluate_append *)
let flatProps_evaluate_append = prove
 (`flatSem_evaluate env s (APPEND l1 l2) =
   match flatSem_evaluate env s l1 with (s,Rval v1) ->
     (match flatSem_evaluate env s l2 with (s,Rval v2) -> (s,Rval (APPEND v1
       v2))
      | r -> r)
   | r -> r`,
  CHEAT_TAC);;

let do_app_state_unchanged = prove
 (`!c s op vs s' r. flatSem_do_app s op vs = SOME (s',r) ==>
  flatSem_state_eval_config
      s' = flatSem_state_eval_config s`,
  CHEAT_TAC);;

(* evaluate_decs_append *)
let flatProps_evaluate_decs_append = prove
 (`!s ds1 s1 s2 r ds2.
     flatSem_evaluate_decs s (APPEND ds1 ds2) =
     (match flatSem_evaluate_decs s ds1 with (s1,NONE) ->
       flatSem_evaluate_decs s1 ds2
       | (s1,SOME err) -> (s1,SOME err))`,
  CHEAT_TAC);;

(* do_app_add_to_clock[local] *)
let flatProps_do_app_add_to_clock = prove
 (`flatSem_do_app (s:('c,'ffi)flatSem_state) op es = SOME (t,r) ==>
    flatSem_do_app (flatSem_state_clock_fupd (K (flatSem_state_clock s + k))
      s) op es =
      SOME (flatSem_state_clock_fupd (K (flatSem_state_clock t + k)) t,r)`,
  CHEAT_TAC);;

(* [local] *)
let do_app_add_to_clock_NONE = prove
 (`flatSem_do_app (s:('c,'ffi)flatSem_state) op es = NONE ==>
    flatSem_do_app (flatSem_state_clock_fupd (K (flatSem_state_clock s +
      k)) s) op es = NONE`,
  CHEAT_TAC);;

(* evaluate_add_to_clock *)
let flatProps_evaluate_add_to_clock = prove
 (`(!env (s:('c,'ffi)flatSem_state) es s' r.
       flatSem_evaluate env s es = (s',r) /\ ~(r = Rerr (Rabort
         Rtimeout_error)) ==>
       flatSem_evaluate env (flatSem_state_clock_fupd (K
         (flatSem_state_clock s + extra)) s) es =
         (flatSem_state_clock_fupd (K (flatSem_state_clock s' + extra))
           s',r)) /\
   (!(s:('c,'ffi)flatSem_state) d s' r.
       evaluate_dec s d = (s',r) /\ ~(r = SOME (Rabort Rtimeout_error)) ==>
       evaluate_dec (flatSem_state_clock_fupd (K (flatSem_state_clock s +
         extra)) s) d =
         (flatSem_state_clock_fupd (K (flatSem_state_clock s' + extra))
           s',r)) /\
   (!(s:('c,'ffi)flatSem_state) ds s' r.
       flatSem_evaluate_decs s ds = (s',r) /\ ~(r = SOME (Rabort
         Rtimeout_error)) ==>
       flatSem_evaluate_decs (flatSem_state_clock_fupd (K
         (flatSem_state_clock s + extra)) s) ds =
         (flatSem_state_clock_fupd (K (flatSem_state_clock s' + extra))
           s',r))`,
  CHEAT_TAC);;

(* evaluate_decs_add_to_clock *)
let flatProps_evaluate_decs_add_to_clock = prove
 (`!decs s s' r. ~(r = SOME (Rabort Rtimeout_error)) /\
    flatSem_evaluate_decs s decs = (s',r) ==>
    flatSem_evaluate_decs (flatSem_state_clock_fupd (K (flatSem_state_clock
      s + extra)) s) decs =
    (flatSem_state_clock_fupd (K (flatSem_state_clock s' + extra)) s',r)`,
  CHEAT_TAC);;

(* do_app_io_events_mono *)
let flatProps_do_app_io_events_mono = prove
 (`flatSem_do_app (s:('c,'ffi)flatSem_state) op vs = SOME (t,r) ==>
  ffi_state_io_events (flatSem_state_ffi
   s) <<= ffi_state_io_events (flatSem_state_ffi t)`,
  CHEAT_TAC);;

(* evaluate_io_events_mono *)
let flatProps_evaluate_io_events_mono = prove
 (`(!env (s:('c,'ffi)flatSem_state) es. ffi_state_io_events (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi (FST (flatSem_evaluate
        env s es)))) /\
   (!(s:('c,'ffi)flatSem_state) d. ffi_state_io_events (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi (FST (evaluate_dec s
        d)))) /\
   (!(s:('c,'ffi)flatSem_state) ds. ffi_state_io_events (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi (FST
        (flatSem_evaluate_decs s ds))))`,
  CHEAT_TAC);;

let evaluate_io_events_mono_IMP = prove
 (`(flatSem_evaluate env s es = (s',r) ==> ffi_state_io_events
  (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi s')) /\
   (evaluate_dec s d = (s',r') ==> ffi_state_io_events (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi s')) /\
   (flatSem_evaluate_decs s ds = (s',r'') ==> ffi_state_io_events
     (flatSem_state_ffi
      s) <<= ffi_state_io_events (flatSem_state_ffi s'))`,
  CHEAT_TAC);;

(* with_clock_ffi *)
let flatProps_with_clock_ffi = prove
 (`flatSem_state_ffi
      (flatSem_state_clock_fupd (K k) s) = flatSem_state_ffi s`,
  CHEAT_TAC);;

(* evaluate_add_to_clock_io_events_mono *)
let flatProps_evaluate_add_to_clock_io_events_mono = prove
 (`(!env (s:('c,'ffi)flatSem_state) es. ffi_state_io_events (flatSem_state_ffi
       (FST (flatSem_evaluate env s es))) <<= ffi_state_io_events
         (flatSem_state_ffi
       (FST (flatSem_evaluate env (flatSem_state_clock_fupd (K
         (flatSem_state_clock s + extra)) s) es)))) /\
   (!(s:('c,'ffi)flatSem_state) d. ffi_state_io_events (flatSem_state_ffi
       (FST (evaluate_dec s d))) <<= ffi_state_io_events (flatSem_state_ffi
       (FST (evaluate_dec (flatSem_state_clock_fupd (K (flatSem_state_clock
         s + extra)) s) d)))) /\
   (!(s:('c,'ffi)flatSem_state) ds. ffi_state_io_events (flatSem_state_ffi
       (FST (flatSem_evaluate_decs s ds))) <<= ffi_state_io_events
         (flatSem_state_ffi
       (FST (flatSem_evaluate_decs (flatSem_state_clock_fupd (K
         (flatSem_state_clock s + extra)) s) ds))))`,
  CHEAT_TAC);;

let evaluate_dec_io_events_mono = prove
 (`!z y. ffi_state_io_events (flatSem_state_ffi
      y) <<= ffi_state_io_events (flatSem_state_ffi (FST (evaluate_dec y
        z)))`,
  CHEAT_TAC);;

let evaluate_dec_add_to_clock_io_events_mono = prove
 (`!prog (s:('c,'ffi)flatSem_state) extra. ffi_state_io_events
  (flatSem_state_ffi
    (FST (evaluate_dec s prog))) <<= ffi_state_io_events (flatSem_state_ffi
    (FST (evaluate_dec (flatSem_state_clock_fupd (K (flatSem_state_clock s
      + extra)) s) prog)))`,
  CHEAT_TAC);;

let evaluate_decs_io_events_mono = prove
 (`!ds (s:('c,'ffi)flatSem_state) s' y. flatSem_evaluate_decs s ds = (s',y) ==>
  ffi_state_io_events (flatSem_state_ffi
    s) <<= ffi_state_io_events (flatSem_state_ffi s')`,
  CHEAT_TAC);;

(* evaluate_decs_add_to_clock_io_events_mono *)
let flatProps_evaluate_decs_add_to_clock_io_events_mono = prove
 (`!ds (s:('c,'ffi)flatSem_state) extra. ffi_state_io_events (flatSem_state_ffi
     (FST (flatSem_evaluate_decs s ds))) <<= ffi_state_io_events
       (flatSem_state_ffi
     (FST (flatSem_evaluate_decs (flatSem_state_clock_fupd (K
       (flatSem_state_clock s + extra)) s) ds)))`,
  CHEAT_TAC);;

let evaluate_MAP_Var_local = prove
 (`MAP (ALOOKUP (flatSem_environment_v env)) xs = MAP SOME vs ==>
   flatSem_evaluate env s (MAP (flat_Var_local t) xs) = (s,Rval vs)`,
  CHEAT_TAC);;

let bind_locals_list_def = new_definition
  `bind_locals_list ts ks = MAP2 (\t x. (flat_Var_local t x)) ts ks`;;

let evaluate_vars = prove
 (`!env s kvs env' ks vs ts.
    ALL_DISTINCT (MAP FST kvs) /\
    DISJOINT (set_of_list (MAP FST kvs)) (set_of_list (MAP FST env'))
      /\ flatSem_environment_v
    env = APPEND env' kvs /\ ks = MAP FST kvs /\ vs = MAP SND kvs /\
    LENGTH ts = LENGTH ks ==>
    flatSem_evaluate env s (bind_locals_list ts ks) = (s,Rval vs)`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:546-605: code that the source has in a comment *)

(* pmatch_list_MAP_Pvar *)
let flatProps_pmatch_list_MAP_Pvar = prove
 (`!xs vs. LENGTH xs = LENGTH vs ==>
   flatSem_pmatch_list s (MAP flat_Pvar xs) vs [] = Match (REVERSE (ZIP xs
     vs))`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_decs_add_to_clock_initial_state = prove
 (`~(r = SOME (Rabort Rtimeout_error)) /\
      flatSem_evaluate_decs (flatSem_initial_state ffi k ec) decs = (s',r)
        ==>
      flatSem_evaluate_decs (flatSem_initial_state ffi (ck + k) ec) decs =
      (flatSem_state_clock_fupd (K (flatSem_state_clock s' + ck)) s',r)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_decs_add_to_clock_initial_state_io_events_mono = prove
 (`flatSem_evaluate_decs (flatSem_initial_state ffi k ec) prog = (s',r) ==>
  ffi_state_io_events (flatSem_state_ffi
    s') <<= ffi_state_io_events (flatSem_state_ffi
    (FST (flatSem_evaluate_decs (flatSem_initial_state ffi (k + ck) ec)
      prog)))`,
  CHEAT_TAC);;

(* initial_state_with_clock[local] *)
let flatProps_initial_state_with_clock = prove
 (`(flatSem_state_clock_fupd (K (flatSem_state_clock (flatSem_initial_state ffi
  k ec) + ck)) (flatSem_initial_state ffi k ec)) =
    flatSem_initial_state ffi (k + ck) ec`,
  CHEAT_TAC);;

(* [local] *)
let SND_SND_lemma = prove
 (`(SND x) = y <=> (?y1. x = (y1,y))`,
  CHEAT_TAC);;

let flatProps_eval_sim_def = new_definition
  `flatProps_eval_sim ffi ds1 ds2 ec ec2 rel allow_fail =
     (!k res1 s2.
       flatSem_evaluate_decs (flatSem_initial_state ffi k ec) ds1 =
         (s2,res1) /\
       (allow_fail \/ ~(res1 = SOME (Rabort Rtype_error))) /\
       rel ds1 ds2 ==>
       (?ck res2 t2.
         flatSem_evaluate_decs (flatSem_initial_state ffi (k + ck) ec2) ds2
           =
           (t2,res2) /\ flatSem_state_ffi
         s2 = flatSem_state_ffi t2 /\
         (res1 = NONE ==> res2 = NONE) /\
         (!v. res1 = SOME (Rraise v) ==> (?v1. res2 = SOME (Rraise v1))) /\
         (!a. res1 = SOME (Rabort a) ==> res2 = SOME (Rabort a))))`;;

(* IMP_semantics_eq *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let flatProps_IMP_semantics_eq = prove
 (cake_as_vars (fun () ->
    `flatProps_eval_sim ffi ds1 ds2 ec ec2 rel F /\ ~(flatSem_semantics ec
  (ffi:'ffi ffi_state) ds1 = ffi_Fail) ==>
     rel ds1 ds2 ==>
     flatSem_semantics ec ffi ds1 =
     flatSem_semantics ec2 ffi ds2`),
  CHEAT_TAC);;

let flatProps_op_gbag_def = new_definition
  `flatProps_op_gbag x1 =
   match x1 with
     flat_GlobalVarInit n -> BAG_INSERT n EMPTY_BAG
   | _ -> EMPTY_BAG`;;

let flatProps_set_globals_def,flatProps_set_globals_ind =
  assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`flatProps_set_globals (flat_Raise t e) = flatProps_set_globals e`;
   `flatProps_set_globals (flat_Handle t e pes) = (BAG_UNION)
    (flatProps_set_globals e) (flatProps_elist_globals (MAP SND pes))`;
   `flatProps_set_globals (flat_Con t id es) = flatProps_elist_globals es`;
   `flatProps_set_globals (flat_Fun t v e) = flatProps_set_globals e`;
   `flatProps_set_globals (flat_App t op es) = (BAG_UNION)
    (flatProps_elist_globals es) (flatProps_op_gbag op)`;
   `flatProps_set_globals (flat_If t e1 e2 e3) = (BAG_UNION) ((BAG_UNION)
    (flatProps_set_globals e1) (flatProps_set_globals e2))
    (flatProps_set_globals e3)`;
   `flatProps_set_globals (flat_Mat t e pes) = (BAG_UNION)
    (flatProps_set_globals e) (flatProps_elist_globals (MAP SND pes))`;
   `flatProps_set_globals (flat_Let t v e1 e2) = (BAG_UNION)
    (flatProps_set_globals e1) (flatProps_set_globals e2)`;
   `flatProps_set_globals (flat_Letrec t fs e) = (BAG_UNION)
    (flatProps_set_globals e) (flatProps_elist_globals (MAP (SND o SND)
    fs))`;
   `flatProps_set_globals _ = EMPTY_BAG`;
   `flatProps_elist_globals [] = EMPTY_BAG`;
   `flatProps_elist_globals (CONS e es) = (BAG_UNION)
    (flatProps_set_globals e) (flatProps_elist_globals es)`];;
add_simp flatProps_set_globals_def;;


make_size "flat_exp";;
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 flatPropsScript.sml:850-856: the tactic that proves the termination *)
let flatProps_esgc_free_def,flatProps_esgc_free_ind = define_wf
  `MEASURE flat_exp_size`
  `flatProps_esgc_free x1 =
     match x1 with
       flat_Raise t e -> flatProps_esgc_free e
     | flat_Handle t e pes ->
       flatProps_esgc_free e /\ ALL flatProps_esgc_free (MAP SND pes)
     | flat_Con t id es -> ALL flatProps_esgc_free es
     | flat_Fun t v e -> flatProps_set_globals e = EMPTY_BAG
     | flat_App t op es -> ALL flatProps_esgc_free es
     | flat_If t e1 e2 e3 ->
       flatProps_esgc_free e1 /\ flatProps_esgc_free e2
         /\ flatProps_esgc_free e3
     | flat_Mat t e pes -> flatProps_esgc_free e /\ ALL flatProps_esgc_free
       (MAP SND pes)
     | flat_Let t v e1 e2 -> flatProps_esgc_free e1 /\ flatProps_esgc_free
       e2
     | flat_Letrec t fs e ->
       flatProps_esgc_free e /\ flatProps_elist_globals (MAP (SND o SND) fs)
         = EMPTY_BAG
     | _ -> T`;;

(* HOL4 flatPropsScript.sml:858-859: HOL4 computes this statement *)
(* esgc_free_def[compute,allow_rebind] *)
let flatProps_esgc_free_def = prove
 (`(flatProps_esgc_free (flat_Raise (t1:tra) (e:flat_exp)) <=>
  flatProps_esgc_free e) /\ (flatProps_esgc_free (flat_Handle t1 e
  (pes:(flat_pat#flat_exp) list)) <=> flatProps_esgc_free e /\ ALL
  flatProps_esgc_free (MAP SND pes)) /\ (flatProps_esgc_free (flat_Con t1
  (id:(num#num option) option) (es:flat_exp list)) <=> ALL
  flatProps_esgc_free es) /\ (flatProps_esgc_free (flat_Fun (t:mlstring)
  (v1:mlstring) e) <=> flatProps_set_globals e = EMPTY_BAG)
  /\ (flatProps_esgc_free (flat_App t1 (op:flat_op) es) <=> ALL
  flatProps_esgc_free es) /\ (flatProps_esgc_free (flat_If t1 (e1:flat_exp)
  (e2:flat_exp) (e3:flat_exp)) <=> flatProps_esgc_free e1
  /\ flatProps_esgc_free e2 /\ flatProps_esgc_free e3)
  /\ (flatProps_esgc_free (flat_Mat t1 e pes) <=> flatProps_esgc_free e
  /\ ALL flatProps_esgc_free (MAP SND pes)) /\ (flatProps_esgc_free (flat_Let
  t1 (v:mlstring option) e1 e2) <=> flatProps_esgc_free e1
  /\ flatProps_esgc_free e2) /\ (flatProps_esgc_free (flat_Letrec t
  (fs:(mlstring#mlstring#flat_exp) list) e) <=> flatProps_esgc_free e
  /\ flatProps_elist_globals (MAP (SND o SND) fs) = EMPTY_BAG)
  /\ flatProps_esgc_free (flat_Lit (v6:tra) (v7:lit)) /\ flatProps_esgc_free
  (flat_Var_local (v11:tra) (v12:mlstring))`,
  CHEAT_TAC);;
add_simp flatProps_esgc_free_def;;

let elist_globals_eq_empty = prove
 (`flatProps_elist_globals l = EMPTY_BAG <=> (!e. MEM e l ==>
  flatProps_set_globals e = EMPTY_BAG)`,
  CHEAT_TAC);;

(* elist_globals_append *)
let flatProps_elist_globals_append = prove
 (`flatProps_elist_globals (APPEND xs ys) = (BAG_UNION)
  (flatProps_elist_globals xs) (flatProps_elist_globals ys)`,
  CHEAT_TAC);;

(* elist_globals_FOLDR *)
let flatProps_elist_globals_FOLDR = prove
 (`flatProps_elist_globals es = ITLIST (BAG_UNION) (MAP flatProps_set_globals
  es) EMPTY_BAG`,
  CHEAT_TAC);;

let elist_globals_REVERSE = prove
 (`flatProps_elist_globals (REVERSE es) = flatProps_elist_globals es`,
  CHEAT_TAC);;

(* initial_state_clock *)
let flatProps_initial_state_clock = prove
 (`flatSem_state_clock
     (flatSem_initial_state ffi k ec) = k /\
     ((flatSem_state_clock_fupd (K k1) (flatSem_initial_state ffi k ec)) =
       flatSem_initial_state ffi k1 ec)`,
  CHEAT_TAC);;

let build_rec_env_eq_MAP = prove
 (`flatSem_build_rec_env funs cl_env env = APPEND (MAP (\(f,x,e).
  (f,flatSem_Recclosure cl_env funs f)) funs) env`,
  CHEAT_TAC);;

let evaluate_decs_add_to_clock_io_events_mono_alt = prove
 (`flatSem_evaluate_decs (s:('c,'ffi)flatSem_state) ds = (s1,res) /\
   flatSem_evaluate_decs (flatSem_state_clock_fupd (K (flatSem_state_clock s
     + extra)) s) ds = (s2,res2) ==> ffi_state_io_events (flatSem_state_ffi
   s1) <<= ffi_state_io_events (flatSem_state_ffi s2)`,
  CHEAT_TAC);;

(* generic proof support for most val_rel/state_rel examples *)

let isClosure_def = new_definition
  `isClosure exp = (
     (?vs n x. exp = flatSem_Closure vs n x) \/
     (?vs fs x. exp = flatSem_Recclosure vs fs x))`;;

(* HOL4 flatPropsScript.sml:921-923: ML code, not ported *)

(* HOL4 flatPropsScript.sml:925-927: HOL4 computes this statement *)
let isClosure_simps = prove
 (`~(isClosure (flatSem_Litv (l2:lit))) /\ ~(isClosure (flatSem_Conv
  (o':(num#num option) option) (l:flatSem_v list))) /\ isClosure
  (flatSem_Closure (e:flatSem_v flatSem_environment) (m:mlstring)
  (e0:flat_exp)) /\ isClosure (flatSem_Recclosure e
  (l1:(mlstring#mlstring#flat_exp) list) m) /\ ~(isClosure (flatSem_Loc
  (b:bool) (n:num))) /\ ~(isClosure (flatSem_Vectorv l))`,
  CHEAT_TAC);;
add_simp isClosure_simps;;

let simple_basic_val_rel_def = define_cases
  `(simple_basic_val_rel (flatSem_Litv l) v = (v = (flatSem_Litv
    l:flatSem_v))) /\
   (simple_basic_val_rel (flatSem_Loc b i) v = (v = (flatSem_Loc b
    i:flatSem_v))) /\
   (simple_basic_val_rel (flatSem_Conv stmp vs1) v = (?vs2. v =
    flatSem_Conv stmp vs2)) /\
   (simple_basic_val_rel (flatSem_Vectorv vs1) v = (?vs2. v =
    flatSem_Vectorv vs2)) /\
   (simple_basic_val_rel (flatSem_Closure vs nm exp) v = F) /\
   (simple_basic_val_rel (flatSem_Recclosure vs exps nm) v = F)`;;
add_simp simple_basic_val_rel_def;;

let v_container_xs_def = define_cases_clauses
  [`v_container_xs (flatSem_Litv _) = []`;
   `v_container_xs (flatSem_Loc _ _) = []`;
   `v_container_xs (flatSem_Conv _ vs) = vs`;
   `v_container_xs (flatSem_Vectorv vs) = vs`;
   `v_container_xs (flatSem_Closure vs nm exp) = []`;
   `v_container_xs (flatSem_Recclosure vs exps nm) = []`];;
add_simp v_container_xs_def;;

let flatProps_simple_val_rel_def = new_definition
  `flatProps_simple_val_rel vr = (
     (!v1 v2. (vr v1 v2 ==> isClosure v1 = isClosure v2)) /\ (!v1 v2.
       ~(isClosure v1) ==> vr v1 v2 = (
         simple_basic_val_rel v1 v2 /\ ALL2 vr (v_container_xs v1)
           (v_container_xs v2))))`;;

(* HOL4 flatPropsScript.sml:953-954: HOL4 computes this statement *)
let simple_val_rel_rew = prove
 (`flatProps_simple_val_rel (vr:flatSem_v->flatSem_v->bool) ==>
  (!(v1:flatSem_v) (v2:flatSem_v). ~(isClosure v1) ==> (vr v1 v2 <=>
  simple_basic_val_rel v1 v2 /\ ALL2 vr (v_container_xs v1) (v_container_xs
  v2)))`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:956-960: HOL4 computes this statement *)
let simple_val_rel_simps = prove
 (`(flatProps_simple_val_rel (vr:flatSem_v->flatSem_v->bool) ==>
  (!(v2:flatSem_v). vr (flatSem_Litv (l1:lit)) v2 <=> simple_basic_val_rel
  (flatSem_Litv l1) v2 /\ ALL2 vr (v_container_xs (flatSem_Litv l1))
  (v_container_xs v2))) /\ (flatProps_simple_val_rel vr ==> (!(v2:flatSem_v).
  vr (flatSem_Conv (o':(num#num option) option) (l:flatSem_v list)) v2 <=>
  simple_basic_val_rel (flatSem_Conv o' l) v2 /\ ALL2 vr (v_container_xs
  (flatSem_Conv o' l)) (v_container_xs v2))) /\ (flatProps_simple_val_rel vr
  ==> (!(v2:flatSem_v). vr (flatSem_Loc (b:bool) (n:num)) v2 <=>
  simple_basic_val_rel (flatSem_Loc b n) v2 /\ ALL2 vr (v_container_xs
  (flatSem_Loc b n)) (v_container_xs v2))) /\ (flatProps_simple_val_rel vr
  ==> (!(v2:flatSem_v). vr (flatSem_Vectorv l) v2 <=> simple_basic_val_rel
  (flatSem_Vectorv l) v2 /\ ALL2 vr (v_container_xs (flatSem_Vectorv l))
  (v_container_xs v2)))`,
  CHEAT_TAC);;
add_simp simple_val_rel_simps;;

let simple_val_rel_isClosure = prove
 (`flatProps_simple_val_rel vr /\ vr x y ==> (isClosure x = isClosure y)`,
  CHEAT_TAC);;

let flatProps_simple_state_rel_def = new_definition
  `flatProps_simple_state_rel vr sr <=>
     (!s t. sr s t ==> ALL2 (semanticPrimitivesProps_sv_rel vr)
       (flatSem_state_refs s) (flatSem_state_refs t)) /\
     (!s t srefs trefs.
         sr s t /\ ALL2 (semanticPrimitivesProps_sv_rel vr) srefs trefs ==>
           sr (flatSem_state_refs_fupd (K srefs) s) (flatSem_state_refs_fupd (K
           trefs) t)) /\
     (!s t. sr s t ==> ALL2 (OPTREL vr) (flatSem_state_globals s)
       (flatSem_state_globals t)) /\
     (!s t sglob tglob.
         sr s t /\ ALL2 (OPTREL vr) sglob tglob ==> sr
           (flatSem_state_globals_fupd (K sglob) s) (flatSem_state_globals_fupd
           (K tglob) t)) /\
     (!s t. sr s t ==> flatSem_state_ffi s = flatSem_state_ffi t) /\
     (!s t sffi tffi.
         sr s t /\ sffi = tffi ==> sr (flatSem_state_ffi_fupd (K sffi) s)
           (flatSem_state_ffi_fupd (K tffi) t))`;;

let simple_do_eq_thm_ind = prove
 (`(!x1 y1 x2 y2 b.
   flatProps_simple_val_rel vr /\
   flatSem_do_eq x1 y1 = Eq_val b /\
   vr x1 x2 /\ vr y1 y2 ==>
   flatSem_do_eq x2 y2 = Eq_val b) /\
   (!x1 y1 x2 y2 b.
   flatProps_simple_val_rel vr /\
   flatSem_do_eq_list x1 y1 = Eq_val b /\
   ALL2 vr x1 x2 /\ ALL2 vr y1 y2 ==>
   flatSem_do_eq_list x2 y2 = Eq_val b)`,
  CHEAT_TAC);;

let simple_do_eq_thm = hd (CONJUNCTS simple_do_eq_thm_ind);;

let simple_state_rel_store_assign = prove
 (`flatProps_simple_state_rel vr sr /\
   store_assign lnum x (flatSem_state_refs s) = SOME srefs' /\
   sr s t /\ semanticPrimitivesProps_sv_rel vr x y ==>
   (?trefs'. store_assign lnum y (flatSem_state_refs t) = SOME trefs' /\
   sr (flatSem_state_refs_fupd (K srefs') s) (flatSem_state_refs_fupd (K
     trefs') t))`,
  CHEAT_TAC);;

let simple_state_rel_store_alloc = prove
 (`flatProps_simple_state_rel vr sr /\
   store_alloc x (flatSem_state_refs s) = (srefs',lnum) /\
   sr s t /\ semanticPrimitivesProps_sv_rel vr x y ==>
   (?trefs'. store_alloc y (flatSem_state_refs t) = (trefs',lnum) /\
   sr (flatSem_state_refs_fupd (K srefs') s) (flatSem_state_refs_fupd (K
     trefs') t))`,
  CHEAT_TAC);;

let simple_state_rel_store_lookup = prove
 (`flatProps_simple_state_rel vr sr /\
   store_lookup lnum (flatSem_state_refs s) = SOME x /\
   sr s t ==>
   (?y. store_lookup lnum (flatSem_state_refs t) = SOME y
     /\ semanticPrimitivesProps_sv_rel vr x y)`,
  CHEAT_TAC);;

let simple_v_to_char_list_v_rel = prove
 (`flatProps_simple_val_rel vr ==>
   (!x y ls. vr x y /\ flatSem_v_to_char_list x = SOME ls ==>
     flatSem_v_to_char_list y = SOME ls)`,
  CHEAT_TAC);;

let simple_v_to_list_v_rel = prove
 (`flatProps_simple_val_rel vr ==>
   (!x y ls. vr x y /\ flatSem_v_to_list x = SOME ls ==>
   (?ls'. flatSem_v_to_list y = SOME ls' /\ ALL2 vr ls ls'))`,
  CHEAT_TAC);;

let simple_v_rel_list_to_v = prove
 (`flatProps_simple_val_rel vr ==>
   (!x y. ALL2 vr x y ==> vr (flatSem_list_to_v x) (flatSem_list_to_v y))`,
  CHEAT_TAC);;

let simple_vs_to_string_v_rel = prove
 (`flatProps_simple_val_rel vr ==>
   (!vs ws str. ALL2 vr vs ws /\ flatSem_vs_to_string vs = SOME str ==>
   flatSem_vs_to_string ws = SOME str)`,
  CHEAT_TAC);;

(* simple_val_rel_v_to_words *)
let flatProps_simple_val_rel_v_to_words = prove
 (`flatProps_simple_val_rel vr ==>
   (!x y ws. vr x y /\ flatSem_v_to_words x = SOME ws ==>
   flatSem_v_to_words y = SOME ws)`,
  CHEAT_TAC);;

(* simple_val_rel_v_to_bytes *)
let flatProps_simple_val_rel_v_to_bytes = prove
 (`flatProps_simple_val_rel vr ==>
   (!x y ws. vr x y /\ flatSem_v_to_bytes x = SOME ws ==>
   flatSem_v_to_bytes y = SOME ws)`,
  CHEAT_TAC);;

(* [local] *)
let check_type_LIST_REL_same = prove
 (`ALL2 vr vs1 vs2 /\
   ALL (semanticPrimitives_check_type ty) (MAP flat_to_v vs1) /\
   flatProps_simple_val_rel vr ==>
   vs2 = vs1`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:1157: ML code, not ported *)

let simple_do_app_thm = prove
 (`flatProps_simple_val_rel vr /\
   flatProps_simple_state_rel vr sr ==>
   (!s1 vs1 t1 r1 s2 vs2.
   flatSem_do_app s1 op vs1 = SOME (t1,r1) ==>
   sr s1 s2 /\ ALL2 vr vs1 vs2 ==>
   (?t2 r2. semanticPrimitivesProps_result_rel vr vr r1 r2 /\
   sr t1 t2 /\ flatSem_do_app s2 op vs2 = SOME (t2,r2)))`,
  CHEAT_TAC);;

let flatProps_evaluate_match_def = new_definition
  `flatProps_evaluate_match env s v pes err_v =
     match pmatch_rows pes s v with Match_type_error -> (s,Rerr (Rabort
       Rtype_error))
     | No_match -> (s,Rerr (Rraise err_v))
     | Match (env',p',e') ->
         if ALL_DISTINCT (flat_pat_bindings p') then flatSem_evaluate
           (flatSem_environment_v_fupd (K (APPEND env' (flatSem_environment_v
           env))) env) s [e']
         else (s,Rerr (Rabort Rtype_error))`;;

let evaluate_Mat = prove
 (`flatSem_evaluate env s [flat_Mat tra e pes] =
   match flatSem_evaluate env s [e] with (s,Rval v) ->
       if ~(pmatch_rows pes s (HD v) = Match_type_error) then
         flatProps_evaluate_match env s (HD v) pes flatSem_bind_exn_v
       else (s,Rerr (Rabort Rtype_error))
   | res -> res`,
  CHEAT_TAC);;

let evaluate_Handle = prove
 (`flatSem_evaluate env s [flat_Handle _ e pes] =
   match flatSem_evaluate env s [e] with (s,Rerr (Rraise v)) ->
       if ~(pmatch_rows pes s v = Match_type_error) then
         flatProps_evaluate_match env s v pes v
       else (s,Rerr (Rabort Rtype_error))
   | res -> res`,
  CHEAT_TAC);;

let evaluate_match_NIL = prove
 (`flatProps_evaluate_match env s v [] err_v =
     (s,Rerr (Rraise err_v))`,
  CHEAT_TAC);;

let evaluate_match_CONS = prove
 (`flatProps_evaluate_match env s v (CONS (p,e) pes) err_v =
     match flatSem_pmatch s p v [] with No_match -> flatProps_evaluate_match
       env s v pes err_v
     | Match_type_error -> (s,Rerr (Rabort Rtype_error))
     | Match env_v' ->
         if ALL_DISTINCT (flat_pat_bindings p) /\ ~(pmatch_rows pes s v =
           Match_type_error) then flatSem_evaluate (flatSem_environment_v_fupd
           (K (APPEND env_v' (flatSem_environment_v env))) env) s [e]
         else (s,Rerr (Rabort Rtype_error))`,
  CHEAT_TAC);;

(* HOL4 flatPropsScript.sml:1432-1446: the ML values that the definitions
   below antiquote *)

(* HOL4 flatPropsScript.sml:1448: HOL4 computes this statement *)
let flat_evaluate_def = prove
 (`(!(s1:('c,'ffi)flatSem_state) (env:flatSem_v flatSem_environment).
  flatSem_evaluate env s1 [] = (s1,Rval [])) /\ (!(s1:('c,'ffi)flatSem_state)
  (es:flat_exp list) (env:flatSem_v flatSem_environment) (e2:flat_exp)
  (e1:flat_exp). flatSem_evaluate env s1 (CONS e1 (CONS e2 es)) = (match
  flatSem_evaluate env s1 [e1] with (s',v51) -> (match v51 with Rval v9 ->
  (match flatSem_evaluate env s' (CONS e2 es) with (s'',v4) -> (match v4 with
  Rval vs -> (s'',Rval (CONS (HD v9) vs)) | Rerr v8 -> (s'',Rerr v8))) | Rerr
  v101 -> (s',Rerr v101)))) /\ (!(v0:tra) (s1:('c,'ffi)flatSem_state) (l:lit)
  (env:flatSem_v flatSem_environment). flatSem_evaluate env s1 [flat_Lit v0
  l] = (s1,Rval [flatSem_Litv l])) /\ (!(v17:tra) (s1:('c,'ffi)flatSem_state)
  (env:flatSem_v flatSem_environment) (e:flat_exp). flatSem_evaluate env s1
  [flat_Raise v17 e] = (match flatSem_evaluate env s1 [e] with (s',v4) ->
  (match v4 with Rval v9 -> (s',Rerr (Rraise (HD v9))) | Rerr v8 -> (s',Rerr
  v8)))) /\ (!(v32:tra) (s1:('c,'ffi)flatSem_state) (es:flat_exp list)
  (env:flatSem_v flatSem_environment). flatSem_evaluate env s1 [flat_Con v32
  NONE es] = (match flatSem_evaluate env s1 (REVERSE es) with (s',v3) ->
  (match v3 with Rval vs -> (s',Rval [flatSem_Conv NONE (REVERSE vs)]) | Rerr
  v71 -> (s',Rerr v71)))) /\ (!(v41:tra) (s1:('c,'ffi)flatSem_state)
  (es:flat_exp list) (env:flatSem_v flatSem_environment) (cn:num#num option).
  flatSem_evaluate env s1 [flat_Con v41 (SOME cn) es] = (match
  flatSem_evaluate env s1 (REVERSE es) with (s',v3) -> (match v3 with Rval vs
  -> (s',Rval [flatSem_Conv (SOME cn) (REVERSE vs)]) | Rerr v71 -> (s',Rerr
  v71)))) /\ (!(v5:tra) (s1:('c,'ffi)flatSem_state) (n1:mlstring)
  (env:flatSem_v flatSem_environment). flatSem_evaluate env s1
  [flat_Var_local v5 n1] = (s1,(match ALOOKUP (flatSem_environment_v env) n1
  with NONE -> Rerr (Rabort Rtype_error) | SOME v -> Rval [v])))
  /\ (!(v6:mlstring) (s1:('c,'ffi)flatSem_state) (n1:mlstring) (env:flatSem_v
  flatSem_environment) (e:flat_exp). flatSem_evaluate env s1 [flat_Fun v6 n1
  e] = (s1,Rval [flatSem_Closure env n1 e])) /\ (!(v72:tra)
  (s1:('c,'ffi)flatSem_state) (op:flat_op) (es:flat_exp list) (env:flatSem_v
  flatSem_environment). flatSem_evaluate env s1 [flat_App v72 op es] = (match
  flatSem_evaluate env s1 (REVERSE es) with (s',v7') -> (match v7' with Rval
  vs -> (if op = flat_Src ast_Opapp then (match flatSem_do_opapp (REVERSE vs)
  with NONE -> (s',Rerr (Rabort Rtype_error)) | SOME v15 -> (match v15 with
  (env',e) -> (if flatSem_state_clock s' = 0 then (s',Rerr (Rabort
  Rtimeout_error)) else flatSem_evaluate env' (flatSem_dec_clock s') [e])))
  else (if op = flat_Src ast_Eval then (match flatSem_do_eval (REVERSE vs)
  (flatSem_state_eval_config s') with NONE -> (s',Rerr (Rabort Rtype_error))
  | SOME v14 -> (match v14 with (decs,v31) -> (match v31 with
  (eval_config,retv) -> (let s'' = flatSem_state_eval_config_fupd (K
  eval_config) s' in (if flatSem_state_clock s'' = 0 then (s'',Rerr (Rabort
  Rtimeout_error)) else (match flatSem_evaluate_decs (flatSem_dec_clock s'')
  decs with (s2,v1) -> (match v1 with NONE -> (s2,Rval [retv]) | SOME e4 ->
  (s2,Rerr e4)))))))) else (if op = flat_Src (ast_ThunkOp ForceThunk) then
  (match flatSem_dest_thunk vs (flatSem_state_refs s') with flatSem_BadRef ->
  (s',Rerr (Rabort Rtype_error)) | flatSem_NotThunk -> (s',Rerr (Rabort
  Rtype_error)) | flatSem_IsThunk v2 v -> (match v2 with Evaluated ->
  (s',Rval [v]) | NotEvaluated -> (match flatSem_evaluate
  (flatSem_environment_v_fupd (K [(implode "f",v)]) ARB) s' [flatSem_AppUnit
  (flat_Var_local backend_common_None (implode "f"))] with (s'',v16) ->
  (match v16 with Rval vs2 -> (match flatSem_update_thunk vs
  (flatSem_state_refs s'') vs2 with NONE -> (s'',Rerr (Rabort Rtype_error)) |
  SOME refs -> (flatSem_state_refs_fupd (K refs) s'',Rval vs2)) | Rerr e4 ->
  (s'',Rerr e4))))) else (match flatSem_do_app s' op (REVERSE vs) with NONE
  -> (s',Rerr (Rabort Rtype_error)) | SOME v13 -> (match v13 with (s',r) ->
  (s',list_result r)))))) | Rerr v111 -> (s',Rerr v111)))) /\ (!(v81:tra)
  (s1:('c,'ffi)flatSem_state) (env:flatSem_v flatSem_environment)
  (e3:flat_exp) (e2:flat_exp) (e1:flat_exp). flatSem_evaluate env s1 [flat_If
  v81 e1 e2 e3] = (match flatSem_evaluate env s1 [e1] with (s',v3) -> (match
  v3 with Rval vs -> (match flatSem_do_if (HD vs) e2 e3 with NONE -> (s',Rerr
  (Rabort Rtype_error)) | SOME e -> flatSem_evaluate env s' [e]) | Rerr v71
  -> (s',Rerr v71)))) /\ (!(v10:tra) (s1:('c,'ffi)flatSem_state) (n:mlstring
  option) (env:flatSem_v flatSem_environment) (e2:flat_exp) (e1:flat_exp).
  flatSem_evaluate env s1 [flat_Let v10 n e1 e2] = (match flatSem_evaluate
  env s1 [e1] with (s',v3) -> (match v3 with Rval vs -> flatSem_evaluate
  (flatSem_environment_v_fupd (opt_bind n (HD vs)) env) s' [e2] | Rerr v71 ->
  (s',Rerr v71)))) /\ (!(v11:mlstring) (s1:('c,'ffi)flatSem_state)
  (funs:(mlstring#mlstring#flat_exp) list) (env:flatSem_v
  flatSem_environment) (e:flat_exp). flatSem_evaluate env s1 [flat_Letrec v11
  funs e] = (if ALL_DISTINCT (MAP FST funs) then flatSem_evaluate
  (flatSem_environment_v_fupd (K (flatSem_build_rec_env funs env
  (flatSem_environment_v env))) env) s1 [e] else (s1,Rerr (Rabort
  Rtype_error)))) /\ (!(s1:('c,'ffi)flatSem_state) (e:flat_exp). evaluate_dec
  s1 e = (match flatSem_evaluate (flatSem_environment_v_fupd (K []) ARB) s1
  [e] with (s',v16) -> (match v16 with Rval x -> (if x = [Unitv] then
  (s',NONE) else (s',SOME (Rabort Rtype_error))) | Rerr e4 -> (s',SOME e4))))
  /\ (!(s1:('c,'ffi)flatSem_state). flatSem_evaluate_decs s1 [] = (s1,NONE))
  /\ (!(s1:('c,'ffi)flatSem_state) (ds:flat_exp list) (d:flat_exp).
  flatSem_evaluate_decs s1 (CONS d ds) = (match evaluate_dec s1 d with
  (s',v1) -> (match v1 with NONE -> flatSem_evaluate_decs s' ds | SOME e4 ->
  (s',SOME e4)))) /\ (!(s:('a,'b)flatSem_state) (pes:(flat_pat#flat_exp)
  list) (env:flatSem_v flatSem_environment) (e:flat_exp) (_0':tra).
  flatSem_evaluate env s [flat_Handle _0' e pes] = (match flatSem_evaluate
  env s [e] with (s,v4) -> (match v4 with Rval v7 -> (s,Rval v7) | Rerr v8 ->
  (match v8 with Rraise v -> (if ~(pmatch_rows pes s v = Match_type_error)
  then flatProps_evaluate_match env s v pes v else (s,Rerr (Rabort
  Rtype_error))) | Rabort v12 -> (s,Rerr (Rabort v12)))))) /\ (!(tra:tra)
  (s:('a,'b)flatSem_state) (pes:(flat_pat#flat_exp) list) (env:flatSem_v
  flatSem_environment) (e:flat_exp). flatSem_evaluate env s [flat_Mat tra e
  pes] = (match flatSem_evaluate env s [e] with (s,v4) -> (match v4 with Rval
  v9 -> (if ~(pmatch_rows pes s (HD v9) = Match_type_error) then
  flatProps_evaluate_match env s (HD v9) pes flatSem_bind_exn_v else (s,Rerr
  (Rabort Rtype_error))) | Rerr v8 -> (s,Rerr v8)))) /\ (!(v:flatSem_v)
  (s:('a,'b)flatSem_state) (err_v:flatSem_v) (env:flatSem_v
  flatSem_environment). flatProps_evaluate_match env s v [] err_v = (s,Rerr
  (Rraise err_v))) /\ (!(v:flatSem_v) (s:('a,'b)flatSem_state)
  (pes:(flat_pat#flat_exp) list) (p:flat_pat) (err_v:flatSem_v)
  (env:flatSem_v flatSem_environment) (e:flat_exp). flatProps_evaluate_match
  env s v (CONS (p,e) pes) err_v = (match flatSem_pmatch s p v [] with
  No_match -> flatProps_evaluate_match env s v pes err_v | Match_type_error
  -> (s,Rerr (Rabort Rtype_error)) | Match env_v' -> (if ALL_DISTINCT
  (flat_pat_bindings p) /\ ~(pmatch_rows pes s v = Match_type_error) then
  flatSem_evaluate (flatSem_environment_v_fupd (K (APPEND env_v'
  (flatSem_environment_v env))) env) s [e] else (s,Rerr (Rabort
  Rtype_error)))))`,
  CHEAT_TAC);;

let flatProps_store_v_vs_def = define_cases
  `(flatProps_store_v_vs (semanticPrimitives_Varray vs) = vs) /\
   (flatProps_store_v_vs (semanticPrimitives_Refv v) = [v]) /\
   (flatProps_store_v_vs (semanticPrimitives_Thunk m v) = [v]) /\
   (flatProps_store_v_vs (semanticPrimitives_W8array xs) = [])`;;
add_simp flatProps_store_v_vs_def;;

let result_vs_def = new_definition
  `result_vs x1 =
   match x1 with
     Rval xs -> xs
   | Rerr (Rraise x) -> [x]
   | Rerr (Rabort y) -> []`;;
add_simp result_vs_def;;

make_size "flatSem_environment";;
make_size "flatSem_v";;
make_size "mlstring";;
let v_size_aux = prove
 (`(!env. flatSem_environment_size flatSem_v_size env = 1 + list_size
  (pair_size mlstring_size flatSem_v_size) (flatSem_environment_v env)) /\
   (!xs. list_size (pair_size mlstring_size flatSem_v_size) xs = LENGTH xs +
     SUM (MAP (pair_size mlstring_size flatSem_v_size) xs)) /\
   (!xs. list_size flatSem_v_size xs = LENGTH xs + SUM (MAP flatSem_v_size
     xs))`,
  CHEAT_TAC);;

(* the clauses in 4 quotations: funs is ((varN # varN # exp) list) and
   (_#_)list; pes is ((pat # exp) list) and (_#_)list; t is tra and varN,
   which one quotation cannot typecheck *)
let no_Mat_def,no_Mat_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(no_Mat (flat_Raise t e) <=> no_Mat e) /\
    (no_Mat (flat_Lit t l) <=> T) /\
    (no_Mat (flat_Var_local t v) <=> T) /\
    (no_Mat (flat_Con t n es) <=> ALL no_Mat es) /\
    (no_Mat (flat_App t op es) <=> ALL no_Mat es)`;
   `no_Mat (flat_Fun t v e) <=> no_Mat e`;
   `(no_Mat (flat_If t x1 x2 x3) <=> no_Mat x1 /\ no_Mat x2 /\ no_Mat x3) /\
    (no_Mat (flat_Let t vo e1 e2) <=> no_Mat e1 /\ no_Mat e2) /\
    (no_Mat (flat_Mat t e pes) <=> F) /\
    (no_Mat (flat_Handle t e pes) <=> no_Mat e /\ ALL no_Mat (MAP SND pes) /\
        (match pes with [(flat_Pvar _,_)] -> T | _ -> F))`;
   `no_Mat (flat_Letrec t funs e) <=> ALL no_Mat (MAP (SND o SND) funs)
    /\ no_Mat e`];;
add_simp no_Mat_def;;

let no_Mat_decs_def,no_Mat_decs_ind = define_rec
  `(no_Mat_decs [] = T) /\
   (no_Mat_decs (CONS e xs) = (no_Mat e /\ no_Mat_decs xs))`;;
add_simp no_Mat_decs_def;;

let mk_flat_install_conf_def = new_definition
  `flatProps_mk_flat_install_conf cc co =
     (mk_install_config cc co:'c install_config)`;;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["C"];;

(* and the interface *)
let _ = unhide_overloads ();;
