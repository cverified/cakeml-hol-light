(* ======================================================== *)
(*  evaluate: ported from HOL4's
    semantics/evaluateScript.sml
    A definition theory, with 6 definitions and 13 theorems.  Needed
    by 54 files of the port.  *)
(* ======================================================== *)

(*
  Functional big-step semantics for evaluation of CakeML programs.
*)

needs "basis/pure/mlstring.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/namespace.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "evaluate"
  ["ast"; "ffi"; "fpSem"; "namespace"; "semanticPrimitives"];;

(* The semantics is defined here using fix_clock so that HOL4 generates
 * provable termination conditions. However, after termination is proved, we
 * clean up the definition (in HOL4) to remove occurrences of fix_clock. *)

let fix_clock_def = new_definition
  `evaluate_fix_clock s (s',res) =
     (semanticPrimitives_state_clock_fupd (K (if
       semanticPrimitives_state_clock s' <= semanticPrimitives_state_clock s
       then semanticPrimitives_state_clock s' else
       semanticPrimitives_state_clock s)) s',res)`;;

let dec_clock_def = new_definition
  `evaluate_dec_clock s = (semanticPrimitives_state_clock_fupd (K
  (semanticPrimitives_state_clock s - 1)) s)`;;

let do_eval_res_def = new_definition
  `do_eval_res vs s =
     match semanticPrimitives_do_eval vs
       (semanticPrimitives_state_eval_state s) with NONE -> (s,Rerr (Rabort
       Rtype_error))
     | SOME (env1,decs,es1) -> (semanticPrimitives_state_eval_state_fupd
       (K es1) s,Rval (env1,decs))`;;

(* list_result is equivalent to map_result (\v. [v]) I, where map_result is
 * defined in evalPropsTheory *)
let list_result_def = define_cases
  `(list_result (Rval v) = Rval [v]) /\
   (list_result (Rerr e) = Rerr e)`;;
add_simp list_result_def;;

(* [local] *)
let fix_clock_IMP = prove
 (`evaluate_fix_clock s x = (s1,res) ==> semanticPrimitives_state_clock s1 <=
  semanticPrimitives_state_clock s`,
  CHEAT_TAC);;

(* list_size_REVERSE[local] *)
let evaluate_list_size_REVERSE = prove
 (`!xs. list_size f (REVERSE xs) = list_size f xs`,
  CHEAT_TAC);;

let sing_env_def = new_definition
  `sing_env n v =
     (mk_sem_env (nsBind n v nsEmpty) nsEmpty:semanticPrimitives_v
       sem_env)`;;

(* the clauses in three quotations: cn is (((modN , conN) id) option) and
   conN; ds is (dec list) and (_)list; funs is ((varN # varN # exp) list) and
   (_#_#_)list; l is lit and locs; lds is (dec list) and (_)list; n is ((modN
   , varN) id) and tvarN; pes is ((pat # exp) list), (_#_)list and (_)list,
   which one quotation cannot typecheck *)
let evaluate_def,evaluate_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(evaluate (st:'ffi semanticPrimitives_state) env [] = ((st:'ffi
    semanticPrimitives_state),Rval [])) /\
    (evaluate (st:'ffi semanticPrimitives_state) env (CONS e1 (CONS e2 es)) =
      (match evaluate_fix_clock st (evaluate st env [e1]) with
         (st',Rval v1) ->
           (match evaluate st' env (CONS e2 es) with
              (st'',Rval vs) -> (st'',Rval (CONS (HD v1) vs))
            | (st'',Rerr v8) -> (st'',Rerr v8))
       | (st',Rerr v10) -> (st',Rerr v10))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Lit l] = (st,Rval
    [semanticPrimitives_Litv l])) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Raise e] =
      (match evaluate st env [e] with
         (st',Rval v) -> (st',Rerr (Rraise (HD v)))
       | (st',Rerr v8) -> (st',Rerr v8))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Con cn es] =
      (if do_con_check (sem_env_c env) cn (LENGTH es) then
         match evaluate st env (REVERSE es) with
           (st',Rval vs) ->
             (match build_conv (sem_env_c env) cn (REVERSE vs) with
                NONE -> (st',Rerr (Rabort Rtype_error))
              | SOME v -> (st',Rval [v]))
         | (st',Rerr v8) -> (st',Rerr v8)
       else (st,Rerr (Rabort Rtype_error)))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Var n] =
      (match nsLookup (sem_env_v env) n with
         NONE -> (st,Rerr (Rabort Rtype_error))
       | SOME v -> (st,Rval [v]))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Fun x e] =
    (st,Rval [semanticPrimitives_Closure env x e])) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_App op es] =
     (match evaluate_fix_clock st (evaluate st env (REVERSE es)) with
      (st',Rval vs) ->
      (match (getOpClass op) with
        ast_FunApp ->
          (match semanticPrimitives_do_opapp (REVERSE vs) with
            SOME (env',e) ->
              if semanticPrimitives_state_clock st' = 0 then
                (st',Rerr (Rabort Rtimeout_error))
              else evaluate (evaluate_dec_clock st') env' [e]
          | NONE -> (st',Rerr (Rabort Rtype_error)))
       | ast_Force ->
          (match semanticPrimitives_dest_thunk (REVERSE vs)
              (semanticPrimitives_state_refs st') with
              semanticPrimitives_BadRef -> (st',Rerr (Rabort Rtype_error))
           | semanticPrimitives_NotThunk -> (st',Rerr (Rabort Rtype_error))
           | semanticPrimitives_IsThunk Evaluated v -> (st',Rval [v])
           | semanticPrimitives_IsThunk NotEvaluated f ->
              (match semanticPrimitives_do_opapp [f;
                  semanticPrimitives_Conv NONE []] with SOME (env',e) ->
                   (if semanticPrimitives_state_clock st' = 0 then
                       (st',Rerr (Rabort Rtimeout_error)) else (match evaluate
                       (evaluate_dec_clock st') env' [e] with (st2,Rval vs2) ->
                          (match semanticPrimitives_update_thunk (REVERSE
                              vs) (semanticPrimitives_state_refs st2) vs2 with
                              NONE -> (st2,Rerr (Rabort Rtype_error))
                           | SOME refs ->
                               (semanticPrimitives_state_refs_fupd (K refs)
                               st2,Rval vs2))
                      | (st2,Rerr e) -> (st2,Rerr e)))
               | NONE -> (st',Rerr (Rabort Rtype_error))))
       | ast_EvalOp ->
          (match evaluate_fix_clock st' (do_eval_res (REVERSE vs) st') with
            (st1,Rval (env1,decs)) ->
              (if semanticPrimitives_state_clock st1 = 0 then
                (st1,Rerr (Rabort Rtimeout_error))
              else (match evaluate_fix_clock (evaluate_dec_clock st1)
                        (evaluate_evaluate_decs (evaluate_dec_clock st1)
                            env1 decs) with
                  (st2,Rval env2) -> (match declare_env
                      (semanticPrimitives_state_eval_state st2)
                    (extend_dec_env env2 env1) with
                    SOME (x,es2) ->
                        ((semanticPrimitives_state_eval_state_fupd (K
                      (reset_env_generation
                          (semanticPrimitives_state_eval_state st') es2))
                          st2),Rval [x])
                  | NONE -> (st2,Rerr (Rabort Rtype_error)))
                | (st2,Rerr (Rabort a)) -> (st2,Rerr (Rabort a))
                | (st2,Rerr e) ->
                    ((semanticPrimitives_state_eval_state_fupd (K
                    (reset_env_generation
                        (semanticPrimitives_state_eval_state st')
                        (semanticPrimitives_state_eval_state st2))) st2),Rerr
                        e)))
          | (st1,Rerr e) -> (st1,Rerr e))
      | ast_Simple ->
          (match semanticPrimitives_do_app (semanticPrimitives_state_refs
              st',semanticPrimitives_state_ffi st') op (REVERSE vs) with
            NONE -> (st',Rerr (Rabort Rtype_error))
          | SOME ((refs,ffi),r) ->
              ((semanticPrimitives_state_ffi_fupd (K ffi)
                  (semanticPrimitives_state_refs_fupd (K refs)
                  st')),list_result r)))
      | res -> res)) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Log lop e1 e2] =
      (match evaluate_fix_clock st (evaluate st env [e1]) with
         (st',Rval v1) ->
           (match do_log lop (HD v1) e2 with
              NONE -> (st',Rerr (Rabort Rtype_error))
            | SOME (semanticPrimitives_Exp e) -> evaluate st' env [e]
            | SOME (semanticPrimitives_Val v) -> (st',Rval [v]))
       | (st',Rerr v9) -> (st',Rerr v9))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_If e1 e2 e3] =
      (match evaluate_fix_clock st (evaluate st env [e1]) with
         (st',Rval v) ->
           (match semanticPrimitives_do_if (HD v) e2 e3 with
              NONE -> (st',Rerr (Rabort Rtype_error))
            | SOME e -> evaluate st' env [e])
       | (st',Rerr v8) -> (st',Rerr v8))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Mat e pes] =
      (match evaluate_fix_clock st (evaluate st env [e]) with
         (st',Rval v) ->
           if can_pmatch_all (sem_env_c env) (semanticPrimitives_state_refs
               st') (MAP FST pes) (HD v) then
             evaluate_evaluate_match st' env (HD v) pes
                 semanticPrimitives_bind_exn_v
           else (st',Rerr (Rabort Rtype_error))
       | (st',Rerr v8) -> (st',Rerr v8))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Let xo e1 e2] =
      (match evaluate_fix_clock st (evaluate st env [e1]) with
         (st',Rval v) ->
           evaluate st' (sem_env_v_fupd (K (nsOptBind xo (HD v) (sem_env_v
               env))) env) [e2]
       | (st',Rerr v8) -> (st',Rerr v8))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Letrec funs e] =
      (if ALL_DISTINCT (MAP (\(x,y,z). x) funs) then
         evaluate st (sem_env_v_fupd (K (semanticPrimitives_build_rec_env
             funs env (sem_env_v env))) env) [e]
       else (st,Rerr (Rabort Rtype_error)))) /\
    (evaluate (st:'ffi semanticPrimitives_state) env [ast_Tannot e t] =
    evaluate st env [e]) /\
    (evaluate_evaluate_match (st:'ffi semanticPrimitives_state) env v []
    err_v = (st,Rerr (Rraise err_v))) /\
    (evaluate_evaluate_match (st:'ffi semanticPrimitives_state) env v (CONS
    (p,e) pes) err_v =
      (if ALL_DISTINCT (ast_pat_bindings p) then
         match semanticPrimitives_pmatch (sem_env_c env)
             (semanticPrimitives_state_refs st) p v [] with
           No_match -> evaluate_evaluate_match st env v pes err_v
         | Match_type_error -> (st,Rerr (Rabort Rtype_error))
         | Match env_v' ->
           evaluate st (sem_env_v_fupd (K (nsAppend (alist_to_ns env_v')
               (sem_env_v env))) env) [e]
       else (st,Rerr (Rabort Rtype_error)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [] =
    (st,Rval (mk_sem_env nsEmpty nsEmpty))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env (CONS d1
    (CONS d2 ds)) =
      (match evaluate_fix_clock st (evaluate_evaluate_decs st env [d1])
          with
         (st1,Rval env1) ->
           (match evaluate_evaluate_decs st1 (extend_dec_env env1 env)
               (CONS d2 ds) with
              (st2,r) -> (st2,combine_dec_result env1 r))
       | (st1,Rerr v7) -> (st1,Rerr v7))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dlet locs p
    e] =
      (if ALL_DISTINCT (ast_pat_bindings p) /\
          ast_every_exp (one_con_check (sem_env_c env)) e then
         match evaluate st env [e] with
           (st',Rval v) ->
             (st',
              (match semanticPrimitives_pmatch (sem_env_c env)
                  (semanticPrimitives_state_refs st') p (HD v) [] with
                No_match -> Rerr (Rraise semanticPrimitives_bind_exn_v)
              | Match_type_error -> Rerr (Rabort Rtype_error)
              | Match new_vals ->
                Rval (mk_sem_env (alist_to_ns new_vals) nsEmpty)))
         | (st',Rerr err) -> (st',Rerr err)
       else (st,Rerr (Rabort Rtype_error)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dletrec
      locs
    funs] =
      (st,
       (if ALL_DISTINCT (MAP (\(x,y,z). x) funs) /\
          ALL (\(f,n,e). ast_every_exp (one_con_check (sem_env_c env)) e)
              funs then
         Rval (mk_sem_env (semanticPrimitives_build_rec_env funs env
             nsEmpty) nsEmpty)
       else Rerr (Rabort Rtype_error)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dtype locs
    tds] =
      (if ALL check_dup_ctors tds then
         (semanticPrimitives_state_next_type_stamp_fupd (K
             (semanticPrimitives_state_next_type_stamp st + LENGTH tds)) st,
          Rval (mk_sem_env nsEmpty (build_tdefs
              (semanticPrimitives_state_next_type_stamp st) tds)))
       else (st,Rerr (Rabort Rtype_error)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dtabbrev
    locs tvs tn t] =
      (st,Rval (mk_sem_env nsEmpty nsEmpty)))`;
   `evaluate (st:'ffi semanticPrimitives_state) env [ast_Handle e pes] =
      (match evaluate_fix_clock st (evaluate st env [e]) with
         (st',Rval v7) -> (st',Rval v7)
       | (st',Rerr (Rraise v)) ->
         if can_pmatch_all (sem_env_c env) (semanticPrimitives_state_refs
             st') (MAP FST pes) v then
           evaluate_evaluate_match st' env v pes v
         else (st',Rerr (Rabort Rtype_error))
       | (st',Rerr (Rabort v12)) -> (st',Rerr (Rabort v12)))`;
   `(evaluate (st:'ffi semanticPrimitives_state) env [ast_Lannot e l] =
    evaluate st env [e]) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Denv n] =
      (match declare_env (semanticPrimitives_state_eval_state st) env with
         NONE -> (st,Rerr (Rabort Rtype_error))
       | SOME (x,es') ->
         (semanticPrimitives_state_eval_state_fupd (K es') st,Rval
             (mk_sem_env (nsSing n x) nsEmpty)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dexn locs
      cn
    ts] =
      (semanticPrimitives_state_next_exn_stamp_fupd (K
          (semanticPrimitives_state_next_exn_stamp st + 1)) st,
       Rval
         (mk_sem_env nsEmpty (nsSing cn (LENGTH ts,ExnStamp
             (semanticPrimitives_state_next_exn_stamp st)))))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dmod mn ds]
    =
      (match evaluate_evaluate_decs st env ds with
         (st',r) ->
           (st',
            (match r with
              Rval env' ->
                Rval (mk_sem_env (nsLift mn (sem_env_v env')) (nsLift mn
                    (sem_env_c env')))
            | Rerr err -> Rerr err)))) /\
    (evaluate_evaluate_decs (st:'ffi semanticPrimitives_state) env [Dlocal lds
    ds] =
      match evaluate_fix_clock st (evaluate_evaluate_decs st env lds) with
        (st1,Rval env1) -> evaluate_evaluate_decs st1 (extend_dec_env env1
            env) ds
      | (st1,Rerr v7) -> (st1,Rerr v7))`];;

(* tidy up evalute_def and evaluate_ind *)

let evaluate_clock = prove
 (`(!(s1:'ffi semanticPrimitives_state) env e r s2.
      evaluate s1 env e = (s2,r) ==> semanticPrimitives_state_clock s2 <=
        semanticPrimitives_state_clock s1) /\
   (!(s1:'ffi semanticPrimitives_state) env v p v' r s2.
      evaluate_evaluate_match s1 env v p v' = (s2,r) ==>
        semanticPrimitives_state_clock s2 <= semanticPrimitives_state_clock s1)
        /\
   (!(s1:'ffi semanticPrimitives_state) env ds r s2.
      evaluate_evaluate_decs s1 env ds = (s2,r) ==>
        semanticPrimitives_state_clock s2 <= semanticPrimitives_state_clock
        s1)`,
  CHEAT_TAC);;

let fix_clock_do_eval_res = prove
 (`evaluate_fix_clock s (do_eval_res vs s) = do_eval_res vs s`,
  CHEAT_TAC);;

let fix_clock_evaluate = prove
 (`evaluate_fix_clock s1 (evaluate s1 env e) = evaluate s1 env e /\
   evaluate_fix_clock s1 (evaluate_evaluate_decs s1 env ds) =
     evaluate_evaluate_decs s1 env ds`,
  CHEAT_TAC);;

(* [compute] *)
let full_evaluate_def =
  REWRITE_RULE [fix_clock_evaluate; fix_clock_do_eval_res] evaluate_def;;

let full_evaluate_ind =
  REWRITE_RULE [fix_clock_evaluate; fix_clock_do_eval_res] evaluate_ind;;

(* store evaluate_def and evaluate_ind in parts *)

(* HOL4 evaluateScript.sml:322-326: the ML values that the definitions below
   antiquote *)

(* HOL4 evaluateScript.sml:328-332: the ML values that the definitions below
   antiquote *)

(* HOL4 evaluateScript.sml:334-338: the ML values that the definitions below
   antiquote *)

(* HOL4 evaluateScript.sml:340: HOL4 computes this statement *)
(* evaluate_def[allow_rebind] *)
let evaluate_evaluate_def = prove
 (`(!(st:'ffi semanticPrimitives_state) (env:semanticPrimitives_v sem_env).
  evaluate st env [] = (st,Rval [])) /\ (!(st:'ffi semanticPrimitives_state)
  (es:ast_exp list) (env:semanticPrimitives_v sem_env) (e2:ast_exp)
  (e1:ast_exp). evaluate st env (CONS e1 (CONS e2 es)) = (match evaluate st
  env [e1] with (st',v3) -> (match v3 with Rval v1 -> (match evaluate st' env
  (CONS e2 es) with (st'',v2) -> (match v2 with Rval vs -> (st'',Rval (CONS
  (HD v1) vs)) | Rerr v8 -> (st'',Rerr v8))) | Rerr v101 -> (st',Rerr
  v101)))) /\ (!(st:'ffi semanticPrimitives_state) (l1:lit)
  (env:semanticPrimitives_v sem_env). evaluate st env [ast_Lit l1] = (st,Rval
  [semanticPrimitives_Litv l1])) /\ (!(st:'ffi semanticPrimitives_state)
  (env:semanticPrimitives_v sem_env) (e:ast_exp). evaluate st env [ast_Raise
  e] = (match evaluate st env [e] with (st',v2) -> (match v2 with Rval v6 ->
  (st',Rerr (Rraise (HD v6))) | Rerr v8 -> (st',Rerr v8)))) /\ (!(st:'ffi
  semanticPrimitives_state) (pes:(ast_pat#ast_exp) list)
  (env:semanticPrimitives_v sem_env) (e:ast_exp). evaluate st env [ast_Handle
  e pes] = (match evaluate st env [e] with (st',v2) -> (match v2 with Rval
  v71 -> (st',Rval v71) | Rerr v4 -> (match v4 with Rraise v -> (if
  can_pmatch_all (sem_env_c env) (semanticPrimitives_state_refs st') (MAP FST
  pes) v then evaluate_evaluate_match st' env v pes v else (st',Rerr (Rabort
  Rtype_error))) | Rabort v12 -> (st',Rerr (Rabort v12)))))) /\ (!(st:'ffi
  semanticPrimitives_state) (es:ast_exp list) (env:semanticPrimitives_v
  sem_env) (cn:((mlstring,mlstring)namespace_id) option). evaluate st env
  [ast_Con cn es] = (if do_con_check (sem_env_c env) cn (LENGTH es) then
  (match evaluate st env (REVERSE es) with (st',v2) -> (match v2 with Rval vs
  -> (match build_conv (sem_env_c env) cn (REVERSE vs) with NONE -> (st',Rerr
  (Rabort Rtype_error)) | SOME v -> (st',Rval [v])) | Rerr v8 -> (st',Rerr
  v8))) else (st,Rerr (Rabort Rtype_error)))) /\ (!(st:'ffi
  semanticPrimitives_state) (n:(mlstring,mlstring)namespace_id)
  (env:semanticPrimitives_v sem_env). evaluate st env [ast_Var n] = (match
  nsLookup (sem_env_v env) n with NONE -> (st,Rerr (Rabort Rtype_error)) |
  SOME v -> (st,Rval [v]))) /\ (!(x:mlstring) (st:'ffi
  semanticPrimitives_state) (env:semanticPrimitives_v sem_env) (e:ast_exp).
  evaluate st env [ast_Fun x e] = (st,Rval [semanticPrimitives_Closure env x
  e])) /\ (!(st:'ffi semanticPrimitives_state) (op:ast_op) (es:ast_exp list)
  (env:semanticPrimitives_v sem_env). evaluate st env [ast_App op es] =
  (match evaluate st env (REVERSE es) with (st',v10) -> (match v10 with Rval
  vs -> (match getOpClass op with ast_EvalOp -> (match do_eval_res (REVERSE
  vs) st' with (st1,v31) -> (match v31 with Rval v5 -> (match v5 with
  (env1,decs) -> (if semanticPrimitives_state_clock st1 = 0 then (st1,Rerr
  (Rabort Rtimeout_error)) else (match evaluate_evaluate_decs
  (evaluate_dec_clock st1) env1 decs with (st2,v22) -> (match v22 with Rval
  env2 -> (match declare_env (semanticPrimitives_state_eval_state st2)
  (extend_dec_env env2 env1) with NONE -> (st2,Rerr (Rabort Rtype_error)) |
  SOME v15 -> (match v15 with (x1,es2) ->
  (semanticPrimitives_state_eval_state_fupd (K (reset_env_generation
  (semanticPrimitives_state_eval_state st') es2)) st2,Rval [x1]))) | Rerr v4
  -> (match v4 with Rraise v7 -> (semanticPrimitives_state_eval_state_fupd (K
  (reset_env_generation (semanticPrimitives_state_eval_state st')
  (semanticPrimitives_state_eval_state st2))) st2,Rerr (Rraise v7)) | Rabort
  a -> (st2,Rerr (Rabort a))))))) | Rerr e4 -> (st1,Rerr e4))) | ast_FunApp
  -> (match semanticPrimitives_do_opapp (REVERSE vs) with NONE -> (st',Rerr
  (Rabort Rtype_error)) | SOME v13 -> (match v13 with (env',e) -> (if
  semanticPrimitives_state_clock st' = 0 then (st',Rerr (Rabort
  Rtimeout_error)) else evaluate (evaluate_dec_clock st') env' [e]))) |
  ast_Force -> (match semanticPrimitives_dest_thunk (REVERSE vs)
  (semanticPrimitives_state_refs st') with semanticPrimitives_BadRef ->
  (st',Rerr (Rabort Rtype_error)) | semanticPrimitives_NotThunk -> (st',Rerr
  (Rabort Rtype_error)) | semanticPrimitives_IsThunk v21 v -> (match v21 with
  Evaluated -> (st',Rval [v]) | NotEvaluated -> (match
  semanticPrimitives_do_opapp [v; semanticPrimitives_Conv NONE []] with NONE
  -> (st',Rerr (Rabort Rtype_error)) | SOME v' -> (match v' with (env',e) ->
  (if semanticPrimitives_state_clock st' = 0 then (st',Rerr (Rabort
  Rtimeout_error)) else (match evaluate (evaluate_dec_clock st') env' [e]
  with (st2,v17) -> (match v17 with Rval vs2 -> (match
  semanticPrimitives_update_thunk (REVERSE vs) (semanticPrimitives_state_refs
  st2) vs2 with NONE -> (st2,Rerr (Rabort Rtype_error)) | SOME refs ->
  (semanticPrimitives_state_refs_fupd (K refs) st2,Rval vs2)) | Rerr e4 ->
  (st2,Rerr e4)))))))) | ast_Simple -> (match semanticPrimitives_do_app
  (semanticPrimitives_state_refs st',semanticPrimitives_state_ffi st') op
  (REVERSE vs) with NONE -> (st',Rerr (Rabort Rtype_error)) | SOME v11 ->
  (match v11 with (v16,r) -> (match v16 with (refs,ffi) ->
  (semanticPrimitives_state_refs_fupd (K refs)
  (semanticPrimitives_state_ffi_fupd (K ffi) st'),list_result r))))) | Rerr
  v14 -> (st',Rerr v14)))) /\ (!(st:'ffi semanticPrimitives_state) (lop:lop)
  (env:semanticPrimitives_v sem_env) (e2:ast_exp) (e1:ast_exp). evaluate st
  env [ast_Log lop e1 e2] = (match evaluate st env [e1] with (st',v3) ->
  (match v3 with Rval v1 -> (match do_log lop (HD v1) e2 with NONE ->
  (st',Rerr (Rabort Rtype_error)) | SOME v1' -> (match v1' with
  semanticPrimitives_Exp e -> evaluate st' env [e] | semanticPrimitives_Val v
  -> (st',Rval [v]))) | Rerr v9 -> (st',Rerr v9)))) /\ (!(st:'ffi
  semanticPrimitives_state) (env:semanticPrimitives_v sem_env) (e3:ast_exp)
  (e2:ast_exp) (e1:ast_exp). evaluate st env [ast_If e1 e2 e3] = (match
  evaluate st env [e1] with (st',v2) -> (match v2 with Rval v6 -> (match
  semanticPrimitives_do_if (HD v6) e2 e3 with NONE -> (st',Rerr (Rabort
  Rtype_error)) | SOME e -> evaluate st' env [e]) | Rerr v8 -> (st',Rerr
  v8)))) /\ (!(st:'ffi semanticPrimitives_state) (pes:(ast_pat#ast_exp) list)
  (env:semanticPrimitives_v sem_env) (e:ast_exp). evaluate st env [ast_Mat e
  pes] = (match evaluate st env [e] with (st',v2) -> (match v2 with Rval v6
  -> (if can_pmatch_all (sem_env_c env) (semanticPrimitives_state_refs st')
  (MAP FST pes) (HD v6) then evaluate_evaluate_match st' env (HD v6) pes
  semanticPrimitives_bind_exn_v else (st',Rerr (Rabort Rtype_error))) | Rerr
  v8 -> (st',Rerr v8)))) /\ (!(xo:mlstring option) (st:'ffi
  semanticPrimitives_state) (env:semanticPrimitives_v sem_env) (e2:ast_exp)
  (e1:ast_exp). evaluate st env [ast_Let xo e1 e2] = (match evaluate st env
  [e1] with (st',v2) -> (match v2 with Rval v6 -> evaluate st'
  (sem_env_v_fupd (K (nsOptBind xo (HD v6) (sem_env_v env))) env) [e2] | Rerr
  v8 -> (st',Rerr v8)))) /\ (!(st:'ffi semanticPrimitives_state)
  (funs:(mlstring#mlstring#ast_exp) list) (env:semanticPrimitives_v sem_env)
  (e:ast_exp). evaluate st env [ast_Letrec funs e] = (if ALL_DISTINCT (MAP
  (\((x:mlstring),(y:mlstring),(z:ast_exp)). x) funs) then evaluate st
  (sem_env_v_fupd (K (semanticPrimitives_build_rec_env funs env (sem_env_v
  env))) env) [e] else (st,Rerr (Rabort Rtype_error)))) /\ (!(t:ast_t)
  (st:'ffi semanticPrimitives_state) (env:semanticPrimitives_v sem_env)
  (e:ast_exp). evaluate st env [ast_Tannot e t] = evaluate st env [e])
  /\ (!(st:'ffi semanticPrimitives_state) (l:locs) (env:semanticPrimitives_v
  sem_env) (e:ast_exp). evaluate st env [ast_Lannot e l] = evaluate st env
  [e]) /\ (!(v:semanticPrimitives_v) (st:'ffi semanticPrimitives_state)
  (err_v:semanticPrimitives_v) (env:semanticPrimitives_v sem_env).
  evaluate_evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v)))
  /\ (!(v:semanticPrimitives_v) (st:'ffi semanticPrimitives_state)
  (pes:(ast_pat#ast_exp) list) (p:ast_pat) (err_v:semanticPrimitives_v)
  (env:semanticPrimitives_v sem_env) (e:ast_exp). evaluate_evaluate_match st
  env v (CONS (p,e) pes) err_v = (if ALL_DISTINCT (ast_pat_bindings p) then
  (match semanticPrimitives_pmatch (sem_env_c env)
  (semanticPrimitives_state_refs st) p v [] with No_match ->
  evaluate_evaluate_match st env v pes err_v | Match_type_error -> (st,Rerr
  (Rabort Rtype_error)) | Match env_v' -> evaluate st (sem_env_v_fupd (K
  (nsAppend (alist_to_ns env_v') (sem_env_v env))) env) [e]) else (st,Rerr
  (Rabort Rtype_error))))`,
  CHEAT_TAC);;

(* HOL4 evaluateScript.sml:342: HOL4 computes this statement *)
let evaluate_match_def = prove
 (`(!(v:semanticPrimitives_v) (st:'ffi semanticPrimitives_state)
  (err_v:semanticPrimitives_v) (env:semanticPrimitives_v sem_env).
  evaluate_evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v)))
  /\ (!(v:semanticPrimitives_v) (st:'ffi semanticPrimitives_state)
  (pes:(ast_pat#ast_exp) list) (p:ast_pat) (err_v:semanticPrimitives_v)
  (env:semanticPrimitives_v sem_env) (e:ast_exp). evaluate_evaluate_match st
  env v (CONS (p,e) pes) err_v = (if ALL_DISTINCT (ast_pat_bindings p) then
  (match semanticPrimitives_pmatch (sem_env_c env)
  (semanticPrimitives_state_refs st) p v [] with No_match ->
  evaluate_evaluate_match st env v pes err_v | Match_type_error -> (st,Rerr
  (Rabort Rtype_error)) | Match env_v' -> evaluate st (sem_env_v_fupd (K
  (nsAppend (alist_to_ns env_v') (sem_env_v env))) env) [e]) else (st,Rerr
  (Rabort Rtype_error))))`,
  CHEAT_TAC);;

(* HOL4 evaluateScript.sml:344: HOL4 computes this statement *)
let evaluate_decs_def = prove
 (`(!(st:'ffi semanticPrimitives_state) (env:semanticPrimitives_v sem_env).
  evaluate_evaluate_decs st env [] = (st,Rval (sem_env_v_fupd (K nsEmpty)
  (sem_env_c_fupd (K nsEmpty) ARB)))) /\ (!(st:'ffi semanticPrimitives_state)
  (env:semanticPrimitives_v sem_env) (ds:dec list) (d2:dec) (d1:dec).
  evaluate_evaluate_decs st env (CONS d1 (CONS d2 ds)) = (match
  evaluate_evaluate_decs st env [d1] with (st1,v1) -> (match v1 with Rval
  env1 -> (match evaluate_evaluate_decs st1 (extend_dec_env env1 env) (CONS
  d2 ds) with (st2,r) -> (st2,combine_dec_result env1 r)) | Rerr v7 ->
  (st1,Rerr v7)))) /\ (!(st:'ffi semanticPrimitives_state) (p:ast_pat)
  (locs:locs) (env:semanticPrimitives_v sem_env) (e:ast_exp).
  evaluate_evaluate_decs st env [Dlet locs p e] = (if ALL_DISTINCT
  (ast_pat_bindings p) /\ ast_every_exp (one_con_check (sem_env_c env)) e
  then (match evaluate st env [e] with (st',v2) -> (match v2 with Rval v3 ->
  (st',(match semanticPrimitives_pmatch (sem_env_c env)
  (semanticPrimitives_state_refs st') p (HD v3) [] with No_match -> Rerr
  (Rraise semanticPrimitives_bind_exn_v) | Match_type_error -> Rerr (Rabort
  Rtype_error) | Match new_vals -> Rval (sem_env_v_fupd (K (alist_to_ns
  new_vals)) (sem_env_c_fupd (K nsEmpty) ARB)))) | Rerr err -> (st',Rerr
  err))) else (st,Rerr (Rabort Rtype_error)))) /\ (!(st:'ffi
  semanticPrimitives_state) (locs:locs) (funs:(mlstring#mlstring#ast_exp)
  list) (env:semanticPrimitives_v sem_env). evaluate_evaluate_decs st env
  [Dletrec locs funs] = (st,(if ALL_DISTINCT (MAP
  (\((x1:mlstring),(y:mlstring),(z:ast_exp)). x1) funs) /\ ALL
  (\((f:mlstring),(n:mlstring),(e:ast_exp)). ast_every_exp (one_con_check
  (sem_env_c env)) e) funs then Rval (sem_env_v_fupd (K
  (semanticPrimitives_build_rec_env funs env nsEmpty)) (sem_env_c_fupd (K
  nsEmpty) ARB)) else Rerr (Rabort Rtype_error)))) /\ (!(tds:(mlstring
  list#mlstring#(mlstring#ast_t list) list) list) (st:'ffi
  semanticPrimitives_state) (locs:locs) (env:semanticPrimitives_v sem_env).
  evaluate_evaluate_decs st env [Dtype locs tds] = (if ALL check_dup_ctors
  tds then (semanticPrimitives_state_next_type_stamp_fupd (K
  (semanticPrimitives_state_next_type_stamp st + LENGTH tds)) st,Rval
  (sem_env_v_fupd (K nsEmpty) (sem_env_c_fupd (K (build_tdefs
  (semanticPrimitives_state_next_type_stamp st) tds)) ARB))) else (st,Rerr
  (Rabort Rtype_error)))) /\ (!(tvs:mlstring list) (tn:mlstring) (t:ast_t)
  (st:'ffi semanticPrimitives_state) (locs:locs) (env:semanticPrimitives_v
  sem_env). evaluate_evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval
  (sem_env_v_fupd (K nsEmpty) (sem_env_c_fupd (K nsEmpty) ARB))))
  /\ (!(st:'ffi semanticPrimitives_state) (n:mlstring)
  (env:semanticPrimitives_v sem_env). evaluate_evaluate_decs st env [Denv n]
  = (match declare_env (semanticPrimitives_state_eval_state st) env with NONE
  -> (st,Rerr (Rabort Rtype_error)) | SOME v -> (match v with (x,es') ->
  (semanticPrimitives_state_eval_state_fupd (K es') st,Rval (sem_env_v_fupd
  (K (nsSing n x)) (sem_env_c_fupd (K nsEmpty) ARB)))))) /\ (!(ts:ast_t list)
  (st:'ffi semanticPrimitives_state) (locs:locs) (env:semanticPrimitives_v
  sem_env) (cn:mlstring). evaluate_evaluate_decs st env [Dexn locs cn ts] =
  (semanticPrimitives_state_next_exn_stamp_fupd (K
  (semanticPrimitives_state_next_exn_stamp st + 1)) st,Rval (sem_env_v_fupd
  (K nsEmpty) (sem_env_c_fupd (K (nsSing cn (LENGTH ts,ExnStamp
  (semanticPrimitives_state_next_exn_stamp st)))) ARB)))) /\ (!(st:'ffi
  semanticPrimitives_state) (mn:mlstring) (env:semanticPrimitives_v sem_env)
  (ds:dec list). evaluate_evaluate_decs st env [Dmod mn ds] = (match
  evaluate_evaluate_decs st env ds with (st',r) -> (st',(match r with Rval
  env' -> Rval (sem_env_v_fupd (K (nsLift mn (sem_env_v env')))
  (sem_env_c_fupd (K (nsLift mn (sem_env_c env'))) ARB)) | Rerr err -> Rerr
  err)))) /\ (!(st:'ffi semanticPrimitives_state) (lds:dec list)
  (env:semanticPrimitives_v sem_env) (ds:dec list). evaluate_evaluate_decs st
  env [Dlocal lds ds] = (match evaluate_evaluate_decs st env lds with
  (st1,v1) -> (match v1 with Rval env1 -> evaluate_evaluate_decs st1
  (extend_dec_env env1 env) ds | Rerr v7 -> (st1,Rerr v7))))`,
  CHEAT_TAC);;

(* [allow_rebind] *)
let evaluate_ind =
  CAKE_GENL [`P1`; `P2`] (SIMP_RULE [] (CAKE_SPECL [`P1`; `P2`; `\v1 v2 v3.
  T`] full_evaluate_ind));;

let evaluate_match_ind =
  CAKE_GEN `P2` (SIMP_RULE [] (CAKE_SPECL [`\v1 v2 v3. T`; `P2`; `\v1 v2 v3.
  T`] full_evaluate_ind));;

let evaluate_decs_ind =
  CAKE_GEN `P` (SIMP_RULE [] (CAKE_SPECL [`\v1 v2 v3. T`; `\v1 v2 v3 v4 v5.
  T`; `P`] full_evaluate_ind));;

(* and the interface *)
let _ = unhide_overloads ();;
