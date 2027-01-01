(* ======================================================== *)
(*  inferProps: ported from HOL4's
    compiler/inference/inferPropsScript.sml
    A proof theory about infer.ml, with 13 definitions and 158
    theorems.  Needed by 11 files of the port.  *)
(* ======================================================== *)

(*
  Various lemmas that are handy in the soundness and completeness
  proofs of the type inferencer.
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/inference/infer.ml";;
needs "compiler/inference/infer_t.ml";;
needs "compiler/inference/unify.ml";;
needs "semantics/ast.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/proofs/typeSoundInvariants.ml";;
needs "semantics/proofs/typeSysProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/typeSystem.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "inferProps"
  ["ast"; "infer"; "infer_t"; "ml_monadBase"; "namespaceProps";
   "semanticPrimitives"; "typeSysProps"; "typeSystem"; "unify"];;

let _ = do_list hide_constant ["C"; "id"; "inst"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["subst","compute_eval_subst"];;

let ienv_unchanged = prove
 (`(inf_env_inf_v_fupd (K (inf_env_inf_v ienv)) ienv) = ienv /\
   (inf_env_inf_c_fupd (K (inf_env_inf_c ienv)) ienv) = ienv /\
   (inf_env_inf_t_fupd (K (inf_env_inf_t ienv)) ienv) = ienv`,
  CHEAT_TAC);;
add_simp ienv_unchanged;;

let extend_dec_ienv_empty = prove
 (`!ienv.
    extend_dec_ienv ienv (mk_inf_env nsEmpty nsEmpty nsEmpty) = ienv /\
    extend_dec_ienv (mk_inf_env nsEmpty nsEmpty nsEmpty) ienv = ienv`,
  CHEAT_TAC);;

(* ---------- Facts about deBruijn increment ---------- *)

let infer_deBruijn_inc0 = prove
 (`!(n:num) t. infer_deBruijn_inc 0 t = t`,
  CHEAT_TAC);;

let infer_deBruijn_inc0_id = prove
 (`infer_deBruijn_inc 0 = (\x. x)`,
  CHEAT_TAC);;

let t_vars_inc = prove
 (`!tvs t. t_vars (infer_deBruijn_inc tvs t) = t_vars t`,
  CHEAT_TAC);;

let inc_wfs = prove
 (`!tvs s. t_wfs s ==> t_wfs (infer_deBruijn_inc tvs o_f s)`,
  CHEAT_TAC);;

let vwalk_inc = prove
 (`!s tvs n.
    t_wfs s ==>
    t_vwalk (infer_deBruijn_inc tvs o_f s) n = infer_deBruijn_inc tvs
      (t_vwalk s n)`,
  CHEAT_TAC);;

let walk_inc = prove
 (`!s tvs t.
    t_wfs s ==>
    t_walk (infer_deBruijn_inc tvs o_f s) (infer_deBruijn_inc tvs t) =
      infer_deBruijn_inc tvs (t_walk s t)`,
  CHEAT_TAC);;

let walkstar_inc = prove
 (`!tvs s t.
    t_wfs s ==>
    (t_walkstar (infer_deBruijn_inc tvs o_f s) (infer_deBruijn_inc tvs t) =
     infer_deBruijn_inc tvs (t_walkstar s t))`,
  CHEAT_TAC);;

let walkstar_inc2 = prove
 (`!tvs s n.
    t_wfs s ==>
    (t_walkstar (infer_deBruijn_inc tvs o_f s) (Infer_Tuvar n) =
     infer_deBruijn_inc tvs (t_walkstar s (Infer_Tuvar n)))`,
  CHEAT_TAC);;

(* ---------- Type substitution ---------- *)

let subst_infer_subst_swap = prove
 (`(!t tvs s uvar.
    t_wfs s ==>
    (
     t_walkstar s (infer_type_subst (ZIP tvs (MAP (\n. Infer_Tuvar (uvar +
       n)) (COUNT_LIST (LENGTH tvs)))) t) =
     infer_type_subst (ZIP tvs (MAP (\n. t_walkstar s (Infer_Tuvar (uvar +
       n))) (COUNT_LIST (LENGTH tvs)))) t)) /\
   (!ts tvs s uvar.
    t_wfs s ==>
    (
     MAP (t_walkstar s) (MAP (infer_type_subst (ZIP tvs (MAP (\n.
       Infer_Tuvar (uvar + n)) (COUNT_LIST (LENGTH tvs))))) ts) =
     MAP (infer_type_subst (ZIP tvs (MAP (\n. t_walkstar s (Infer_Tuvar
       (uvar + n))) (COUNT_LIST (LENGTH tvs))))) ts))`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:157: ML code, not ported *)

let infer_subst_FEMPTY = prove
 (`(!t. infer_subst FEMPTY t = t) /\
   (!ts. MAP (infer_subst FEMPTY) ts = ts)`,
  CHEAT_TAC);;

let infer_subst_submap = prove
 (`(!t s1 s2 m.
      s1 SUBMAP s2 /\
      {uv | uv IN t_vars t /\ m <= uv} SUBSET FDOM s1 /\
      (!uv. uv IN FDOM s2 DIFF FDOM s1 ==> m <= uv) ==>
      (infer_subst s1 t = infer_subst s2 t)) /\
   (!ts s1 s2 m.
      s1 SUBMAP s2 /\
      {uv | ?s. uv IN s /\ MEM s (MAP t_vars ts) /\ m <= uv} SUBSET FDOM s1
        /\
      (!uv. uv IN FDOM s2 DIFF FDOM s1 ==> m <= uv) ==>
      (MAP (infer_subst s1) ts = MAP (infer_subst s2) ts))`,
  CHEAT_TAC);;

(* generalise_list_length *)
let inferProps_generalise_list_length = prove
 (`!a b c d e f g.
   generalise_list a b c d = (e,f,g) ==> LENGTH g = LENGTH d`,
  CHEAT_TAC);;

let generalise_subst = prove
 (`(!t m n s tvs s' t'.
    (generalise m n s t = (tvs,s',t')) ==>
    (s SUBMAP s') /\
    (FDOM s' = FDOM s UNION {uv | uv IN t_vars t /\ m <= uv}) /\
    (!uv. uv IN FDOM s' DIFF FDOM s ==> (?tv. (FAPPLY s' uv = tv) /\ n <= tv
      /\ tv < tvs + n)) /\
    (!uv. uv IN t_vars t' ==> uv < m) /\
    (infer_subst s' t = infer_subst s t')) /\
   (!ts m n s tvs s' ts'.
    (generalise_list m n s ts = (tvs,s',ts')) ==>
    (s SUBMAP s') /\
    (FDOM s' = FDOM s UNION {uv | uv IN UNIONS (set_of_list (MAP t_vars ts))
      /\ m <= uv}) /\
    (!uv. uv IN FDOM s' DIFF FDOM s ==> (?tv. (FAPPLY s' uv = tv) /\ n <= tv
      /\ tv < tvs + n)) /\
    (!uv. uv IN UNIONS (set_of_list (MAP t_vars ts')) ==> uv < m) /\
    (MAP (infer_subst s') ts = MAP (infer_subst s) ts'))`,
  CHEAT_TAC);;

let generalise_subst_empty = prove
 (`!n ts tvs s ts'.
    (generalise_list 0 n FEMPTY ts = (tvs,s,ts')) ==>
    (FDOM s = {uv | uv IN UNIONS (set_of_list (MAP t_vars ts))}) /\
    (!uv. uv IN FDOM s ==> (?tv. (FAPPLY s uv = tv) /\ tv < tvs + n)) /\
    (UNIONS (set_of_list (MAP t_vars ts')) = {}) /\
    (ts' = MAP (infer_subst s) ts)`,
  CHEAT_TAC);;

(* ---------- Dealing with the monad ---------- *)

(* TODO: update *)
let infer_st_rewrs = prove
 (`(!st. (infer_st_next_uvar_fupd (K (infer_st_next_uvar st)) st) = st) /\
   (!st. (infer_st_subst_fupd (K (infer_st_subst st)) st) = st) /\
   (!st s. infer_st_subst (infer_st_subst_fupd (K s) st) = s) /\
   (!st s. infer_st_next_uvar (infer_st_subst_fupd (K s) st) =
     infer_st_next_uvar st) /\
   (!st uv. infer_st_next_uvar (infer_st_next_uvar_fupd (K uv) st) = uv) /\
   (!st uv. infer_st_subst (infer_st_next_uvar_fupd (K uv) st) =
     infer_st_subst st)`,
  CHEAT_TAC);;

(* st_ex_return_success[local] *)
let inferProps_st_ex_return_success = prove
 (`!v st v' st'.
   (st_ex_return v st = (M_success v',st')) =
   ((v = v') /\ (st = st'))`,
  CHEAT_TAC);;

(* st_ex_bind_success[local] *)
let inferProps_st_ex_bind_success = prove
 (`!f g st st' v.
   (st_ex_bind f g st = (M_success v,st')) =
   (?v' st''. (f st = (M_success v',st'')) /\ (g v' st'' = (M_success
     v,st')))`,
  CHEAT_TAC);;

(* [local] *)
let st_ex_ignore_bind_success = prove
 (`!f g st st' v.
   (st_ex_ignore_bind f g st = (M_success v,st')) =
   (?v' st''. (f st = (M_success v',st'')) /\ (g st'' = (M_success
     v,st')))`,
  CHEAT_TAC);;

(* [local] *)
let fresh_uvar_success = prove
 (`!st t st'.
   (fresh_uvar st = (M_success t,st')) =
   ((t = Infer_Tuvar (infer_st_next_uvar st)) /\
    (st' = infer_st_next_uvar_fupd (K (infer_st_next_uvar st + 1)) st))`,
  CHEAT_TAC);;

let n_fresh_uvar_success = prove
 (`!n st ts st'.
    (n_fresh_uvar n st = (M_success ts,st')) =
    ((ts = MAP (\n. Infer_Tuvar (infer_st_next_uvar st + n)) (COUNT_LIST n))
      /\
     (st' = infer_st_next_uvar_fupd (K (infer_st_next_uvar st + n)) st))`,
  CHEAT_TAC);;

(* [local] *)
let apply_subst_success = prove
 (`!t1 st1 t2 st2.
   (apply_subst t1 st1 = (M_success t2,st2)) =
   ((st2 = st1) /\
    (t2 = t_walkstar (infer_st_subst st1) t1))`,
  CHEAT_TAC);;

let add_constraint_success = prove
 (`!l t1 t2 st st' x.
    (add_constraint l t1 t2 st = (M_success x,st')) =
    ((x = one) /\ (?s. (t_unify (infer_st_subst st) t1 t2 = SOME s)
      /\ (st' = infer_st_subst_fupd (K s) st)))`,
  CHEAT_TAC);;

(* [local] *)
let add_constraints_success = prove
 (`!l ts1 ts2 st st' x.
   (add_constraints l ts1 ts2 st = (M_success x,st')) =
   ((LENGTH ts1 = LENGTH ts2) /\
    ((x = one) /\
    (infer_st_next_uvar st = infer_st_next_uvar st') /\
    (infer_st_next_id st = infer_st_next_id st') /\
    pure_add_constraints (infer_st_subst st) (ZIP ts1 ts2) (infer_st_subst
      st')))`,
  CHEAT_TAC);;

(* [local] *)
let add_constraints_nil2_success = prove
 (`(add_constraints l ts1 [] st = (M_success x,st')) = (ts1 = [] /\ st = st')`,
  CHEAT_TAC);;

(* [local] *)
let add_constraints_cons2_success = prove
 (`(add_constraints l ts1 (CONS t2 ts2) st = (M_success x,st')) = (?t1 tl1
  st''. ts1 = CONS t1 tl1 /\
     add_constraint l t1 t2 st = (M_success one,st'') /\
     add_constraints l tl1 ts2 st'' = (M_success x,st'))`,
  CHEAT_TAC);;

(* [local] *)
let failwith_success = prove
 (`!l m st v st'. (infer_failwith l m st = (M_success v,st')) = F`,
  CHEAT_TAC);;

(* [local] *)
let lookup_st_ex_success = prove
 (`!loc x err l st v st'.
   (lookup_st_ex loc err x l st = (M_success v,st')) =
   ((nsLookup l x = SOME v) /\ (st = st'))`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:502-507: ML code, not ported *)

(* HOL4 inferPropsScript.sml:509-511: ML code, not ported *)

(* HOL4 inferPropsScript.sml:513-519: ML code, not ported *)

(* HOL4 inferPropsScript.sml:521-523: ML code, not ported *)

let UNCURRY_rator = prove
 (`UNCURRY f x y = UNCURRY (\a b. f a b y) x`,
  CHEAT_TAC);;

(* [local] *)
let constrain_op_op_case = prove
 (`constrain_op l op ts st = (match op with
       ast_Opapp -> let x = one in constrain_op l op ts st
     | _ -> constrain_op l op ts st)`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:539-550: the ML values that the definitions
   below antiquote *)

(* HOL4 inferPropsScript.sml:552-553: HOL4 computes this statement *)
let constrain_op_success = prove
 (`constrain_op (l:loc_err_info) (op:ast_op) (ts:infer_t list) (st:infer_st)
  = (M_success (v:infer_t),(st':infer_st)) <=> (?(a:ast_arith) (p:prim_type).
  op = ast_Arith a p /\ UNCURRY (\(simple:bool) ((op_arg_ts:infer_t
  list),(op_ret_t:infer_t)). (if simple then (if ~(LENGTH ts = LENGTH
  op_arg_ts) then infer_failwith l (op_n_args_msg (ast_Arith a p) (LENGTH
  ts)) st else st_ex_bind (add_constraints l ts op_arg_ts) (\(u_:1).
  st_ex_return op_ret_t) st) else infer_failwith l (implode "Type mismatch")
  st)) (match supported_arith a p with NONE -> (F,[],Infer_Tapp [] Tbool_num)
  | SOME arity -> (T,REPLICATE arity (Infer_Tapp [] (t_num_of p)),Infer_Tapp
  [] (t_num_of p))) = (M_success v,st')) \/ (?(p:prim_type) (p0:prim_type)
  (t1:infer_t) (s:(num,infer_t)fmap). op = ast_FromTo p p0
  /\ supported_conversion p p0 /\ ts = [t1] /\ t_unify (infer_st_subst st) t1
  (Infer_Tapp [] (t_num_of p)) = SOME s /\ st' = infer_st_subst_fupd (K s) st
  /\ Infer_Tapp [] (t_num_of p0) = v) \/ (?(w:word_size) (s1:ast_shift)
  (n:num) (t1:infer_t) (s':(num,infer_t)fmap). op = ast_Shift w s1 n /\ ts =
  [t1] /\ t_unify (infer_st_subst st) t1 v = SOME s' /\ st' =
  infer_st_subst_fupd (K s') st /\ Infer_Tapp [] (word_tc w) = v) \/
  (?(t1:infer_t) (t2:infer_t) (s:(num,infer_t)fmap). op = ast_Equality /\ ts
  = [t1; t2] /\ t_unify (infer_st_subst st) t1 t2 = SOME s /\ st' =
  infer_st_subst_fupd (K s) st /\ Infer_Tapp [] Tbool_num = v) \/
  (?(t6:ast_test) (p:prim_type) (t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap). op = ast_Test t6 p /\ supported_test
  t6 p /\ ts = [t1; t1'] /\ t_unify (infer_st_subst st) t1 (Infer_Tapp []
  (t_num_of p)) = SOME s /\ t_unify s t1' (Infer_Tapp [] (t_num_of p)) = SOME
  s' /\ st' = infer_st_subst_fupd (K s') st /\ Infer_Tapp [] Tbool_num = v)
  \/ (?(t1':infer_t) (t2':infer_t) (st'':infer_st) (s:(num,infer_t)fmap). op
  = ast_Opapp /\ ts = [t1'; t2'] /\ fresh_uvar st = (M_success v,st'')
  /\ t_unify (infer_st_subst st'') t1' (Infer_Tapp [t2'; v] Tfn_num) = SOME s
  /\ st' = infer_st_subst_fupd (K s) st'') \/ (?(t1'':infer_t) (t2'':infer_t)
  (s:(num,infer_t)fmap). op = ast_Opassign /\ ts = [t1''; t2''] /\ t_unify
  (infer_st_subst st) t1'' (Infer_Tapp [t2''] Tref_num) = SOME s /\ st' =
  infer_st_subst_fupd (K s) st /\ Infer_Tapp [] Ttup_num = v) \/
  (?(t:infer_t). op = ast_Opref /\ ts = [t] /\ Infer_Tapp [t] Tref_num = v
  /\ st = st') \/ (?(t':infer_t) (st'':infer_st) (s:(num,infer_t)fmap). op =
  ast_Opderef /\ ts = [t'] /\ fresh_uvar st = (M_success v,st'') /\ t_unify
  (infer_st_subst st'') t' (Infer_Tapp [v] Tref_num) = SOME s /\ st' =
  infer_st_subst_fupd (K s) st'') \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap). op = ast_Aw8alloc /\ ts = [t1; t1']
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tint_num) = SOME s
  /\ t_unify s t1' (Infer_Tapp [] Tword8_num) = SOME s' /\ st' =
  infer_st_subst_fupd (K s') st /\ Infer_Tapp [] Tword8array_num = v) \/
  (?(t1:infer_t) (s:(num,infer_t)fmap) (t1':infer_t) (s':(num,infer_t)fmap).
  op = ast_Aw8sub /\ ts = [t1; t1'] /\ t_unify (infer_st_subst st) t1
  (Infer_Tapp [] Tword8array_num) = SOME s /\ t_unify s t1' (Infer_Tapp []
  Tint_num) = SOME s' /\ st' = infer_st_subst_fupd (K s') st /\ Infer_Tapp []
  Tword8_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap). op = ast_Aw8length
  /\ ts = [t1] /\ t_unify (infer_st_subst st) t1 (Infer_Tapp []
  Tword8array_num) = SOME s /\ st' = infer_st_subst_fupd (K s) st
  /\ Infer_Tapp [] Tint_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap) (t1'':infer_t)
  (s'':(num,infer_t)fmap). op = ast_Aw8update /\ ts = [t1; t1'; t1'']
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tword8array_num) = SOME s
  /\ t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' /\ t_unify s' t1''
  (Infer_Tapp [] Tword8_num) = SOME s'' /\ st' = infer_st_subst_fupd (K s'')
  st /\ Infer_Tapp [] Ttup_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap) (t1'':infer_t)
  (s'':(num,infer_t)fmap). op = ast_CopyStrStr /\ ts = [t1; t1'; t1'']
  /\ t_unify (infer_st_subst st) t1 v = SOME s /\ t_unify s t1' (Infer_Tapp
  [] Tint_num) = SOME s' /\ t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME
  s'' /\ st' = infer_st_subst_fupd (K s'') st /\ Infer_Tapp [] Tstring_num =
  v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap) (t1':infer_t)
  (s':(num,infer_t)fmap) (t1'':infer_t) (s'':(num,infer_t)fmap) (t16:infer_t)
  (s3:(num,infer_t)fmap) (t15:infer_t) (s2:(num,infer_t)fmap). op =
  ast_CopyStrAw8 /\ ts = [t1; t1'; t1''; t16; t15] /\ t_unify (infer_st_subst
  st) t1 (Infer_Tapp [] Tstring_num) = SOME s /\ t_unify s t1' (Infer_Tapp []
  Tint_num) = SOME s' /\ t_unify s' t1'' (Infer_Tapp [] Tint_num) = SOME s''
  /\ t_unify s'' t16 (Infer_Tapp [] Tword8array_num) = SOME s3 /\ t_unify s3
  t15 (Infer_Tapp [] Tint_num) = SOME s2 /\ st' = infer_st_subst_fupd (K s2)
  st /\ Infer_Tapp [] Ttup_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap) (t1'':infer_t)
  (s'':(num,infer_t)fmap). op = ast_CopyAw8Str /\ ts = [t1; t1'; t1'']
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tword8array_num) = SOME s
  /\ t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' /\ t_unify s' t1''
  (Infer_Tapp [] Tint_num) = SOME s'' /\ st' = infer_st_subst_fupd (K s'') st
  /\ Infer_Tapp [] Tstring_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap) (t1'':infer_t) (s'':(num,infer_t)fmap)
  (t16:infer_t) (s3:(num,infer_t)fmap) (t15:infer_t) (s2:(num,infer_t)fmap).
  op = ast_CopyAw8Aw8 /\ ts = [t1; t1'; t1''; t16; t15] /\ t_unify
  (infer_st_subst st) t1 (Infer_Tapp [] Tword8array_num) = SOME s /\ t_unify
  s t1' (Infer_Tapp [] Tint_num) = SOME s' /\ t_unify s' t1'' (Infer_Tapp []
  Tint_num) = SOME s'' /\ t_unify s'' t16 (Infer_Tapp [] Tword8array_num) =
  SOME s3 /\ t_unify s3 t15 (Infer_Tapp [] Tint_num) = SOME s2 /\ st' =
  infer_st_subst_fupd (K s2) st /\ Infer_Tapp [] Ttup_num = v) \/
  (?(t1:infer_t) (s:(num,infer_t)fmap). op = ast_Implode /\ ts = [t1]
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [Infer_Tapp [] Tchar_num]
  Tlist_num) = SOME s /\ st' = infer_st_subst_fupd (K s) st /\ Infer_Tapp []
  Tstring_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap). op = ast_Explode
  /\ ts = [t1] /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tstring_num)
  = SOME s /\ st' = infer_st_subst_fupd (K s) st /\ Infer_Tapp [Infer_Tapp []
  Tchar_num] Tlist_num = v) \/ (?(t1:infer_t) (s:(num,infer_t)fmap)
  (t1':infer_t) (s':(num,infer_t)fmap). op = ast_Strsub /\ ts = [t1; t1']
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tstring_num) = SOME s
  /\ t_unify s t1' (Infer_Tapp [] Tint_num) = SOME s' /\ st' =
  infer_st_subst_fupd (K s') st /\ Infer_Tapp [] Tchar_num = v) \/
  (?(t1:infer_t) (s:(num,infer_t)fmap). op = ast_Strlen /\ ts = [t1]
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [] Tstring_num) = SOME s
  /\ st' = infer_st_subst_fupd (K s) st /\ Infer_Tapp [] Tint_num = v) \/
  (?(t1:infer_t) (s:(num,infer_t)fmap). op = ast_Strcat /\ ts = [t1]
  /\ t_unify (infer_st_subst st) t1 (Infer_Tapp [v] Tlist_num) = SOME s
  /\ st' = infer_st_subst_fupd (K s) st /\ Infer_Tapp [] Tstring_num = v) \/
  (?(t'':infer_t) (uvar:infer_t) (st'':infer_st) (s:(num,infer_t)fmap). op =
  ast_VfromList /\ ts = [t''] /\ fresh_uvar st = (M_success uvar,st'')
  /\ t_unify (infer_st_subst st'') t'' (Infer_Tapp [uvar] Tlist_num) = SOME s
  /\ st' = infer_st_subst_fupd (K s) st'' /\ Infer_Tapp [uvar] Tvector_num =
  v) \/ (?(t16:infer_t) (t25:infer_t) (st'':infer_st) (s:(num,infer_t)fmap)
  (s':(num,infer_t)fmap). op = ast_Vsub /\ ts = [t16; t25] /\ fresh_uvar st =
  (M_success v,st'') /\ t_unify (infer_st_subst st'') t16 (Infer_Tapp [v]
  Tvector_num) = SOME s /\ t_unify s t25 (Infer_Tapp [] Tint_num) = SOME s'
  /\ st' = infer_st_subst_fupd (K s') st'') \/ (?(t5:infer_t) (uvar:infer_t)
  (st'':infer_st) (s:(num,infer_t)fmap). op = ast_Vlength /\ ts = [t5]
  /\ fresh_uvar st = (M_success uvar,st'') /\ t_unify (infer_st_subst st'')
  t5 (Infer_Tapp [uvar] Tvector_num) = SOME s /\ st' = infer_st_subst_fupd (K
  s) st'' /\ Infer_Tapp [] Tint_num = v) \/ (?(t15:infer_t) (t24:infer_t)
  (s:(num,infer_t)fmap). op = ast_Aalloc /\ ts = [t15; t24] /\ t_unify
  (infer_st_subst st) t15 (Infer_Tapp [] Tint_num) = SOME s /\ st' =
  infer_st_subst_fupd (K s) st /\ Infer_Tapp [t24] Tarray_num = v) \/
  (?(t14:infer_t) (uvar:infer_t) (st'':infer_st) (s:(num,infer_t)fmap). op =
  ast_AallocEmpty /\ ts = [t14] /\ fresh_uvar st = (M_success uvar,st'')
  /\ t_unify (infer_st_subst st'') t14 (Infer_Tapp [] Ttup_num) = SOME s
  /\ st' = infer_st_subst_fupd (K s) st'' /\ Infer_Tapp [uvar] Tarray_num =
  v) \/ (?(t13:infer_t) (t23:infer_t) (st'':infer_st) (s:(num,infer_t)fmap)
  (s':(num,infer_t)fmap). op = ast_Asub /\ ts = [t13; t23] /\ fresh_uvar st =
  (M_success v,st'') /\ t_unify (infer_st_subst st'') t13 (Infer_Tapp [v]
  Tarray_num) = SOME s /\ t_unify s t23 (Infer_Tapp [] Tint_num) = SOME s'
  /\ st' = infer_st_subst_fupd (K s') st'') \/ (?(t4:infer_t) (uvar:infer_t)
  (st'':infer_st) (s:(num,infer_t)fmap). op = ast_Alength /\ ts = [t4]
  /\ fresh_uvar st = (M_success uvar,st'') /\ t_unify (infer_st_subst st'')
  t4 (Infer_Tapp [uvar] Tarray_num) = SOME s /\ st' = infer_st_subst_fupd (K
  s) st'' /\ Infer_Tapp [] Tint_num = v) \/ (?(t12:infer_t) (t22:infer_t)
  (t3:infer_t) (s:(num,infer_t)fmap) (s':(num,infer_t)fmap). op = ast_Aupdate
  /\ ts = [t12; t22; t3] /\ t_unify (infer_st_subst st) t12 (Infer_Tapp [t3]
  Tarray_num) = SOME s /\ t_unify s t22 (Infer_Tapp [] Tint_num) = SOME s'
  /\ st' = infer_st_subst_fupd (K s') st /\ Infer_Tapp [] Ttup_num = v) \/
  (?(t11:infer_t) (t21:infer_t) (uvar:infer_t) (st'':infer_st)
  (s:(num,infer_t)fmap) (s':(num,infer_t)fmap). op = ast_ListAppend /\ ts =
  [t11; t21] /\ fresh_uvar st = (M_success uvar,st'') /\ t_unify
  (infer_st_subst st'') t11 v = SOME s /\ t_unify s t21 v = SOME s' /\ st' =
  infer_st_subst_fupd (K s') st'' /\ Infer_Tapp [uvar] Tlist_num = v) \/
  (?(t1:infer_t) (s:(num,infer_t)fmap) (t1':infer_t) (s':(num,infer_t)fmap).
  op = ast_ConfigGC /\ ts = [t1; t1'] /\ t_unify (infer_st_subst st) t1
  (Infer_Tapp [] Tint_num) = SOME s /\ t_unify s t1' (Infer_Tapp [] Tint_num)
  = SOME s' /\ st' = infer_st_subst_fupd (K s') st /\ Infer_Tapp [] Ttup_num
  = v) \/ (?(m:mlstring) (t1:infer_t) (s:(num,infer_t)fmap) (t1':infer_t)
  (s':(num,infer_t)fmap). op = ast_FFI m /\ ts = [t1; t1'] /\ t_unify
  (infer_st_subst st) t1 (Infer_Tapp [] Tstring_num) = SOME s /\ t_unify s
  t1' (Infer_Tapp [] Tword8array_num) = SOME s' /\ st' = infer_st_subst_fupd
  (K s') st /\ Infer_Tapp [] Ttup_num = v)`,
  CHEAT_TAC);;

(* [local] *)
let get_next_uvar_success = prove
 (`!st v st'.
   (get_next_uvar st = (M_success v,st')) =
   ((v = infer_st_next_uvar st) /\ (st = st'))`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:565-567: ML code, not ported *)

(* [local] *)
let guard_success = prove
 (`!P l m st v st'.
   (infer_guard P l m st = (M_success v,st')) =
   (P /\ (v = one) /\ (st = st'))`,
  CHEAT_TAC);;

let check_dups_success = prove
 (`!l f ls s r s'.
    check_dups l f ls s = (M_success r,s') <=>
    s' = s /\ ALL_DISTINCT ls`,
  CHEAT_TAC);;

let type_name_check_subst_success = prove
 (`(!t l f tenvT tvs r (s:'a) s'.
    type_name_check_subst l f tenvT tvs t s = (M_success r,s') <=>
    s = s' /\ r = type_name_subst tenvT t /\
    check_freevars_ast tvs t /\ check_type_names tenvT t) /\
   (!ts l f tenvT tvs r (s:'a) s'.
    type_name_check_subst_list l f tenvT tvs ts s = (M_success r,s') <=>
    s = s' /\ r = MAP (type_name_subst tenvT) ts /\
    ALL (check_freevars_ast tvs) ts /\ ALL (check_type_names tenvT) ts)`,
  CHEAT_TAC);;

let check_ctor_types_success = prove
 (`!l tenvT tvs ts s s'.
   check_ctor_types l tenvT tvs ts s = (M_success one,s') <=>
   s = s' /\
   ALL (\(cn,ts). ALL (check_freevars_ast tvs) ts /\
   ALL (check_type_names tenvT) ts) ts`,
  CHEAT_TAC);;

(* check_dup_ctors_thm *)
let inferProps_check_dup_ctors_thm = prove
 (`check_dup_ctors (tvs,tn,condefs) = ALL_DISTINCT (MAP FST condefs)`,
  CHEAT_TAC);;

let check_ctors_success = prove
 (`!l tenvT tds s s'.
    ALL_DISTINCT (MAP (FST o SND) tds) ==>
    (check_ctors l tenvT tds s = (M_success one,s') <=>
     s' = s /\ check_ctor_tenv tenvT tds)`,
  CHEAT_TAC);;

let check_type_definition_success = prove
 (`!l tenvT tds s r s'.
    check_type_definition l tenvT tds s = (M_success r,s') <=>
    s' = s /\ check_ctor_tenv tenvT tds`,
  CHEAT_TAC);;

(* [local] *)
let option_case_eq = prove
 (`!opt f g v st st'.
   ((match opt with NONE -> f | SOME x -> g x) st = (M_success v,st')) =
   (((opt = NONE) /\ (f st = (M_success v,st'))) \/ (?x. (opt = SOME x)
     /\ (g x st = (M_success v,st'))))`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:724-734: ML code, not ported *)

(* HOL4 inferPropsScript.sml:736-737: HOL4 computes this statement *)
let success_eqns = prove
 (`(!(v4:'a) (st:'b) (v6:'a) (st3:'b). st_ex_return v4 st = (M_success
  v6,st3) <=> v4 = v6 /\ st = st3) /\ (!(f3:'a->('b,'c)exc#'a)
  (g2:'b->'a->('d,'c)exc#'a) (st7:'a) (st5:'a) (v5:'d). st_ex_bind f3 g2 st7
  = (M_success v5,st5) <=> (?(v':'b) (st'':'a). f3 st7 = (M_success v',st'')
  /\ g2 v' st'' = (M_success v5,st5))) /\ (!(f3:'a->('b,'c)exc#'a)
  (g1:'a->('d,'c)exc#'a) (st7:'a) (st5:'a) (v5:'d). st_ex_ignore_bind f3 g1
  st7 = (M_success v5,st5) <=> (?(v':'b) (st'':'a). f3 st7 = (M_success
  v',st'') /\ g1 st'' = (M_success v5,st5))) /\ (!(st6:infer_st) (t3:infer_t)
  (st4:infer_st). fresh_uvar st6 = (M_success t3,st4) <=> t3 = Infer_Tuvar
  (infer_st_next_uvar st6) /\ st4 = infer_st_next_uvar_fupd (K
  (infer_st_next_uvar st6 + 1)) st6) /\ (!(t1:infer_t) (st1:infer_st)
  (t2:infer_t) (st2:infer_st). apply_subst t1 st1 = (M_success t2,st2) <=>
  st2 = st1 /\ t2 = t_walkstar (infer_st_subst st1) t1) /\ (!(l:loc_err_info)
  (t1:infer_t) (t2:infer_t) (st6:infer_st) (st4:infer_st) (x1:1).
  add_constraint l t1 t2 st6 = (M_success x1,st4) <=> x1 = one
  /\ (?(s2:(num,infer_t)fmap). t_unify (infer_st_subst st6) t1 t2 = SOME s2
  /\ st4 = infer_st_subst_fupd (K s2) st6)) /\ (!(loc:loc_err_info)
  (x2:(mlstring,mlstring)namespace_id) (err:mlstring)
  (l1:(mlstring,mlstring,'a)namespace) (st:'b) (v4:'a) (st3:'b). lookup_st_ex
  loc err x2 l1 st = (M_success v4,st3) <=> nsLookup l1 x2 = SOME v4 /\ st =
  st3) /\ (!(n:num) (st6:infer_st) (ts4:infer_t list) (st4:infer_st).
  n_fresh_uvar n st6 = (M_success ts4,st4) <=> ts4 = MAP (\(n:num).
  Infer_Tuvar (infer_st_next_uvar st6 + n)) (COUNT_LIST n) /\ st4 =
  infer_st_next_uvar_fupd (K (infer_st_next_uvar st6 + n)) st6)
  /\ (!(l:loc_err_info) (m:'a) (st:'b) (v:'c) (st3:'b). infer_failwith l m st
  = (M_success v,st3) <=> F) /\ (!(l:loc_err_info) (ts1:infer_t list)
  (ts2:infer_t list) (st6:infer_st) (st4:infer_st) (x1:1). add_constraints l
  ts1 ts2 st6 = (M_success x1,st4) <=> LENGTH ts1 = LENGTH ts2 /\ x1 = one
  /\ infer_st_next_uvar st6 = infer_st_next_uvar st4 /\ infer_st_next_id st6
  = infer_st_next_id st4 /\ pure_add_constraints (infer_st_subst st6) (ZIP
  ts1 ts2) (infer_st_subst st4)) /\ (!(v1:1). v1 = one) /\ (!(l:loc_err_info)
  (tenvT:(mlstring,mlstring,mlstring list#t)namespace) (tds:(mlstring
  list#mlstring#(mlstring#ast_t list) list) list) (s:'a) (r2:1) (s':'a).
  check_type_definition l tenvT tds s = (M_success r2,s') <=> s' = s
  /\ check_ctor_tenv tenvT tds) /\ (!(st6:infer_st) (v3:num) (st4:infer_st).
  get_next_uvar st6 = (M_success v3,st4) <=> v3 = infer_st_next_uvar st6
  /\ st6 = st4) /\ (apply_subst_list ts4 st6 = (M_success (v2:infer_t
  list),st4) <=> st_ex_bind infer_read (\(st6:infer_st). st_ex_return (MAP
  (t_walkstar (infer_st_subst st6)) ts4)) st6 = (M_success v2,st4))
  /\ (!(P:bool) (l:loc_err_info) (m:'a) (st:'b) (v1:1) (st3:'b). infer_guard
  P l m st = (M_success v1,st3) <=> P /\ v1 = one /\ st = st3) /\ infer_read
  = (\(s:'a). (M_success s,s)) /\ (!(opt:'a option) (f2:'b->('c,'d)exc#'e)
  (g:'a->'b->('c,'d)exc#'e) (v:'c) (st:'b) (st':'e). ((match opt with NONE ->
  f2 | SOME x -> g x) st) = (M_success v,st') <=> opt = NONE /\ f2 st =
  (M_success v,st') \/ (?(x:'a). opt = SOME x /\ g x st = (M_success v,st')))
  /\ (!(l:loc_err_info) (f1:'a->'b) (ls:'a list) (s1:'c) (r2:1) (s3:'c).
  check_dups l f1 ls s1 = (M_success r2,s3) <=> s3 = s1 /\ ALL_DISTINCT ls)
  /\ ((!(t:ast_t) (l:loc_err_info) (f:mlstring->mlstring)
  (tenvT:(mlstring,mlstring,mlstring list#t)namespace) (tvs:mlstring list)
  (r1:t) (s:'a) (s':'a). type_name_check_subst l f tenvT tvs t s = (M_success
  r1,s') <=> s = s' /\ r1 = type_name_subst tenvT t /\ check_freevars_ast tvs
  t /\ check_type_names tenvT t) /\ (!(ts3:ast_t list) (l:loc_err_info)
  (f:mlstring->mlstring) (tenvT:(mlstring,mlstring,mlstring list#t)namespace)
  (tvs:mlstring list) (r:t list) (s:'a) (s':'a). type_name_check_subst_list l
  f tenvT tvs ts3 s = (M_success r,s') <=> s = s' /\ r = MAP (type_name_subst
  tenvT) ts3 /\ ALL (check_freevars_ast tvs) ts3 /\ ALL (check_type_names
  tenvT) ts3)) /\ (!(l:loc_err_info) (tenvT:(mlstring,mlstring,mlstring
  list#t)namespace) (tvs:mlstring list) (ts:(mlstring#ast_t list) list)
  (s:'a) (s':'a). check_ctor_types l tenvT tvs ts s = (M_success one,s') <=>
  s = s' /\ ALL (\((cn:mlstring),(ts3:ast_t list)). ALL (check_freevars_ast
  tvs) ts3 /\ ALL (check_type_names tenvT) ts3) ts) /\ (!(l:loc_err_info)
  (tenvT:(mlstring,mlstring,mlstring list#t)namespace) (tds:(mlstring
  list#mlstring#(mlstring#ast_t list) list) list) (s:'a) (s':'a).
  ALL_DISTINCT (MAP (FST o SND) tds) ==> (check_ctors l tenvT tds s =
  (M_success one,s') <=> s' = s /\ check_ctor_tenv tenvT tds))`,
  CHEAT_TAC);;

let remove_pair_lem = prove
 (`(!f v. (\(x,y). f x y) v = f (FST v) (SND v)) /\
   (!f v. (\(x,y,z). f x y z) v = f (FST v) (FST (SND v)) (SND (SND v)))`,
  CHEAT_TAC);;

(* ---------- Simple structural properties ---------- *)

let infer_funs_length = prove
 (`!l ienv funs ts st1 st2.
    (infer_funs l ienv funs st1 = (M_success ts,st2)) ==>
    (LENGTH funs = LENGTH ts)`,
  CHEAT_TAC);;

let type_name_check_subst_state = prove
 (`(!t l err tenvT fvs (st:'a) r st'. type_name_check_subst l err tenvT fvs t
  st = (r,st') ==> st = st') /\
   (!ts l err tenvT fvs (st:'a) r st'. type_name_check_subst_list l err
     tenvT fvs ts st = (r,st') ==> st = st')`,
  CHEAT_TAC);;

let infer_p_bindings = prove
 (`(!l cenv p st t env st'.
      (infer_p l cenv p st = (M_success (t,env),st')) ==>
      (ast_pat_bindings p = MAP FST env)) /\
   (!l cenv ps st ts env st'.
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
      (ast_pats_bindings ps = MAP FST env))`,
  CHEAT_TAC);;

(* ---------- Dealing with the constraint set ---------- *)

(* [local] *)
let pure_add_constraints_append2 = prove
 (`!s1 ts s2 t1 t2.
   t_wfs s1 /\
   pure_add_constraints s1 ts s2 /\
   (t_walkstar s1 t1 = t_walkstar s1 t2) ==>
   (t_walkstar s2 t1 = t_walkstar s2 t2)`,
  CHEAT_TAC);;

let pure_add_constraints_apply = prove
 (`!s1 ts s2.
    t_wfs s1 /\
    pure_add_constraints s1 ts s2 ==>
    MAP (t_walkstar s2 o FST) ts = MAP (t_walkstar s2 o SND) ts`,
  CHEAT_TAC);;

let pure_add_constraints_append = prove
 (`!s1 ts1 s3 ts2.
    pure_add_constraints s1 (APPEND ts1 ts2) s3 =
    (?s2. pure_add_constraints s1 ts1 s2 /\ pure_add_constraints s2 ts2
      s3)`,
  CHEAT_TAC);;

let infer_p_constraints = prove
 (`(!l cenv p st t env st'.
      (infer_p l cenv p st = (M_success (t,env),st')) ==>
      (?ts. pure_add_constraints (infer_st_subst st) ts (infer_st_subst
        st'))) /\
   (!l cenv ps st ts env st'.
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
      (?ts'. pure_add_constraints (infer_st_subst st) ts' (infer_st_subst
        st')))`,
  CHEAT_TAC);;

let infer_e_constraints = prove
 (`(!l ienv e st st' t.
      (infer_e l ienv e st = (M_success t,st')) ==>
      (?ts. pure_add_constraints (infer_st_subst st) ts (infer_st_subst
        st'))) /\
   (!l ienv es st st' ts.
      (infer_es l ienv es st = (M_success ts,st')) ==>
      (?ts. pure_add_constraints (infer_st_subst st) ts (infer_st_subst
        st'))) /\
   (!l ienv pes t1 t2 st st'.
      (infer_pes l ienv pes t1 t2 st = (M_success one,st')) ==>
      (?ts. pure_add_constraints (infer_st_subst st) ts (infer_st_subst
        st'))) /\
   (!l ienv funs st st' ts'.
      (infer_funs l ienv funs st = (M_success ts',st')) ==>
      (?ts. pure_add_constraints (infer_st_subst st) ts (infer_st_subst
        st')))`,
  CHEAT_TAC);;

let pure_add_constraints_wfs = prove
 (`!s1 ts s2.
    pure_add_constraints s1 ts s2 /\
    t_wfs s1 ==>
    t_wfs s2`,
  CHEAT_TAC);;

(* ---------- The next unification variable is monotone non-decreasing ---------- *)

let infer_p_next_uvar_mono = prove
 (`(!l cenv p st t env st'.
      (infer_p l cenv p st = (M_success (t,env),st')) ==> infer_st_next_uvar
      st <= infer_st_next_uvar st') /\
   (!l cenv ps st ts env st'.
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
        infer_st_next_uvar
      st <= infer_st_next_uvar st')`,
  CHEAT_TAC);;

let infer_e_next_uvar_mono = prove
 (`(!l ienv e st st' t.
      (infer_e l ienv e st = (M_success t,st')) ==> infer_st_next_uvar
      st <= infer_st_next_uvar st') /\
   (!l ienv es st st' ts.
      (infer_es l ienv es st = (M_success ts,st')) ==> infer_st_next_uvar
      st <= infer_st_next_uvar st') /\
   (!l ienv pes t1 t2 st st'.
      (infer_pes l ienv pes t1 t2 st = (M_success one,st')) ==>
        infer_st_next_uvar
      st <= infer_st_next_uvar st') /\
   (!l ienv funs st st' ts.
      (infer_funs l ienv funs st = (M_success ts,st')) ==>
        infer_st_next_uvar
      st <= infer_st_next_uvar st')`,
  CHEAT_TAC);;

(* ---------- The inferencer builds well-formed substitutions ---------- *)

let infer_p_wfs = prove
 (`(!l cenv p st t env st'.
      t_wfs (infer_st_subst st) /\
      (infer_p l cenv p st = (M_success (t,env),st')) ==>
      t_wfs (infer_st_subst st')) /\
   (!l cenv ps st ts env st'.
      t_wfs (infer_st_subst st) /\
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
     t_wfs (infer_st_subst st'))`,
  CHEAT_TAC);;

let infer_e_wfs = prove
 (`(!l ienv e st st' t.
      infer_e l ienv e st = (M_success t,st') /\
      t_wfs (infer_st_subst st) ==>
      t_wfs (infer_st_subst st')) /\
   (!l ienv es st st' ts.
      infer_es l ienv es st = (M_success ts,st') /\
      t_wfs (infer_st_subst st) ==>
      t_wfs (infer_st_subst st')) /\
   (!l ienv pes t1 t2 st st'.
      infer_pes l ienv pes t1 t2 st = (M_success one,st') /\
      t_wfs (infer_st_subst st) ==>
      t_wfs (infer_st_subst st')) /\
   (!l ienv funs st st' ts'.
      infer_funs l ienv funs st = (M_success ts',st') /\
      t_wfs (infer_st_subst st) ==>
      t_wfs (infer_st_subst st'))`,
  CHEAT_TAC);;

(* ---------- The invariants of the inferencer ---------- *)

let check_t_more = prove
 (`(!t tvs. check_t tvs {} t ==> (!uvs. check_t tvs uvs t)) /\
   (!ts tvs. ALL (check_t tvs {}) ts ==> (!uvs. ALL (check_t tvs uvs) ts))`,
  CHEAT_TAC);;

let check_t_more2 = prove
 (`(!t tvs uvs. check_t tvs uvs t ==> (!tvs'. check_t (tvs' + tvs) uvs t)) /\
   (!ts tvs uvs. ALL (check_t tvs uvs) ts ==> (!tvs'. ALL (check_t (tvs' +
     tvs) uvs) ts))`,
  CHEAT_TAC);;

let check_t_more3 = prove
 (`(!t uvs tvs. check_t tvs (count uvs) t ==> (!uvs'. check_t tvs (count (uvs +
  uvs')) t)) /\
   (!ts uvs tvs. ALL (check_t tvs (count uvs)) ts ==> (!uvs'. ALL (check_t
     tvs (count (uvs + uvs'))) ts))`,
  CHEAT_TAC);;

let check_t_more4 = prove
 (`(!t uvs tvs. check_t tvs (count uvs) t ==> (!uvs'. uvs <= uvs' ==> check_t
  tvs (count uvs') t)) /\
   (!ts uvs tvs. ALL (check_t tvs (count uvs)) ts ==> (!uvs'. uvs <= uvs'
     ==> ALL (check_t tvs (count uvs')) ts))`,
  CHEAT_TAC);;

let check_t_more5 = prove
 (`(!t uvs tvs. check_t tvs uvs t ==> (!uvs'. uvs SUBSET uvs' ==> check_t tvs
  uvs' t)) /\
   (!ts uvs tvs. ALL (check_t tvs uvs) ts ==> (!uvs'. uvs SUBSET uvs' ==>
     ALL (check_t tvs uvs') ts))`,
  CHEAT_TAC);;

let check_t_t_vars = prove
 (`!tvs uvs t.
    check_t tvs uvs t ==> t_vars t SUBSET uvs`,
  CHEAT_TAC);;

(* [local] *)
let check_s_more = prove
 (`!s tvs uvs. check_s tvs (count uvs) s ==> check_s tvs (count (uvs + 1)) s`,
  CHEAT_TAC);;

let check_s_more2 = prove
 (`!s uvs. check_s tvs (count uvs) s ==> (!uvs'. uvs <= uvs' ==> check_s tvs
  (count uvs') s)`,
  CHEAT_TAC);;

let check_s_more3 = prove
 (`!s uvs. check_s tvs uvs s ==> (!uvs'. uvs SUBSET uvs' ==> check_s tvs uvs'
  s)`,
  CHEAT_TAC);;

let check_s_more5 = prove
 (`!s uvs tvs uvs'. check_s tvs uvs s /\ uvs SUBSET uvs' ==> check_s tvs uvs'
  s`,
  CHEAT_TAC);;

let check_t_deBruijn_inc2 = prove
 (`!inc t s. check_t tvs s t ==> check_t (inc + tvs) s (infer_deBruijn_inc
  inc t)`,
  CHEAT_TAC);;

let check_t_deBruijn_inc = prove
 (`!inc t. check_t 0 UNIV t ==> (infer_deBruijn_inc inc t = t)`,
  CHEAT_TAC);;

let infer_deBruijn_subst_twice = prove
 (`(!t.
    check_t (LENGTH subst2) uvs t ==>
    (infer_deBruijn_subst subst1 (infer_deBruijn_subst subst2 t) =
     infer_deBruijn_subst (MAP (infer_deBruijn_subst subst1) subst2) t)) /\
   (!ts.
    ALL (check_t (LENGTH subst2) uvs) ts ==>
    MAP ((infer_deBruijn_subst subst1) o (infer_deBruijn_subst subst2)) ts =
    MAP (infer_deBruijn_subst (MAP (infer_deBruijn_subst subst1) subst2))
      ts)`,
  CHEAT_TAC);;

let check_t_subst = prove
 (`!tvs (tvs':num->bool) t s.
    t_wfs s /\
    check_t tvs {} t ==>
    (t = (t_walkstar (infer_deBruijn_inc tvs o_f s) t))`,
  CHEAT_TAC);;

let t_vwalk_check = prove
 (`!s. t_wfs s ==>
    (!n tvs uvs t.
      n IN uvs /\
      check_s tvs uvs s ==>
      check_t tvs uvs (t_vwalk s n))`,
  CHEAT_TAC);;

(* [local] *)
let t_walkstar_check' = prove
 (`!s. t_wfs s ==>
   (!t tvs uvs.
     check_s tvs (uvs UNION FDOM s) s /\
     check_t tvs (uvs UNION FDOM s) t ==>
     check_t tvs uvs (t_walkstar s t))`,
  CHEAT_TAC);;

let t_walkstar_check = prove
 (`!s t tvs uvs.
      t_wfs s /\
      check_s tvs (uvs UNION FDOM s) s /\
      check_t tvs (uvs UNION FDOM s) t ==>
      check_t tvs uvs (t_walkstar s t)`,
  CHEAT_TAC);;

(* [local] *)
let t_walkstar_uncheck_lem = prove
 (`!s. t_wfs s ==>
     (!t max_tvs uvs.
     check_t max_tvs uvs (t_walkstar s t) ==>
     check_t max_tvs (uvs UNION FDOM s) t)`,
  CHEAT_TAC);;

let t_walkstar_uncheck = prove
 (`!s t max_tvs uvs.
    check_t max_tvs uvs (t_walkstar s t) /\
    t_wfs s ==>
    check_t max_tvs (uvs UNION FDOM s) t`,
  CHEAT_TAC);;

(* [local] *)
let t_unify_check_s_help = prove
 (`(!s t1 t2. t_wfs s ==>
     (!tvs uvs s'.
            check_s tvs uvs s /\
            check_t tvs uvs t1 /\
            check_t tvs uvs t2 /\
            (t_unify s t1 t2 = SOME s') ==>
            check_s tvs uvs s')) /\
   (!s ts1 ts2. t_wfs s ==>
     (!tvs uvs s'.
            check_s tvs uvs s /\
            ALL (check_t tvs uvs) ts1 /\
            ALL (check_t tvs uvs) ts2 /\
            (ts_unify s ts1 ts2 = SOME s') ==>
            check_s tvs uvs s'))`,
  CHEAT_TAC);;

let check_t_walkstar = prove
 (`(!t tvs s.
      t_wfs s /\
      check_t tvs (FDOM s) t /\
      (!uv. uv IN FDOM s ==> check_t tvs {} (t_walkstar s (Infer_Tuvar uv)))
        ==>
      check_t tvs {} (t_walkstar s t)) /\
   (!ts tvs s.
      t_wfs s /\
      ALL (check_t tvs (FDOM s)) ts /\
      (!uv. uv IN FDOM s ==> check_t tvs {} (t_walkstar s (Infer_Tuvar uv)))
        ==>
      ALL (check_t tvs {} o t_walkstar s) ts)`,
  CHEAT_TAC);;

(* [local] *)
let t_walkstar_no_vars = prove
 (`!tvs uvs t s.
   t_wfs s /\
   uvs = {} /\
   check_t tvs uvs t ==>
   t_walkstar s t = t`,
  CHEAT_TAC);;

(* t_walkstar_no_vars *)
let inferProps_t_walkstar_no_vars = prove
 (`!tvs t s.
    t_wfs s /\
    check_t tvs {} t ==>
    t_walkstar s t = t`,
  CHEAT_TAC);;

let t_unify_check_s = prove
 (`!s1 tvs uvs t1 t2 s2.
    t_unify s1 t1 t2 = SOME s2 /\
    t_wfs s1 /\
    check_s tvs uvs s1 /\
    check_t tvs uvs t1 /\
    check_t tvs uvs t2 ==>
    check_s tvs uvs s2`,
  CHEAT_TAC);;

let pure_add_constraints_check_s = prove
 (`!s1 tvs uvs ts s2.
    pure_add_constraints s1 ts s2 /\
    t_wfs s1 /\
    ALL (\(t1,t2). check_t tvs (count uvs) t1 /\ check_t tvs (count uvs) t2)
      ts /\
    check_s tvs (count uvs) s1 ==>
    check_s tvs (count uvs) s2`,
  CHEAT_TAC);;

let infer_p_check_t = prove
 (`(!l cenv p st t env st'.
      (infer_p l cenv p st = (M_success (t,env),st')) ==>
      ALL (\(x,t). check_t 0 (count (infer_st_next_uvar st')) t) env /\
      check_t 0 (count (infer_st_next_uvar st')) t) /\
   (!l cenv ps st ts env st'.
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
      ALL (\(x,t). check_t 0 (count (infer_st_next_uvar st')) t) env /\
      ALL (check_t 0 (count (infer_st_next_uvar st'))) ts)`,
  CHEAT_TAC);;

(* [local] *)
let check_infer_type_subst = prove
 (`(!t tvs uvs.
   check_freevars 0 tvs t ==>
   check_t 0 (count (LENGTH tvs + uvs)) (infer_type_subst (ZIP tvs (MAP (\n.
     Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH tvs)))) t)) /\
   (!ts tvs uvs.
   ALL (check_freevars 0 tvs) ts ==>
   ALL (\t. check_t 0 (count (LENGTH tvs + uvs)) (infer_type_subst (ZIP
     tvs (MAP (\n. Infer_Tuvar (uvs + n)) (COUNT_LIST (LENGTH tvs)))) t)) ts)`,
  CHEAT_TAC);;

(* moved this one around a bit *)
let infer_type_subst_empty_check = prove
 (`(!t.
   check_freevars 0 [] t ==>
   check_t 0 {} (infer_type_subst [] t)) /\
   (!ts.
   ALL (check_freevars 0 []) ts ==>
   ALL (check_t 0 {}) (MAP (infer_type_subst []) ts))`,
  CHEAT_TAC);;

let type_name_check_subst_thm = prove
 (`(!t l err tenvT fvs (st:'a) r st'.
     type_name_check_subst l err tenvT fvs t st = (M_success r,st') ==>
     check_freevars_ast fvs t /\ check_type_names tenvT t /\
     r = type_name_subst tenvT t) /\
   (!ts l err tenvT fvs (st:'a) rs st'.
     type_name_check_subst_list l err tenvT fvs ts st = (M_success rs,st')
       ==>
     ALL (check_freevars_ast fvs) ts /\ ALL (check_type_names tenvT) ts /\
     rs = MAP (type_name_subst tenvT) ts)`,
  CHEAT_TAC);;

let type_name_check_subst_comp_thm = prove
 (`(!t l err tenvT fvs (st:'a) r.
     check_freevars_ast fvs t /\ check_type_names tenvT t ==>
     type_name_check_subst l err tenvT fvs t st =
       (M_success (type_name_subst tenvT t),st)) /\
   (!ts l err tenvT fvs (st:'a) rs st'.
     ALL (check_freevars_ast fvs) ts /\ ALL (check_type_names tenvT) ts ==>
     type_name_check_subst_list l err tenvT fvs ts st =
       (M_success (MAP (type_name_subst tenvT) ts),st))`,
  CHEAT_TAC);;

let infer_p_check_s = prove
 (`(!l ienv p st t env st' tvs.
    infer_p l ienv p st = (M_success (t,env),st') /\
    t_wfs (infer_st_subst st) /\
    tenv_ctor_ok (inf_env_inf_c ienv) /\
    tenv_abbrev_ok (inf_env_inf_t ienv) /\
    check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
    check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st')) /\
   (!l ienv ps st ts env st' tvs.
    infer_ps l ienv ps st = (M_success (ts,env),st') /\
    t_wfs (infer_st_subst st) /\
    tenv_ctor_ok (inf_env_inf_c ienv) /\
    tenv_abbrev_ok (inf_env_inf_t ienv) /\
    check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
    check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st'))`,
  CHEAT_TAC);;

let check_env_more = prove
 (`!uvs e.
    nsAll (\x (tvs,t). check_t tvs (count uvs) t) e ==>
    (!uvs'. uvs <= uvs' ==> nsAll (\x (tvs,t). check_t tvs (count uvs') t)
      e)`,
  CHEAT_TAC);;

let check_env_letrec_lem = prove
 (`!uvs funs uvs'.
    ((funs = []) \/ (uvs' + LENGTH funs <= uvs)) ==>
    nsAll (\x (tvs,t). check_t tvs (count uvs) t)
      (alist_to_ns (MAP2 (\(f,x,e) uvar. (f,0,uvar)) funs (MAP (\n.
        Infer_Tuvar (n + uvs')) (COUNT_LIST (LENGTH funs)))))`,
  CHEAT_TAC);;

(* [local] *)
let check_t_infer_db_subst = prove
 (`(!t uvs tvs.
    check_t 0 (count (uvs + tvs)) (infer_deBruijn_subst (MAP (\n.
      Infer_Tuvar (uvs + n)) (COUNT_LIST tvs)) t) =
    check_t tvs (count (uvs + tvs)) t) /\
   (!ts uvs tvs.
    ALL (check_t 0 (count (uvs + tvs)) o infer_deBruijn_subst (MAP (\n.
      Infer_Tuvar (uvs + n)) (COUNT_LIST tvs))) ts =
    ALL (check_t tvs (count (uvs + tvs))) ts)`,
  CHEAT_TAC);;

let check_t_infer_db_subst2 = prove
 (`(!t tvs1 tvs2.
     check_t tvs1 (count tvs2) (infer_deBruijn_subst (MAP (\n. Infer_Tuvar
       n) (COUNT_LIST tvs2)) t) =
     check_t (tvs1 + tvs2) (count tvs2) t) /\
   (!ts tvs1 tvs2.
     ALL (check_t tvs1 (count tvs2) o infer_deBruijn_subst (MAP (\n.
       Infer_Tuvar n) (COUNT_LIST tvs2))) ts =
     ALL (check_t (tvs1 + tvs2) (count tvs2)) ts)`,
  CHEAT_TAC);;

let infer_e_check_t = prove
 (`(!l ienv e st st' t.
      infer_e l ienv e st = (M_success t,st') /\
      ienv_val_ok (count (infer_st_next_uvar st)) (inf_env_inf_v ienv) ==>
     check_t 0 (count (infer_st_next_uvar st')) t) /\
   (!l ienv es st st' ts.
      infer_es l ienv es st = (M_success ts,st') /\
      ienv_val_ok (count (infer_st_next_uvar st)) (inf_env_inf_v ienv) ==>
      ALL (check_t 0 (count (infer_st_next_uvar st'))) ts) /\
   (!l ienv pes t1 t2 st st'.
      infer_pes l ienv pes t1 t2 st = (M_success one,st') /\
     ienv_val_ok (count (infer_st_next_uvar st)) (inf_env_inf_v ienv) ==>
      T) /\
   (!l ienv funs st st' ts'.
      infer_funs l ienv funs st = (M_success ts',st') /\
      ienv_val_ok (count (infer_st_next_uvar st)) (inf_env_inf_v ienv) ==>
      ALL (check_t 0 (count (infer_st_next_uvar st'))) ts')`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:1836-1837: ML code, not ported *)

(* HOL4 inferPropsScript.sml:1839-1840: ML code, not ported *)

let constrain_op_wfs = prove
 (`!l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t,st') /\
    t_wfs (infer_st_subst st) ==>
    t_wfs (infer_st_subst st')`,
  CHEAT_TAC);;

let constrain_op_check_t = prove
 (`!l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t,st') /\
    ALL (check_t 0 (count (infer_st_next_uvar st))) ts ==>
    check_t 0 (count (infer_st_next_uvar st')) t`,
  CHEAT_TAC);;

let constrain_op_check_s = prove
 (`!l tvs op ts t st st'.
    constrain_op l op ts st = (M_success t,st') /\
    t_wfs (infer_st_subst st) /\
    ALL (check_t 0 (count (infer_st_next_uvar st))) ts /\
    check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
    check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st')`,
  CHEAT_TAC);;

let ienv_ok_def = new_definition
  `ienv_ok uvars ienv <=>
     ienv_val_ok uvars (inf_env_inf_v ienv) /\
     tenv_ctor_ok (inf_env_inf_c ienv) /\
     tenv_abbrev_ok (inf_env_inf_t ienv)`;;

let ienv_ok_more = prove
 (`!uv uv' ienv. ienv_ok (count uv) ienv /\ uv <= uv' ==> ienv_ok (count uv')
  ienv`,
  CHEAT_TAC);;

let infer_e_check_s = prove
 (`(!l ienv e st st' t tvs.
      infer_e l ienv e st = (M_success t,st') /\
      t_wfs (infer_st_subst st) /\
      ienv_ok (count (infer_st_next_uvar st)) ienv /\
      check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
      check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st')) /\
   (!l ienv es st st' ts tvs.
      infer_es l ienv es st = (M_success ts,st') /\
      t_wfs (infer_st_subst st) /\
      ienv_ok (count (infer_st_next_uvar st)) ienv /\
      check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
      check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st')) /\
   (!l ienv pes t1 t2 st st' tvs.
      infer_pes l ienv pes t1 t2 st = (M_success one,st') /\
      t_wfs (infer_st_subst st) /\
      ienv_ok (count (infer_st_next_uvar st)) ienv /\
      check_t 0 (count (infer_st_next_uvar st)) t1 /\
      check_t 0 (count (infer_st_next_uvar st)) t2 /\
      check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
      check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st')) /\
   (!l ienv funs st st' ts' tvs.
      infer_funs l ienv funs st = (M_success ts',st') /\
      t_wfs (infer_st_subst st) /\
      ienv_ok (count (infer_st_next_uvar st)) ienv /\
      check_s tvs (count (infer_st_next_uvar st)) (infer_st_subst st) ==>
      check_s tvs (count (infer_st_next_uvar st')) (infer_st_subst st'))`,
  CHEAT_TAC);;

(* [local] *)
let generalise_complete_lemma = prove
 (`!tvs ts.
   (!uv. uv IN FDOM (FEMPTY |++ ts) ==> (?tv. FAPPLY (FEMPTY |++ ts) uv = tv
     /\ tv < tvs)) ==>
   (!uv. uv IN FDOM (FEMPTY |++ MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) ts)
     ==> (?tv. FAPPLY (FEMPTY |++ MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) ts)
     uv = Infer_Tvar_db tv /\ tv < tvs))`,
  CHEAT_TAC);;

(* [local] *)
let generalise_complete_lemma2 = prove
 (`!s ts.
   t_wfs s /\
   ALL_DISTINCT (MAP FST ts) /\
   ALL (\t. t = Infer_Tapp [] TC_unit \/ (?tvs. t = Infer_Tvar_db tvs)) (MAP
     SND ts) /\
   DISJOINT (FDOM s) (FDOM (FEMPTY |++ ts)) ==>
   pure_add_constraints s (MAP (\(uv,t). (Infer_Tuvar uv,t)) ts) (s |++
     ts)`,
  CHEAT_TAC);;

let infer_subst_var_def = new_definition
  `infer_subst_var s t =
     match t with
       Infer_Tuvar n ->
     (match FLOOKUP s n with NONE -> Infer_Tuvar n
       | SOME tv -> Infer_Tvar_db tv)
     | t -> t`;;

(* [local] *)
let generalise_complete_lemma4 = prove
 (`!s. t_wfs s ==>
   (!t s'. t_wfs (s |++ MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) s') /\
          ALL_DISTINCT (MAP FST s') /\
          DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (\(uv,tv).
            (uv,Infer_Tvar_db tv)) s')) ==>
          infer_subst_var (FEMPTY |++ s') (t_vwalk s t) = t_vwalk (s |++
            MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) s') t)`,
  CHEAT_TAC);;

(* [local] *)
let generalise_complete_lemma5 = prove
 (`!s. t_wfs s ==>
   (!t s'. t_wfs (s |++ MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) s') ==>
          ALL_DISTINCT (MAP FST s') /\
          DISJOINT (FDOM s) (FDOM (FEMPTY |++ MAP (\(uv,tv).
            (uv,Infer_Tvar_db tv)) s')) ==>
          infer_subst (FEMPTY |++ s') (t_walkstar s t) = t_walkstar (s |++
            MAP (\(uv,tv). (uv,Infer_Tvar_db tv)) s') t)`,
  CHEAT_TAC);;

(* fst_lem[local] *)
let inferProps_fst_lem = prove
 (`FST = (\(x,y). x)`,
  CHEAT_TAC);;

(* HOL4 inferPropsScript.sml:2462-2468: HOL4 computes this statement *)
let t_ind = prove
 (`!(P:t->bool). (!(m:mlstring). P (Tvar m)) /\ (!(n:num). P (Tvar_db n))
  /\ (!(l:t list). ALL P l ==> (!(n:num). P (Tapp l n))) ==> (!(t:t). P t)`,
  CHEAT_TAC);;

(* Rename (type_system) type identifiers with a function *)
make_size "t";;
(* the termination relation that HOL4 gives is
     MEASURE (\(_,y). t_size y)
   which is not one that HOL Light takes here; the one
   below is what the port found for it *)
(* HOL4 inferPropsScript.sml:2474-2481: the tactic that proves the
   termination *)
let ts_tid_rename_def,ts_tid_rename_ind = define_wf
  `MEASURE (\(_2,y). t_size y)`
  `ts_tid_rename f t =
     match t with
       Tapp ts tn -> Tapp (MAP (ts_tid_rename f) ts) (f tn)
     | t -> t`;;

(* HOL4 inferPropsScript.sml:2483: ML code, not ported *)

let ts_tid_rename_I = prove
 (`ts_tid_rename I = I`,
  CHEAT_TAC);;
add_simp ts_tid_rename_I;;

(* All type ids in a type belonging to a set *)
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 inferPropsScript.sml:2497-2504: the tactic that proves the
   termination *)
let set_tids_def,set_tids_ind = define_wf
  `MEASURE t_size`
  `set_tids x1 =
     match x1 with
       Tapp ts tn -> tn INSERT (UNIONS (set_of_list (MAP set_tids ts)))
     | _ -> {}`;;

(* HOL4 inferPropsScript.sml:2506: ML code, not ported *)

let set_tids_ts_tid_rename = prove
 (`!f t. set_tids (ts_tid_rename f t) = IMAGE f (set_tids t)`,
  CHEAT_TAC);;

let set_tids_subset_def = new_definition
  `set_tids_subset tids t <=> set_tids t SUBSET tids`;;

let set_tids_subset_type_subst = prove
 (`!s t tids.
   FEVERY (set_tids_subset tids o SND) s /\
   set_tids_subset tids t ==>
   set_tids_subset tids (typeSystem_type_subst s t)`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE t_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 inferPropsScript.sml:2547-2553: the tactic that proves the
   termination *)
let unconvert_t_def,unconvert_t_ind = define_shaped_rec
  "nested"
  `(unconvert_t (Tvar_db n) = Infer_Tvar_db n) /\
   (unconvert_t (Tapp ts tc) = Infer_Tapp (MAP unconvert_t ts) tc) /\
   (unconvert_t (Tvar v) = Infer_Tuvar ARB)`;;

(* HOL4 inferPropsScript.sml:2555: ML code, not ported *)

(* Properties about inferencer type identifiers *)
make_size "infer_t";;
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 inferPropsScript.sml:2561-2568: the tactic that proves the
   termination *)
let inf_set_tids_def,inf_set_tids_ind = define_wf
  `MEASURE infer_t_size`
  `inf_set_tids x1 =
     match x1 with
       Infer_Tapp ts tn -> tn INSERT (UNIONS (set_of_list (MAP inf_set_tids
         ts)))
     | _ -> {}`;;

let inf_set_tids_subset_def = new_definition
  `inf_set_tids_subset tids t <=> inf_set_tids t SUBSET tids`;;

let typeSystem_t_ind =
  SIMP_RULE [] (CAKE_SPEC `\uu0 uu1 x. P x` deBruijn_subst_ind);;

let inf_set_tids_infer_type_subst_SUBSET = prove
 (`!subst (t:t).
     inf_set_tids (infer_type_subst subst t) SUBSET
     set_tids t UNION UNIONS (IMAGE inf_set_tids (set_of_list (MAP SND
       subst)))`,
  CHEAT_TAC);;

let inf_set_tids_infer_deBruijn_subst_SUBSET = prove
 (`!subst t.
     inf_set_tids (infer_deBruijn_subst subst t) SUBSET
     inf_set_tids t UNION UNIONS (IMAGE inf_set_tids (set_of_list subst))`,
  CHEAT_TAC);;

let inf_set_tids_unconvert = prove
 (`!t. inf_set_tids (unconvert_t t) = set_tids t`,
  CHEAT_TAC);;

(* all the tids used in a tenv *)
let inf_set_tids_ienv_def = new_definition
  `inf_set_tids_ienv tids (ienv:inf_env) <=>
   nsAll (\i (ls,t). inf_set_tids_subset tids (unconvert_t t))
     (inf_env_inf_t ienv) /\
   nsAll (\i (ls,ts,tid). ALL (\t. inf_set_tids_subset tids (unconvert_t t))
     ts /\ tid IN tids) (inf_env_inf_c ienv) /\
   nsAll (\i (n,t). inf_set_tids_subset tids t) (inf_env_inf_v ienv)`;;

let inf_set_tids_subst_def = new_definition
  `inf_set_tids_subst tids subst <=>
   (!t. t IN FRANGE subst ==> inf_set_tids_subset tids t)`;;

let prim_tids_def = new_definition
  `prim_tids contain' tids <=>
     ALL (\x. x IN tids <=> contain') (CONS Tlist_num (CONS Tbool_num
       prim_type_nums))`;;

let set_tids_subset_type_name_subst = prove
 (`!tenvt t tids.
   prim_tids T tids /\
   nsAll (\i (ls,t). set_tids_subset tids t) tenvt ==>
   set_tids_subset tids (type_name_subst tenvt t)`,
  CHEAT_TAC);;

let generalise_complete = prove
 (`!n s l tvs s' ts next_uvar.
    generalise_list 0 n FEMPTY (MAP (t_walkstar s) l) = (tvs,s',ts) /\
    t_wfs s /\
    check_s 0 (count next_uvar) s /\
    ALL (\t. check_t 0 (count next_uvar) t) l ==>
    (?ec1 last_sub.
      (ts = MAP (t_walkstar last_sub) l) /\
      t_wfs last_sub /\
      sub_completion (tvs + n) next_uvar s ec1 last_sub /\
      (TC_unit IN tids /\ inf_set_tids_subst tids s ==> inf_set_tids_subst
        tids last_sub))
    // ∧ EVERY (check_t tvs (count ???)) (MAP FST ec1 ++ MAP SND ec1)`,
  CHEAT_TAC);;

(* [local] *)
let init_infer_state_wfs = prove
 (`t_wfs (infer_st_subst (init_infer_state st)) /\
    check_s 0 {} (infer_st_subst (init_infer_state st))`,
  CHEAT_TAC);;

let init_infer_state_next_uvar = prove
 (`infer_st_next_uvar
      (init_infer_state st) = 0`,
  CHEAT_TAC);;
add_simp init_infer_state_next_uvar;;

let init_infer_state_subst = prove
 (`infer_st_subst
      (init_infer_state st) = FEMPTY`,
  CHEAT_TAC);;
add_simp init_infer_state_subst;;

let t_wfs_FEMPTY = prove
 (`t_wfs FEMPTY`,
  CHEAT_TAC);;
add_simp t_wfs_FEMPTY;;

let t_wfs_init_infer_state = prove
 (`t_wfs (infer_st_subst (init_infer_state s))`,
  CHEAT_TAC);;
add_simp t_wfs_init_infer_state;;

(* HOL4 inferPropsScript.sml:2902-2940: a proof *)

(* [local] *)
let eta2_thm = prove
 (`(\x. f a b x) = f a b`,
  CHEAT_TAC);;

(* [local] *)
let check_env_letrec_lem2 = prove
 (`!funs.
     nsAll (\x (tvs,t). check_t tvs (count (LENGTH funs)) t)
       (alist_to_ns (MAP2 (\(f,x,e) uvar. (f,0,uvar))
                       funs
                       (MAP (\n. Infer_Tuvar n) (COUNT_LIST (LENGTH
                         funs)))))`,
  CHEAT_TAC);;

let ienv_ok_extend_dec_ienv = prove
 (`!e1 e2 n. ienv_ok n e1 /\ ienv_ok n e2 ==> ienv_ok n (extend_dec_ienv e1
  e2)`,
  CHEAT_TAC);;

let infer_d_check = prove
 (`(!d ienv st1 st2 ienv'.
    infer_d ienv d st1 = (M_success ienv',st2) /\
    ienv_ok {} ienv ==>
    ienv_ok {} ienv') /\
   (!ds ienv st1 st2 ienv'.
    infer_ds ienv ds st1 = (M_success ienv',st2) /\
    ienv_ok {} ienv ==>
    ienv_ok {} ienv')`,
  CHEAT_TAC);;

let infer_p_next_id_const = prove
 (`(!l cenv p st t env st'.
      (infer_p l cenv p st = (M_success (t,env),st')) ==> infer_st_next_id
      st = infer_st_next_id st') /\
   (!l cenv ps st ts env st'.
      (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
        infer_st_next_id
      st = infer_st_next_id st')`,
  CHEAT_TAC);;

let infer_e_next_id_const = prove
 (`(!l ienv e st st' t.
      (infer_e l ienv e st = (M_success t,st')) ==> infer_st_next_id
      st = infer_st_next_id st') /\
   (!l ienv es st st' ts.
      (infer_es l ienv es st = (M_success ts,st')) ==> infer_st_next_id
      st = infer_st_next_id st') /\
   (!l ienv pes t1 t2 st st'.
      (infer_pes l ienv pes t1 t2 st = (M_success one,st')) ==>
        infer_st_next_id
      st = infer_st_next_id st') /\
   (!l ienv funs st st' ts.
      (infer_funs l ienv funs st = (M_success ts,st')) ==> infer_st_next_id
      st = infer_st_next_id st')`,
  CHEAT_TAC);;

let infer_d_next_id_mono = prove
 (`(!d ienv st t st'.
    infer_d ienv d st = (M_success t,st') ==> infer_st_next_id
    st <= infer_st_next_id st') /\
   (!ds ienv st ts st'.
    (infer_ds ienv ds st = (M_success ts,st') ==> infer_st_next_id
    st <= infer_st_next_id st'))`,
  CHEAT_TAC);;

(* [local] *)
let count_list_one = prove
 (`COUNT_LIST 1 = [0]`,
  CHEAT_TAC);;

(* [local] *)
let check_freevars_more_append = prove
 (`(!t x fvs1 fvs2.
   check_freevars x fvs1 t ==>
   check_freevars x (APPEND fvs2 fvs1) t /\
   check_freevars x (APPEND fvs1 fvs2) t) /\
   (!ts x fvs1 fvs2.
   ALL (check_freevars x fvs1) ts ==>
   ALL (check_freevars x (APPEND fvs2 fvs1)) ts /\
   ALL (check_freevars x (APPEND fvs1 fvs2)) ts)`,
  CHEAT_TAC);;

let check_freevars_more = prove
 (`!a b c. check_freevars a b c ==> (!b'. set_of_list b SUBSET set_of_list b'
  ==> check_freevars a b' c)`,
  CHEAT_TAC);;

let check_t_infer_type_subst_dbs = prove
 (`!m w t n u ls.
    check_freevars m w t /\
    m + LENGTH ls <= n /\
    (ls = [] ==> 0 < m) ==>
    check_t n u (infer_type_subst (ZIP ls (MAP Infer_Tvar_db (COUNT_LIST
      (LENGTH ls)))) t)`,
  CHEAT_TAC);;

let nub_eq_nil = prove
 (`!ls. nub ls = [] <=> ls = []`,
  CHEAT_TAC);;

let ienv_ok_lift = prove
 (`!mn ienv n. ienv_ok n ienv ==> ienv_ok n (lift_ienv mn ienv)`,
  CHEAT_TAC);;

let sub_completion_wfs = prove
 (`!n uvars s1 ts s2.
    t_wfs s1 /\
    sub_completion n uvars s1 ts s2 ==>
    t_wfs s2`,
  CHEAT_TAC);;

let infer_deBruijn_subst_id = prove
 (`(!t. infer_deBruijn_subst [] t = t) /\
    (!ts. MAP (infer_deBruijn_subst []) ts = ts)`,
  CHEAT_TAC);;

let deBruijn_subst_nothing = prove
 (`(!t.
   deBruijn_subst 0 [] t = t) /\
   (!ts.
   MAP (deBruijn_subst 0 []) ts = ts)`,
  CHEAT_TAC);;

let infer_deBruijn_subst_id2 = prove
 (`(!t.
   check_t tvs {} t ==>
   infer_deBruijn_subst (list_of_seq (Infer_Tvar_db) tvs) t = t) /\
   (!ts.
   ALL (check_t tvs {}) ts ==>
   MAP (infer_deBruijn_subst (list_of_seq (Infer_Tvar_db) tvs)) ts = ts)`,
  CHEAT_TAC);;

let check_t_infer_deBruijn_subst = prove
 (`!subst t tvs uvs.
     check_t (tvs + LENGTH subst) uvs t /\
     ALL (check_t tvs uvs) subst ==>
     check_t tvs uvs (infer_deBruijn_subst subst t)`,
  CHEAT_TAC);;

let infer_deBruijn_subst_uncheck = prove
 (`!s t max_tvs uvs.
    check_t max_tvs uvs (infer_deBruijn_subst s t) ==>
    check_t (max_tvs + LENGTH s) uvs t`,
  CHEAT_TAC);;

let db_subst_inc_id = prove
 (`!inst t.
    infer_deBruijn_subst inst (infer_deBruijn_inc (LENGTH inst) t) = t`,
  CHEAT_TAC);;

let t_walkstar_db_subst = prove
 (`!inst t s.
    t_wfs s ==>
    t_walkstar s (infer_deBruijn_subst inst t) =
    infer_deBruijn_subst (MAP (t_walkstar s) inst)
               (t_walkstar (infer_deBruijn_inc (LENGTH inst) o_f s) t)`,
  CHEAT_TAC);;

let generalise_subst_exist = prove
 (`(t_wfs s /\
   (!uv. uv IN FDOM s ==> check_t tvs {} (t_walkstar s (Infer_Tuvar uv))))
     ==>
   (!t subst n smap a b t'.
   LENGTH subst = n /\
   FRANGE smap SUBSET count n /\
   (!x. MEM x subst ==> check_t tvs {} x) /\
   t_vars t SUBSET FDOM s /\
   check_t 0 (FDOM s) t /\
   (!x. x IN FDOM smap ==> EL (FAPPLY smap x) subst = t_walkstar s
     (Infer_Tuvar x)) /\
   generalise 0 n smap t = (a,b,t') ==>
   (?subst'.
   LENGTH subst' = a /\
   (!x. MEM x subst' ==> check_t tvs {} x) /\
   (!x. x IN FDOM b ==> EL (FAPPLY b x) (APPEND subst subst') = t_walkstar s
     (Infer_Tuvar x)))) /\
   (!ts subst n smap a b ts'.
   LENGTH subst = n /\
   FRANGE smap SUBSET count n /\
   (!x. MEM x subst ==> check_t tvs {} x) /\
   ALL (\t. t_vars t SUBSET FDOM s) ts /\
   ALL (check_t 0 (FDOM s)) ts /\
   (!x. x IN FDOM smap ==> EL (FAPPLY smap x) subst = t_walkstar s
     (Infer_Tuvar x)) /\
   generalise_list 0 n smap ts = (a,b,ts') ==>
   (?subst'.
   LENGTH subst' = a /\
   (!x. MEM x subst' ==> check_t tvs {} x) /\
   (!x. x IN FDOM b ==> EL (FAPPLY b x) (APPEND subst subst') = t_walkstar
     s (Infer_Tuvar x))))`,
  CHEAT_TAC);;

let infer_deBruijn_subst_infer_subst_walkstar = prove
 (`!b subst n m.
   FRANGE b SUBSET count (LENGTH subst) /\
   t_wfs s ==>
   ((!t.
   (!x. x IN t_vars t ==> EL (FAPPLY b x) subst = t_walkstar s (Infer_Tuvar
     x)) /\
   check_t 0 m t /\
   t_vars t SUBSET FDOM b ==>
   infer_deBruijn_subst subst (infer_subst b t) =
   t_walkstar s t) /\
   (!ts.
   ALL (\t. (!x. x IN t_vars t ==> EL (FAPPLY b x) subst = t_walkstar s
     (Infer_Tuvar x))) ts /\
   ALL (check_t 0 m) ts /\
   ALL (\t. t_vars t SUBSET FDOM b) ts ==>
   MAP ((infer_deBruijn_subst subst) o (infer_subst b)) ts =
   MAP (t_walkstar s) ts))`,
  CHEAT_TAC);;

let remap_tenv_def = new_definition
  `remap_tenv f tenv =
   mk_type_env (nsMap (\(n,t). (n,ts_tid_rename f t)) (type_env_v tenv))
     (nsMap (\(ls,ts,tid). (ls,MAP (ts_tid_rename f) ts,f tid)) (type_env_c
     tenv)) (nsMap (\(ls,t). (ls,ts_tid_rename f t)) (type_env_t tenv))`;;

let remap_tenv_I = prove
 (`remap_tenv I = I`,
  CHEAT_TAC);;
add_simp remap_tenv_I;;

let t_vwalk_set_tids = prove
 (`!s. t_wfs s ==>
   (!v.
   inf_set_tids_subst tids s ==>
   inf_set_tids (t_vwalk s v) SUBSET tids)`,
  CHEAT_TAC);;

let t_walk_set_tids = prove
 (`!s t t'.
   t_wfs s /\
   inf_set_tids_subst tids s /\
   inf_set_tids_subset tids t /\
   t_walk s t = t' ==>
   inf_set_tids_subset tids t'`,
  CHEAT_TAC);;

let t_walkstar_set_tids = prove
 (`!s t t'.
   t_wfs s /\
   inf_set_tids_subst tids s /\
   inf_set_tids_subset tids t /\
   t_walkstar s t = t' ==>
   inf_set_tids_subset tids t'`,
  CHEAT_TAC);;

let t_unify_set_tids = prove
 (`(!s t1 t2. t_wfs s ==>
   (!s'.
   inf_set_tids_subst tids s /\
   inf_set_tids_subset tids t1 /\
   inf_set_tids_subset tids t2 /\
   t_unify s t1 t2 = SOME s' ==>
   inf_set_tids_subst tids s')) /\
   (!s ts1 ts2. t_wfs s ==>
   (!s'.
   inf_set_tids_subst tids s /\
   ALL (inf_set_tids_subset tids) ts1 /\
   ALL (inf_set_tids_subset tids) ts2 /\
   ts_unify s ts1 ts2 = SOME s' ==>
   inf_set_tids_subst tids s'))`,
  CHEAT_TAC);;

let pure_add_constraints_set_tids = prove
 (`!s1 ls s2.
   t_wfs s1 /\
   ALL (inf_set_tids_subset tids) (MAP FST ls) /\
   ALL (inf_set_tids_subset tids) (MAP SND ls) /\
   inf_set_tids_subst tids s1 /\
   pure_add_constraints s1 ls s2 ==>
   inf_set_tids_subst tids s2`,
  CHEAT_TAC);;

let inferProps_hide_def = new_definition
  `inferProps_hide x = x`;;

let infer_p_inf_set_tids = prove
 (`(!l cenv p st t env st'.
   (infer_p l cenv p st = (M_success (t,env),st')) ==>
   prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
   inf_set_tids_subst tids (infer_st_subst st) /\ t_wfs (infer_st_subst st)
     ==>
   inf_set_tids_subset tids t /\
   ALL (inf_set_tids_subset tids o SND) env /\
   inf_set_tids_subst tids (infer_st_subst st')) /\
   (!l cenv ps st ts env st'.
   (infer_ps l cenv ps st = (M_success (ts,env),st')) ==>
   prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
   inf_set_tids_subst tids (infer_st_subst st) /\ t_wfs (infer_st_subst st)
     ==>
   ALL (inf_set_tids_subset tids) ts /\
   ALL (inf_set_tids_subset tids o SND) env /\
   inf_set_tids_subst tids (infer_st_subst st'))`,
  CHEAT_TAC);;

let constrain_op_set_tids = prove
 (`constrain_op l op ts st = (M_success t,st') /\
   ALL (inf_set_tids_subset tids) ts /\
   inf_set_tids_subst tids (infer_st_subst st) /\
   t_wfs (infer_st_subst st) /\ prim_tids T tids ==>
   inf_set_tids_subset tids t /\ inf_set_tids_subst tids (infer_st_subst
     st')`,
  CHEAT_TAC);;

let infer_e_inf_set_tids = prove
 (`(!l cenv p st t st'.
     (infer_e l cenv p st = (M_success t,st')) ==>
     prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
     inf_set_tids_subst tids (infer_st_subst st) /\ t_wfs (infer_st_subst
       st) ==>
     inf_set_tids_subset tids t /\
     inf_set_tids_subst tids (infer_st_subst st')) /\
   (!l cenv ps st ts st'.
     (infer_es l cenv ps st = (M_success ts,st')) ==>
     prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
     inf_set_tids_subst tids (infer_st_subst st) /\ t_wfs (infer_st_subst
       st) ==>
     ALL (inf_set_tids_subset tids) ts /\
     inf_set_tids_subst tids (infer_st_subst st')) /\
   (!l cenv ps t1 t2 st st'.
     (infer_pes l cenv ps t1 t2 st = (M_success one,st')) ==>
     prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
     inf_set_tids_subst tids (infer_st_subst st) /\
     inf_set_tids_subset tids t1 /\
     inf_set_tids_subset tids t2 /\ t_wfs (infer_st_subst st) ==>
     inf_set_tids_subst tids (infer_st_subst st')) /\
   (!l cenv funs st ts st'.
     (infer_funs l cenv funs st = (M_success ts,st')) ==>
     prim_tids T tids /\ inf_set_tids_ienv tids cenv /\
     inf_set_tids_subst tids (infer_st_subst st) /\ t_wfs (infer_st_subst
       st) ==>
     ALL (inf_set_tids_subset tids) ts /\
     inf_set_tids_subst tids (infer_st_subst st'))`,
  CHEAT_TAC);;

let generalise_inf_set_tids = prove
 (`(!d a b c e f g. generalise a b c d = (e,f,g) ==>
                    inf_set_tids g = inf_set_tids d) /\
   (!d a b c e f g. generalise_list a b c d = (e,f,g) ==>
                    ALL2 (inv_image (=) inf_set_tids) d g)`,
  CHEAT_TAC);;

let start_type_id_prim_tids_count = prove
 (`start_type_id <= n ==> prim_tids T (count n)`,
  CHEAT_TAC);;

let inf_set_tids_subst_FEMPTY = prove
 (`inf_set_tids_subst tids FEMPTY`,
  CHEAT_TAC);;
add_simp inf_set_tids_subst_FEMPTY;;

let build_ctor_tenv_FOLDR = prove
 (`!tenvT tds ids.
     LENGTH tds = LENGTH ids ==>
     build_ctor_tenv tenvT tds ids =
       ITLIST (\x a. nsAppend a x)
       (MAP (alist_to_ns o REVERSE)
          (MAP2 (\(tvs,tn,ctors) id. (MAP (\(cn,ts). (cn,tvs,MAP
            (type_name_subst tenvT) ts,id)) ctors))
              tds ids)) (alist_to_ns [])`,
  CHEAT_TAC);;

let build_ctor_tenv_FOLDL = prove
 (`!tenvT tds ids.
     LENGTH tds = LENGTH ids ==>
     build_ctor_tenv tenvT tds ids =
       FOLDL nsAppend (alist_to_ns [])
       (REVERSE
       (MAP (alist_to_ns o REVERSE)
          (MAP2 (\(tvs,tn,ctors) id. (MAP (\(cn,ts). (cn,tvs,MAP
            (type_name_subst tenvT) ts,id)) ctors))
              tds ids)))`,
  CHEAT_TAC);;

let nsMap_FOLDL_nsAppend = prove
 (`!ls ns. nsMap f (FOLDL nsAppend ns ls) =
   FOLDL nsAppend (nsMap f ns) (MAP (nsMap f) ls)`,
  CHEAT_TAC);;

let nsAll_FOLDL_nsAppend = prove
 (`!ls ns.
   nsAll P ns /\ ALL (nsAll P) ls ==> nsAll P (FOLDL nsAppend ns ls)`,
  CHEAT_TAC);;

let infer_d_inf_set_tids = prove
 (`(!d ienv st ienv' st'.
     infer_d ienv d st = (M_success ienv',st') /\
     start_type_id <= infer_st_next_id st /\
     inf_set_tids_ienv (count (infer_st_next_id st)) ienv ==>
     inf_set_tids_ienv (count (infer_st_next_id st')) ienv') /\
   (!ds ienv st ienv' st'.
     infer_ds ienv ds st = (M_success ienv',st') /\
     start_type_id <= infer_st_next_id st /\
     inf_set_tids_ienv (count (infer_st_next_id st)) ienv ==>
     inf_set_tids_ienv (count (infer_st_next_id st')) ienv')`,
  CHEAT_TAC);;

let infer_d_wfs = prove
 (`(!d ienv st ienv' st'.
     infer_d ienv d st = (M_success ienv',st') /\
     t_wfs (infer_st_subst st) ==>
     t_wfs (infer_st_subst st')) /\
   (!ds ienv st ienv' st'.
     infer_ds ienv ds st = (M_success ienv',st') /\
     t_wfs (infer_st_subst st) ==>
     t_wfs (infer_st_subst st'))`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["C";
   "id";
   "inst"];;

(* and the interface *)
let _ = unhide_overloads ();;
