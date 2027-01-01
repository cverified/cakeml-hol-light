(* ======================================================== *)
(*  candle_basis_evaluate: ported from HOL4's
    candle/prover/candle_basis_evaluateScript.sml
    A definition theory, with 4 definitions and 8 theorems.  Needed
    by candle_prover_semantics.ml.  *)
(* ======================================================== *)

(*
  Proving that the basis program only produces v_ok values.
 *)

needs "basis/pure/mlstring.ml";;
needs "candle/prover/ast_extras.ml";;
needs "candle/prover/candle_kernelProg.ml";;
needs "candle/prover/candle_kernel_vals.ml";;
needs "candle/prover/candle_prover_evaluate.ml";;
needs "candle/prover/candle_prover_inv.ml";;
needs "candle/prover/perms.ml";;
needs "lib/location.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/typeSystem.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "candle_basis_evaluate"
  ["ast_extras"; "candle_kernelProg"; "candle_prover_evaluate";
   "candle_prover_inv"; "evaluate"; "evaluateProps"; "misc"; "ml_prog";
   "namespaceProps"; "perms"; "semanticPrimitives";
   "semanticPrimitivesProps"];;

let simple_exp_def = new_definition
  `candle_basis_evaluate_simple_exp = ast_extras_every_exp (\x.
     match x with
       ast_App op xs -> (match op with
         ast_VfromList -> T
       | ast_Aw8alloc -> T
       | ast_Test _ _ -> T
       | ast_Arith _ _ -> T
       | ast_FromTo _ _ -> T
       | _ -> F)
     | ast_Lit lit -> T
     | ast_Var v -> T
     | ast_Con opt xs -> T
     | _ -> F)`;;

(* HOL4 candle_basis_evaluateScript.sml:39-56: HOL4 computes this statement *)
let simple_exp_simps = prove
 (`~(candle_basis_evaluate_simple_exp (ast_Raise (e:ast_exp)))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Handle e (pes:(ast_pat#ast_exp)
  list))) /\ candle_basis_evaluate_simple_exp (ast_Lit (lit:lit))
  /\ (candle_basis_evaluate_simple_exp (ast_Con
  (opt1:((mlstring,mlstring)namespace_id) option) (xs:ast_exp list)) <=> ALL
  candle_basis_evaluate_simple_exp xs) /\ candle_basis_evaluate_simple_exp
  (ast_Var (n1:(mlstring,mlstring)namespace_id))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Fun (n:mlstring) (x:ast_exp)))
  /\ (candle_basis_evaluate_simple_exp (ast_App (op:ast_op) xs) <=> (match op
  with ast_Arith v11 v12 -> T | ast_FromTo v13 v14 -> T | ast_Shift v15 v16
  v17 -> F | ast_Equality -> F | ast_Test v18 v19 -> T | ast_Opapp -> F |
  ast_Opassign -> F | ast_Opref -> F | ast_Opderef -> F | ast_Aw8alloc -> T |
  ast_Aw8sub -> F | ast_Aw8length -> F | ast_Aw8update -> F | ast_CopyStrStr
  -> F | ast_CopyStrAw8 -> F | ast_CopyAw8Str -> F | ast_CopyAw8Aw8 -> F |
  ast_XorAw8Str_unsafe -> F | ast_Implode -> F | ast_Explode -> F |
  ast_Strsub -> F | ast_Strlen -> F | ast_Strcat -> F | ast_VfromList -> T |
  ast_Vsub -> F | ast_Vlength -> F | ast_Aalloc -> F | ast_AallocEmpty -> F |
  ast_AallocFixed -> F | ast_Asub -> F | ast_Alength -> F | ast_Aupdate -> F
  | ast_Vsub_unsafe -> F | ast_Asub_unsafe -> F | ast_Aupdate_unsafe -> F |
  ast_Aw8sub_unsafe -> F | ast_Aw8update_unsafe -> F | ast_ThunkOp v20 -> F |
  ast_ListAppend -> F | ast_ConfigGC -> F | ast_FFI v21 -> F | ast_Eval -> F
  | ast_Env_id -> F) /\ ALL candle_basis_evaluate_simple_exp xs)
  /\ ~(candle_basis_evaluate_simple_exp (ast_Log (lop:lop) x (y:ast_exp)))
  /\ ~(candle_basis_evaluate_simple_exp (ast_If x y (z:ast_exp)))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Mat e pes))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Let (opt:mlstring option) x y))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Letrec
  (f:(mlstring#mlstring#ast_exp) list) x))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Tannot e (t:ast_t)))
  /\ ~(candle_basis_evaluate_simple_exp (ast_Lannot e (l:locs)))`,
  CHEAT_TAC);;
add_simp simple_exp_simps;;

let simple_pat_def = new_definition
  `simple_pat x1 =
   match x1 with
     ast_Pvar p -> T
   | ast_Pany -> T
   | _ -> F`;;
add_simp simple_pat_def;;

(* HOL4 candle_basis_evaluateScript.sml:64-71: this definition as HOL4
   prints it *)
let simple_dec_def = new_definition
  `simple_dec = every_dec (\(d:dec). (match d with Dlet l p v21 -> (match
  v21 with ast_Raise v94 -> candle_basis_evaluate_simple_exp (ast_Raise v94)
  /\ simple_pat p | ast_Handle v95 v96 -> candle_basis_evaluate_simple_exp
  (ast_Handle v95 v96) /\ simple_pat p | ast_Lit v97 ->
  candle_basis_evaluate_simple_exp (ast_Lit v97) /\ simple_pat p | ast_Con
  v98 v99 -> candle_basis_evaluate_simple_exp (ast_Con v98 v99)
  /\ simple_pat p | ast_Var v100 -> candle_basis_evaluate_simple_exp
  (ast_Var v100) /\ simple_pat p | ast_Fun n x -> simple_pat p | ast_App
  v103 v104 -> candle_basis_evaluate_simple_exp (ast_App v103 v104)
  /\ simple_pat p | ast_Log v105 v106 v107 ->
  candle_basis_evaluate_simple_exp (ast_Log v105 v106 v107) /\ simple_pat p
  | ast_If v108 v109 v110 -> candle_basis_evaluate_simple_exp (ast_If v108
  v109 v110) /\ simple_pat p | ast_Mat v111 v112 ->
  candle_basis_evaluate_simple_exp (ast_Mat v111 v112) /\ simple_pat p |
  ast_Let v113 v114 v115 -> candle_basis_evaluate_simple_exp (ast_Let v113
  v114 v115) /\ simple_pat p | ast_Letrec v116 v117 ->
  candle_basis_evaluate_simple_exp (ast_Letrec v116 v117) /\ simple_pat p |
  ast_Tannot v118 v119 -> candle_basis_evaluate_simple_exp (ast_Tannot v118
  v119) /\ simple_pat p | ast_Lannot v120 v121 ->
  candle_basis_evaluate_simple_exp (ast_Lannot v120 v121) /\ simple_pat p) |
  Dletrec l' f -> T | Dtype v24 v25 -> T | Dtabbrev v26 v27 v28 v29 -> T |
  Dexn v30 v31 v32 -> T | Dmod v33 v34 -> T | Dlocal v35 v36 -> T | Denv v37
  -> T))`;;

(* HOL4 candle_basis_evaluateScript.sml:73-79: this statement as HOL4 prints
   it *)
let simple_dec_Dlet = prove
 (`simple_dec (Dlet (l:locs) (p:ast_pat) (x:ast_exp)) <=> ((?(n:mlstring)
  (e:ast_exp). x = ast_Fun n e) \/ candle_basis_evaluate_simple_exp x)
  /\ simple_pat p`,
  CHEAT_TAC);;
add_simp simple_dec_Dlet;;

(* HOL4 candle_basis_evaluateScript.sml:81-91: HOL4 computes this statement *)
let simple_dec_simps = prove
 (`simple_dec (Dletrec (l:locs) (f:(mlstring#mlstring#ast_exp) list))
  /\ simple_dec (Dtype l (tds:(mlstring list#mlstring#(mlstring#ast_t list)
  list) list)) /\ simple_dec (Dtabbrev l (ns:mlstring list) (n:mlstring)
  (t:ast_t)) /\ simple_dec (Dexn l n (ts:ast_t list)) /\ (simple_dec (Dmod
  (mn:mlstring) (ds:dec list)) <=> ALL simple_dec ds) /\ (simple_dec (Dlocal
  (ds1:dec list) (ds2:dec list)) <=> ALL simple_dec ds1 /\ ALL simple_dec
  ds2) /\ simple_dec (Denv n)`,
  CHEAT_TAC);;
add_simp simple_dec_simps;;

let post_state_ok_def = new_definition
  `post_state_ok s <=>
     (!n. n IN kernel_types ==> semanticPrimitives_state_next_type_stamp s
       <= n) /\
     (!loc. loc IN kernel_locs ==> LENGTH (semanticPrimitives_state_refs
       s) <= loc)`;;

let evaluate_post_state_mono = prove
 (`evaluate s env xs = (s',res) /\
   post_state_ok s' ==>
     post_state_ok s`,
  CHEAT_TAC);;

let evaluate_decs_post_state_mono = prove
 (`!s env ds s' res.
     evaluate_evaluate_decs s env ds = (s',res) /\
     post_state_ok s' ==>
       post_state_ok s`,
  CHEAT_TAC);;

(* HOL4 candle_basis_evaluateScript.sml:128-167: ML code, not ported *)

let evaluate_basis_v_ok = prove
 (`((!s env xs. !res s' ctxt.
         evaluate s env xs = (s',res) /\
         post_state_ok s' /\
         (!id len tag tn.
            nsLookup (sem_env_c env) id = SOME (len,TypeStamp tag tn) ==>
              ~(tn IN kernel_types)) /\
         candle_prover_inv_env_ok ctxt env /\
         ALL candle_basis_evaluate_simple_exp xs ==>
           (match res with
             Rval vs -> ALL (candle_prover_inv_v_ok ctxt) vs
           | Rerr (Rraise v) -> candle_prover_inv_v_ok ctxt v
           | _ -> T)) /\ (!s env v ps errv. T) /\ (!s env ds. !res s' ctxt.
         evaluate_evaluate_decs s env ds = (s',res) /\
         post_state_ok s' /\
         (!id len tag tn.
            nsLookup (sem_env_c env) id = SOME (len,TypeStamp tag tn) ==>
              ~(tn IN kernel_types)) /\
         candle_prover_inv_env_ok ctxt env /\
         ALL simple_dec ds /\
         ALL safe_dec ds ==>
             (match res with
               Rval env1 ->
                 candle_prover_inv_env_ok ctxt (extend_dec_env env1 env) /\
                 (!id len tag tn.
                    nsLookup (sem_env_c (extend_dec_env env1 env)) id =
                    SOME (len,TypeStamp tag tn) ==> ~(tn IN kernel_types))
             | Rerr (Rraise v) -> candle_prover_inv_v_ok ctxt v
             | _ -> T)))`,
  CHEAT_TAC);;

(* HOL4 candle_basis_evaluateScript.sml:193-195: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:197-202: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:204-207: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:209-217: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:219-223: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:225-253: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:255-257: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:259-268: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:270-287: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:289-298: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:300-327: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:329-332: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:334-342: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:344-351: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:353-363: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:365-377: a proof *)

(* HOL4 candle_basis_evaluateScript.sml:379: a proof *)

let evaluate_basis_v_ok_decs = el 2 (CONJUNCTS evaluate_basis_v_ok);;

let post_state_ok_with_clock = prove
 (`post_state_ok (semanticPrimitives_state_clock_fupd (K ck) s) =
  post_state_ok s`,
  CHEAT_TAC);;
add_simp post_state_ok_with_clock;;

(* and the interface *)
let _ = unhide_overloads ();;
