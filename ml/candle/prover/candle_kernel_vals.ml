(* ======================================================== *)
(*  candle_kernel_vals: ported from HOL4's
    candle/prover/candle_kernel_valsScript.sml
    A definition theory, with 17 definitions and 103 theorems.
    Needed by 8 files of the port.  *)
(* ======================================================== *)

(*
  Theorems about values from the Candle kernel program
 *)

needs "basis/CharProg.ml";;
needs "basis/CommandLineProof.ml";;
needs "basis/DoubleProg.ml";;
needs "basis/IntProg.ml";;
needs "basis/MapProg.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/SetProg.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/pure/mlsexp.ml";;
needs "basis/pure/mlstring.ml";;
needs "candle/prover/ast_extras.ml";;
needs "candle/prover/candle_kernelProg.ml";;
needs "candle/prover/compute/compute.ml";;
needs "candle/prover/compute/compute_eval.ml";;
needs "candle/prover/compute/compute_exec.ml";;
needs "candle/prover/compute/compute_syntax.ml";;
needs "candle/prover/perms.ml";;
needs "candle/standard/ml_kernel/ml_hol_kernel_funsProg.ml";;
needs "candle/standard/ml_kernel/runtime_check.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/monadic/holKernelProof.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "candle/standard/syntax/holSyntaxExtra.ml";;
needs "candle/syntax-lib/holSyntaxLib.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_call.ml";;
needs "lib/balanced_map.ml";;
needs "lib/peg.ml";;
needs "lib/regexp_compiler.ml";;
needs "lib/term.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "candle_kernel_vals"
  ["ast_extras"; "candle_kernelProg"; "evaluate"; "evaluateProps";
   "holKernelProof"; "ml_hol_kernel_funsProg"; "ml_translator";
   "namespaceProps"; "perms"; "semanticPrimitives";
   "semanticPrimitivesProps"];;

let _ = do_list hide_constant ["id"];;


(* HOL4 candle_kernel_valsScript.sml:13: ML code, not ported *)

(* -------------------------------------------------------------------------
 * 'inferred' relation
 * ------------------------------------------------------------------------- *)

let kernel_funs_def = new_definition
  `kernel_funs = {
     // this list attempts to match the functions given in:
     // https://github.com/jrh13/hol-light/blob/master/fusion.ml
     types_v,
     get_type_arity_v,
     call_new_type_v,
     mk_type_v,
     mk_vartype_v,
     dest_type_v,
     dest_vartype_v,
     is_type_v,
     is_vartype_v,
     call_tyvars_v,
     call_type_subst_v,
     constants_v,
     get_const_type_v,
     new_constant_v,
     call_type_of_v,
     is_var_v,
     is_const_v,
     is_abs_v,
     is_comb_v,
     mk_var_v,
     mk_const_v,
     mk_abs_v,
     mk_comb_v,
     dest_var_v,
     dest_const_v,
     dest_comb_v,
     dest_abs_v,
     call_frees_v,
     freesl_v,
     call_freesin_v,
     call_vfree_in_v,
     call_type_vars_in_term_v,
     call_variant_v,
     vsubst_v,
     inst_v,
     rand_v,
     rator_v,
     dest_eq_v,
     dest_thm_v,
     hyp_v,
     concl_v,
     refl_v,
     trans_v,
     mk_comb_1_v,
     abs_1_v,
     beta_v,
     assume_v,
     eq_mp_v,
     deduct_antisym_rule_v,
     inst_type_v,
     inst_1_v,
     axioms_v,
     new_axiom_v,
     new_basic_definition_v,
     new_basic_type_definition_v,
     new_specification_v,
     Kernel_print_thm_v,
     // Compute additions
     compute_add_v,
     compute_v}`;;

(* HOL4 candle_kernel_valsScript.sml:92-101: HOL4 computes this statement *)
let kernel_funs_v_def = prove
 (`constants_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_122 (merge_env ml_hol_kernel_funsProg_env_120
  (merge_env ml_hol_kernel_funsProg_env_119 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))))
  (implode "v1") (ast_Mat (ast_Var (Short (implode "v1"))) [(ast_Pcon NONE
  [],ast_App ast_Opderef [ast_Var (Short (implode "the_term_constants"))])])
  /\ abs_1_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_111 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))) (implode
  "v48") (ast_Fun (implode "v49") (ast_Mat (ast_Var (Short (implode "v49")))
  [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v47";
  implode "v46"]),ast_Let NONE (ast_Mat (ast_Var (Short (implode "v48")))
  [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2";
  implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  (MAP ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Con
  NONE [ast_Var (Short (implode "v48")); ast_Var (Short (implode "v46"))])
  [(ast_Pcon NONE [ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar (implode
  "v35"); ast_Pvar (implode "v33")]; ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pcon (SOME (Short (implode
  "Const"))) [ast_Plit (ast_StrLit (implode "=")); ast_Pvar (implode "v31")];
  ast_Pvar (implode "v29")]; ast_Pvar (implode "v28")]],ast_If (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Long (implode "List") (Short
  (implode "exists"))); ast_App ast_Opapp [ast_Var (Short (implode
  "vfree_in_aux")); ast_Var (Short (implode "v48"))]]; ast_Var (Short
  (implode "v47"))]) (ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "ABS: variable is free in assumptions"))]))
  (ast_Let (SOME (implode "v27")) (ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "safe_mk_eq")); ast_Con (SOME (Short (implode
  "Abs"))) [ast_Var (Short (implode "v48")); ast_Var (Short (implode
  "v29"))]]; ast_Con (SOME (Short (implode "Abs"))) [ast_Var (Short (implode
  "v48")); ast_Var (Short (implode "v28"))]]) (ast_Con (SOME (Short (implode
  "Sequent"))) [ast_Var (Short (implode "v47")); ast_Var (Short (implode
  "v27"))]))); (ast_Pcon NONE [ast_Pvar (implode "v44"); ast_Pvar (implode
  "v43")],ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit
  (ast_StrLit (implode "ABS: not an equation"))]))]))])) /\ compute_v =
  semanticPrimitives_Closure (merge_env candle_kernelProg_env_56 (merge_env
  candle_kernelProg_env_55 (merge_env candle_kernelProg_env_4 (merge_env
  candle_kernelProg_env_3 (merge_env ml_hol_kernel_funsProg_env_123
  (merge_env ml_hol_kernel_funsProg_env_120 (merge_env
  ml_hol_kernel_funsProg_env_119 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))))))))
  (implode "v32") (ast_Fun (implode "v31") (ast_Mat (ast_Var (Short (implode
  "v32"))) [(ast_Pcon NONE [ast_Pvar (implode "v30"); ast_Pvar (implode
  "v29")],ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
  "check_thm")); ast_Var (Short (implode "v30"))]) (ast_Let NONE (ast_App
  ast_Opapp [ast_Var (Short (implode "check_thm")); ast_Var (Short (implode
  "v29"))]) (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v31")))
  [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2";
  implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  (MAP ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Handle
  (ast_If (ast_App (ast_Arith ast_Not ast_BoolT) [ast_App ast_Opapp [ast_Var
  (Short (implode "compute_init")); ast_Var (Short (implode "v30"))]])
  (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit
  (implode (APPEND "Kernel.compute: wrong theorems provided for initia"
  "lization")))])) (ast_Mat (ast_App ast_Opapp [ast_Var (Short (implode
  "dest_cexp")); ast_Var (Short (implode "v31"))]) [(ast_Pcon (SOME (Short
  (implode "None"))) [],ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode
  "Kernel.compute: term is not a compute_exp"))])); (ast_Pcon (SOME (Short
  (implode "Some"))) [ast_Pvar (implode "v27")],ast_Let (SOME (implode
  "v26")) (ast_If (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "check_cexp_closed")); ast_Con (SOME (Short (implode "[]"))) []];
  ast_Var (Short (implode "v27"))]) (ast_Con NONE []) (ast_Raise (ast_Con
  (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode (APPEND
  "Kernel.compute: free variables in starting express" "ion")))]))) (ast_Let
  (SOME (implode "v25")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Short (implode "map_2")); ast_Var (Short (implode "check_eqn"))]; ast_Var
  (Short (implode "v29"))]) (ast_Let (SOME (implode "v24")) (ast_If (ast_App
  ast_Opapp [ast_Var (Long (implode "List") (Short (implode
  "all_distinct"))); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long
  (implode "List") (Short (implode "map"))); ast_Var (Short (implode
  "fst"))]; ast_Var (Short (implode "v25"))]]) (ast_Con NONE []) (ast_Raise
  (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  (APPEND "Kernel.compute: non-distinct function names in equ"
  "ations")))]))) (ast_Let (SOME (implode "v18")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Long (implode "List") (Short (implode "map"))); ast_Fun
  (implode "v23") (ast_Mat (ast_Var (Short (implode "v23"))) [(ast_Pcon NONE
  [ast_Pvar (implode "v22"); ast_Pvar (implode "v21")],ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon NONE [ast_Pvar (implode "v20");
  ast_Pvar (implode "v19")],ast_Con NONE [ast_Var (Short (implode "v22"));
  ast_App ast_Opapp [ast_Var (Long (implode "List") (Short (implode
  "length"))); ast_Var (Short (implode "v20"))]])])])]; ast_Var (Short
  (implode "v25"))]) (ast_Let (SOME (implode "v17")) (ast_App ast_Opapp
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "check_consts")); ast_Var (Short (implode "v18"))]; ast_Lit (ast_StrLit
  (implode "starting cexpr"))]; ast_Var (Short (implode "v27"))]) (ast_Let
  (SOME (implode "v16")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Short (implode "map_2")); ast_Fun (implode "v13") (ast_Mat (ast_Var (Short
  (implode "v13"))) [(ast_Pcon NONE [ast_Pvar (implode "v12"); ast_Pvar
  (implode "v11")],ast_Mat (ast_Var (Short (implode "v11"))) [(ast_Pcon NONE
  [ast_Pvar (implode "v10"); ast_Pvar (implode "v9")],ast_App ast_Opapp
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "check_consts")); ast_Var (Short (implode "v18"))]; ast_Var (Short (implode
  "v12"))]; ast_Var (Short (implode "v9"))])])])]; ast_Var (Short (implode
  "v25"))]) (ast_Let (SOME (implode "v15")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "exec")); ast_App ast_Opapp [ast_Var (Short (implode "build_funs"));
  ast_Var (Short (implode "v25"))]]; ast_Con (SOME (Short (implode "[]")))
  []]; ast_Var (Short (implode "compute_default_clock"))]; ast_App ast_Opapp
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "to_ce"));
  ast_Var (Short (implode "v25"))]; ast_Con (SOME (Short (implode "[]")))
  []]; ast_Var (Short (implode "v27"))]]) (ast_Let (SOME (implode "v14"))
  (ast_App ast_Opapp [ast_Var (Short (implode "mk_eq")); ast_Con NONE
  [ast_Var (Short (implode "v31")); ast_App ast_Opapp [ast_Var (Short
  (implode "cv2term")); ast_Var (Short (implode "v15"))]]]) (ast_Con (SOME
  (Short (implode "Sequent"))) [ast_Con (SOME (Short (implode "[]"))) [];
  ast_Var (Short (implode "v14"))])))))))))])) [(ast_Pcon (SOME (Short
  (implode "Clash"))) [ast_Pvar (implode "v28")],ast_Raise (ast_Con (SOME
  (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "impossible"))]))]))))])) /\ compute_add_v = semanticPrimitives_Closure
  (merge_env ml_prog_empty_env (merge_env candle_kernelProg_env_55 (merge_env
  candle_kernelProg_env_4 (merge_env candle_kernelProg_env_3 (merge_env
  ml_hol_kernel_funsProg_env_123 (merge_env ml_hol_kernel_funsProg_env_120
  (merge_env ml_hol_kernel_funsProg_env_119 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))))))))) (implode "v16") (ast_Fun (implode
  "v17") (ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
  "check_thm")); ast_Var (Short (implode "v16"))]) (ast_Let NONE (ast_Mat
  (ast_Var (Short (implode "v17"))) [(ast_Pcon (SOME (Short (implode "Var")))
  (MAP ast_Pvar [implode "v2"; implode "v1"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Const"))) (MAP ast_Pvar [implode "v4"; implode
  "v3"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb"))) (MAP
  ast_Pvar [implode "v6"; implode "v5"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Abs"))) (MAP ast_Pvar [implode "v8"; implode
  "v7"]),ast_Con NONE [])]) (ast_If (ast_App (ast_Arith ast_Not ast_BoolT)
  [ast_App ast_Opapp [ast_Var (Short (implode "compute_init")); ast_Var
  (Short (implode "v16"))]]) (ast_Raise (ast_Con (SOME (Short (implode
  "Failure"))) [ast_Lit (ast_StrLit (implode (APPEND
  "compute_add: wrong theorems provided for initializ" "ation")))]))
  (ast_Handle (ast_Let (SOME (implode "v15")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "dest_binary")); ast_Con (SOME (Short
  (implode "Const"))) [ast_Lit (ast_StrLit (implode "+")); ast_Con (SOME
  (Short (implode "Tyapp"))) [ast_Lit (ast_StrLit (implode "fun")); ast_Con
  (SOME (Short (implode "::"))) [ast_Con (SOME (Short (implode "Tyapp")))
  [ast_Lit (ast_StrLit (implode "num")); ast_Con (SOME (Short (implode
  "[]"))) []]; ast_Con (SOME (Short (implode "::"))) [ast_Con (SOME (Short
  (implode "Tyapp"))) [ast_Lit (ast_StrLit (implode "fun")); ast_Con (SOME
  (Short (implode "::"))) [ast_Con (SOME (Short (implode "Tyapp"))) [ast_Lit
  (ast_StrLit (implode "num")); ast_Con (SOME (Short (implode "[]"))) []];
  ast_Con (SOME (Short (implode "::"))) [ast_Con (SOME (Short (implode
  "Tyapp"))) [ast_Lit (ast_StrLit (implode "num")); ast_Con (SOME (Short
  (implode "[]"))) []]; ast_Con (SOME (Short (implode "[]"))) []]]]; ast_Con
  (SOME (Short (implode "[]"))) []]]]]]; ast_Var (Short (implode "v17"))])
  (ast_Mat (ast_Var (Short (implode "v15"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v14"); ast_Pvar (implode "v13")],ast_Let (SOME (implode "v12"))
  (ast_App ast_Opapp [ast_Var (Short (implode "dest_numeral")); ast_Var
  (Short (implode "v14"))]) (ast_Let (SOME (implode "v11")) (ast_App
  ast_Opapp [ast_Var (Short (implode "dest_numeral")); ast_Var (Short
  (implode "v13"))]) (ast_Let (SOME (implode "v10")) (ast_App ast_Opapp
  [ast_Var (Short (implode "num2bit")); ast_App (ast_Arith ast_Add ast_IntT)
  [ast_Var (Short (implode "v12")); ast_Var (Short (implode "v11"))]])
  (ast_Let (SOME (implode "v9")) (ast_App ast_Opapp [ast_Var (Short (implode
  "mk_eq")); ast_Con NONE [ast_Var (Short (implode "v17")); ast_Con (SOME
  (Short (implode "Comb"))) [ast_Con (SOME (Short (implode "Const")))
  [ast_Lit (ast_StrLit (implode "NUMERAL")); ast_Con (SOME (Short (implode
  "Tyapp"))) [ast_Lit (ast_StrLit (implode "fun")); ast_Con (SOME (Short
  (implode "::"))) [ast_Con (SOME (Short (implode "Tyapp"))) [ast_Lit
  (ast_StrLit (implode "num")); ast_Con (SOME (Short (implode "[]"))) []];
  ast_Con (SOME (Short (implode "::"))) [ast_Con (SOME (Short (implode
  "Tyapp"))) [ast_Lit (ast_StrLit (implode "num")); ast_Con (SOME (Short
  (implode "[]"))) []]; ast_Con (SOME (Short (implode "[]"))) []]]]]; ast_Var
  (Short (implode "v10"))]]]) (ast_Con (SOME (Short (implode "Sequent")))
  [ast_Con (SOME (Short (implode "[]"))) []; ast_Var (Short (implode
  "v9"))])))))])) [(ast_Pvar (implode "v"),ast_Raise (ast_Con (SOME (Short
  (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "compute_add"))]))]))))) /\ Kernel_print_thm_v = semanticPrimitives_Closure
  (merge_env ml_prog_empty_env (merge_env candle_kernelProg_env_3 (merge_env
  ml_hol_kernel_funsProg_env_123 (merge_env ml_hol_kernel_funsProg_env_120
  (merge_env ml_hol_kernel_funsProg_env_119 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))))))) (implode "th") (ast_Mat (ast_Var
  (Short (implode "th"))) [(ast_Pcon (SOME (Short (implode "Sequent")))
  [ast_Pvar (implode "tms"); ast_Pvar (implode "c")],ast_Let (SOME (implode
  "ctxt")) (ast_App ast_Opapp [ast_Var (Short (implode "!")); ast_Var (Short
  (implode "the_context"))]) (ast_Let (SOME (implode "str")) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "thm_to_string"));
  ast_Var (Short (implode "ctxt"))]; ast_Var (Short (implode "th"))])
  (ast_Let (SOME (implode " v0")) (ast_App ast_Opapp [ast_Var (Long (implode
  "Word8") (Short (implode "fromInt"))); ast_Lit (ast_IntLit (&0))]) (ast_Let
  (SOME (implode "arr")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long
  (implode "Word8Array") (Short (implode "array"))); ast_Lit (ast_IntLit
  (&0))]; ast_Var (Short (implode " v0"))]) (ast_App (ast_FFI (implode
  "kernel_ffi")) [ast_Var (Short (implode "str")); ast_Var (Short (implode
  "arr"))])))))]) /\ new_specification_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_114 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))
  (implode "v28") (ast_Mat (ast_Var (Short (implode "v28"))) [(ast_Pcon (SOME
  (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v27"; implode
  "v26"]),ast_Let (SOME (implode "v25")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "map_1")); ast_Fun (implode "v7")
  (ast_Let (SOME (implode "v6")) (ast_App ast_Opapp [ast_Var (Short (implode
  "dest_eq")); ast_Var (Short (implode "v7"))]) (ast_Mat (ast_Var (Short
  (implode "v6"))) [(ast_Pcon NONE [ast_Pvar (implode "v5"); ast_Pvar
  (implode "v4")],ast_Let (SOME (implode "v3")) (ast_App ast_Opapp [ast_Var
  (Short (implode "dest_var")); ast_Var (Short (implode "v5"))]) (ast_Mat
  (ast_Var (Short (implode "v3"))) [(ast_Pcon NONE [ast_Pvar (implode "v2");
  ast_Pvar (implode "v1")],ast_If (ast_App (ast_Arith ast_Not ast_BoolT)
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "freesin_aux")); ast_Con (SOME (Short (implode "[]"))) []]; ast_Var (Short
  (implode "v4"))]]) (ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long (implode "String")
  (Short (implode "strcat"))); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Long (implode "String") (Short (implode "strcat"))); ast_Lit (ast_StrLit
  (implode "new_specification: witness for "))]; ast_Var (Short (implode
  "v2"))]]; ast_Lit (ast_StrLit (implode " not closed"))]])) (ast_If (ast_App
  (ast_Arith ast_Not ast_BoolT) [ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "subset")); ast_App ast_Opapp [ast_Var (Short
  (implode "type_vars_in_term_aux")); ast_Var (Short (implode "v4"))]];
  ast_App ast_Opapp [ast_Var (Short (implode "tyvars_aux")); ast_Var (Short
  (implode "v1"))]]]) (ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long (implode "String")
  (Short (implode "strcat"))); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Long (implode "String") (Short (implode "strcat"))); ast_Lit (ast_StrLit
  (implode "new_specification: type variables for "))]; ast_Var (Short
  (implode "v2"))]]; ast_Lit (ast_StrLit (implode
  " not contained in the type"))]])) (ast_Con NONE [ast_Con NONE [ast_Var
  (Short (implode "v2")); ast_Var (Short (implode "v1"))]; ast_Var (Short
  (implode "v4"))])))]))]))]; ast_Var (Short (implode "v27"))]) (ast_Let
  (SOME (implode "v24")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long
  (implode "List") (Short (implode "map"))); ast_Var (Short (implode
  "fst"))]; ast_Var (Short (implode "v25"))]) (ast_If (ast_App (ast_Arith
  ast_Not ast_BoolT) [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "freesin_aux")); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Long (implode "List") (Short (implode "map"))); ast_Fun (implode "v10")
  (ast_Mat (ast_Var (Short (implode "v10"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v9"); ast_Pvar (implode "v8")],ast_Con (SOME (Short (implode
  "Var"))) [ast_Var (Short (implode "v9")); ast_Var (Short (implode
  "v8"))])])]; ast_Var (Short (implode "v24"))]]; ast_Var (Short (implode
  "v26"))]]) (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit
  (ast_StrLit (implode (APPEND
  "new_specification: specification not closed by the" " definitions")))]))
  (ast_Let (SOME (implode "v23")) (ast_App ast_Opapp [ast_Var (Short (implode
  "add_constants")); ast_Var (Short (implode "v24"))]) (ast_Let (SOME
  (implode "v22")) (ast_App ast_Opapp [ast_Var (Short (implode "add_def"));
  ast_Con (SOME (Short (implode "Constspec"))) [ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Long (implode "List") (Short (implode "map"))); ast_Fun
  (implode "v16") (ast_Mat (ast_Var (Short (implode "v16"))) [(ast_Pcon NONE
  [ast_Pvar (implode "v15"); ast_Pvar (implode "v14")],ast_App ast_Opapp
  [ast_Mat (ast_Var (Short (implode "v15"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v13"); ast_Pvar (implode "v12")],ast_Fun (implode "v11") (ast_Con
  NONE [ast_Var (Short (implode "v13")); ast_Var (Short (implode "v11"))]))];
  ast_Var (Short (implode "v14"))])])]; ast_Var (Short (implode "v25"))];
  ast_Var (Short (implode "v26"))]]) (ast_Let (SOME (implode "v18")) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Long (implode "List") (Short
  (implode "map"))); ast_Fun (implode "v21") (ast_Mat (ast_Var (Short
  (implode "v21"))) [(ast_Pcon NONE [ast_Pvar (implode "v20"); ast_Pvar
  (implode "v19")],ast_Con NONE [ast_Con (SOME (Short (implode "Const")))
  [ast_Var (Short (implode "v20")); ast_Var (Short (implode "v19"))]; ast_Con
  (SOME (Short (implode "Var"))) [ast_Var (Short (implode "v20")); ast_Var
  (Short (implode "v19"))]])])]; ast_Var (Short (implode "v24"))]) (ast_Let
  (SOME (implode "v17")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Short (implode "variant")); ast_Var (Short (implode "v18"))]; ast_Var
  (Short (implode "v26"))]) (ast_Con (SOME (Short (implode "Sequent")))
  [ast_Con (SOME (Short (implode "[]"))) []; ast_Var (Short (implode
  "v17"))]))))))))]) /\ new_basic_type_definition_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_118
  (merge_env ml_hol_kernel_funsProg_env_108 (merge_env
  ml_hol_kernel_funsProg_env_105 (merge_env ml_hol_kernel_funsProg_env_104
  (merge_env ml_hol_kernel_funsProg_env_103 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))) (implode "v34") (ast_Mat (ast_Var (Short
  (implode "v34"))) [(ast_Pcon NONE [ast_Pvar (implode "v33"); ast_Pvar
  (implode "v32")],ast_Mat (ast_Var (Short (implode "v32"))) [(ast_Pcon NONE
  [ast_Pvar (implode "v31"); ast_Pvar (implode "v30")],ast_Mat (ast_Var
  (Short (implode "v30"))) [(ast_Pcon NONE [ast_Pvar (implode "v29");
  ast_Pvar (implode "v28")],ast_Let NONE (ast_App ast_Strlen [ast_Var (Short
  (implode "v33"))]) (ast_Let NONE (ast_App ast_Strlen [ast_Var (Short
  (implode "v31"))]) (ast_Let NONE (ast_App ast_Strlen [ast_Var (Short
  (implode "v29"))]) (ast_Mat (ast_Var (Short (implode "v28"))) [(ast_Pcon
  (SOME (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v27"; implode
  "v26"]),ast_Let (SOME (implode "v25")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "type_of")); ast_Var (Short (implode
  "get_type_arity"))]; ast_Var (Short (implode "v33"))]) (ast_Let (SOME
  (implode "v24")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "type_of")); ast_Var (Short (implode "get_const_type"))]; ast_Var
  (Short (implode "v31"))]) (ast_Let (SOME (implode "v23")) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "type_of")); ast_Var
  (Short (implode "get_const_type"))]; ast_Var (Short (implode "v29"))])
  (ast_If (ast_Var (Short (implode "v25"))) (ast_Raise (ast_Con (SOME (Short
  (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "new_basic_type_definition: Type already defined"))])) (ast_If (ast_Log
  Orelse (ast_Var (Short (implode "v24"))) (ast_Var (Short (implode "v23"))))
  (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit
  (implode (APPEND "new_basic_type_definition: Constant(s) already in "
  "use")))])) (ast_If (ast_App (ast_Test ast_Equal ast_StrT) [ast_Var (Short
  (implode "v31")); ast_Var (Short (implode "v29"))]) (ast_Raise (ast_Con
  (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode (APPEND
  "new_basic_type_definition: Constants must be disti" "nct")))])) (ast_If
  (ast_App (ast_Arith ast_Not ast_BoolT) [ast_App ast_Equality [ast_Var
  (Short (implode "v27")); ast_Con (SOME (Short (implode "[]"))) []]])
  (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit
  (implode "new_basic_type_definition: Assumptions in theorem"))])) (ast_Let
  (SOME (implode "v22")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "try")); ast_Var (Short (implode
  "dest_comb"))]; ast_Var (Short (implode "v26"))]; ast_Lit (ast_StrLit
  (implode "new_basic_type_definition: Not a combination"))]) (ast_Mat
  (ast_Var (Short (implode "v22"))) [(ast_Pcon NONE [ast_Pvar (implode
  "v21"); ast_Pvar (implode "v20")],ast_If (ast_App (ast_Arith ast_Not
  ast_BoolT) [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "freesin_aux")); ast_Con (SOME (Short (implode "[]"))) []]; ast_Var (Short
  (implode "v21"))]]) (ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode
  "new_basic_type_definition: Predicate is not closed"))])) (ast_Let (SOME
  (implode "v16")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long
  (implode "List") (Short (implode "map"))); ast_Fun (implode
  "v17_%%genvar%%19993_") (ast_Con (SOME (Short (implode "Tyvar"))) [ast_Var
  (Short (implode "v17_%%genvar%%19993_"))])]; ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Long (implode "List") (Short (implode "map"))); ast_Fun
  (implode "v18_%%genvar%%19994_") (ast_App ast_Implode [ast_Var (Short
  (implode "v18_%%genvar%%19994_"))])]; ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Long (implode "List") (Short (implode "sort"))); ast_Var (Short
  (implode "string_le"))]; ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Long (implode "List") (Short (implode "map"))); ast_Fun (implode
  "v19_%%genvar%%19995_") (ast_App ast_Explode [ast_Var (Short (implode
  "v19_%%genvar%%19995_"))])]; ast_App ast_Opapp [ast_Var (Short (implode
  "type_vars_in_term_aux")); ast_Var (Short (implode "v21"))]]]]]) (ast_Let
  (SOME (implode "v15")) (ast_App ast_Opapp [ast_Var (Short (implode
  "type_of_aux")); ast_Var (Short (implode "v20"))]) (ast_Let (SOME (implode
  "v14")) (ast_App ast_Opapp [ast_Var (Short (implode "add_type")); ast_Con
  NONE [ast_Var (Short (implode "v33")); ast_App ast_Opapp [ast_Var (Long
  (implode "List") (Short (implode "length"))); ast_Var (Short (implode
  "v16"))]]]) (ast_Let (SOME (implode "v13")) (ast_App ast_Opapp [ast_Var
  (Short (implode "mk_type")); ast_Con NONE [ast_Var (Short (implode "v33"));
  ast_Var (Short (implode "v16"))]]) (ast_Let (SOME (implode "v12")) (ast_App
  ast_Opapp [ast_Var (Short (implode "add_constants")); ast_Con (SOME (Short
  (implode "::"))) [ast_Con NONE [ast_Var (Short (implode "v31")); ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "mk_fun_ty"));
  ast_Var (Short (implode "v15"))]; ast_Var (Short (implode "v13"))]];
  ast_Con (SOME (Short (implode "::"))) [ast_Con NONE [ast_Var (Short
  (implode "v29")); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "mk_fun_ty")); ast_Var (Short (implode "v13"))]; ast_Var (Short
  (implode "v15"))]]; ast_Con (SOME (Short (implode "[]"))) []]]]) (ast_Let
  (SOME (implode "v11")) (ast_App ast_Opapp [ast_Var (Short (implode
  "add_def")); ast_Con (SOME (Short (implode "Typedefn"))) [ast_Var (Short
  (implode "v33")); ast_Var (Short (implode "v21")); ast_Var (Short (implode
  "v31")); ast_Var (Short (implode "v29"))]]) (ast_Let (SOME (implode "v10"))
  (ast_App ast_Opapp [ast_Var (Short (implode "mk_const")); ast_Con NONE
  [ast_Var (Short (implode "v29")); ast_Con (SOME (Short (implode "[]")))
  []]]) (ast_Let (SOME (implode "v9")) (ast_App ast_Opapp [ast_Var (Short
  (implode "mk_const")); ast_Con NONE [ast_Var (Short (implode "v31"));
  ast_Con (SOME (Short (implode "[]"))) []]]) (ast_Let (SOME (implode "v8"))
  (ast_App ast_Opapp [ast_Var (Short (implode "mk_var")); ast_Con NONE
  [ast_Lit (ast_StrLit (implode "a")); ast_Var (Short (implode "v13"))]])
  (ast_Let (SOME (implode "v7")) (ast_App ast_Opapp [ast_Var (Short (implode
  "mk_var")); ast_Con NONE [ast_Lit (ast_StrLit (implode "r")); ast_Var
  (Short (implode "v15"))]]) (ast_Let (SOME (implode "v6")) (ast_App
  ast_Opapp [ast_Var (Short (implode "mk_comb")); ast_Con NONE [ast_Var
  (Short (implode "v10")); ast_Var (Short (implode "v8"))]]) (ast_Let (SOME
  (implode "v5")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "safe_mk_eq")); ast_Con (SOME (Short (implode "Comb"))) [ast_Var
  (Short (implode "v9")); ast_Var (Short (implode "v6"))]]; ast_Var (Short
  (implode "v8"))]) (ast_Let (SOME (implode "v4")) (ast_App ast_Opapp
  [ast_Var (Short (implode "mk_comb")); ast_Con NONE [ast_Var (Short (implode
  "v9")); ast_Var (Short (implode "v7"))]]) (ast_Let (SOME (implode "v3"))
  (ast_App ast_Opapp [ast_Var (Short (implode "mk_comb")); ast_Con NONE
  [ast_Var (Short (implode "v10")); ast_Var (Short (implode "v4"))]])
  (ast_Let (SOME (implode "v2")) (ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "safe_mk_eq")); ast_Var (Short (implode "v3"))];
  ast_Var (Short (implode "v7"))]) (ast_Let (SOME (implode "v1")) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "safe_mk_eq"));
  ast_Con (SOME (Short (implode "Comb"))) [ast_Var (Short (implode "v21"));
  ast_Var (Short (implode "v7"))]]; ast_Var (Short (implode "v2"))]) (ast_Con
  NONE [ast_Con (SOME (Short (implode "Sequent"))) [ast_Con (SOME (Short
  (implode "[]"))) []; ast_Var (Short (implode "v5"))]; ast_Con (SOME (Short
  (implode "Sequent"))) [ast_Con (SOME (Short (implode "[]"))) []; ast_Var
  (Short (implode "v1"))]]))))))))))))))))))])))))))))]))))])])])
  /\ new_basic_definition_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_115 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))) (implode
  "v10") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v10"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Let (SOME
  (implode "v9")) (ast_App ast_Opapp [ast_Var (Short (implode "ASSUME"));
  ast_Var (Short (implode "v10"))]) (ast_App ast_Opapp [ast_Var (Short
  (implode "new_specification")); ast_Var (Short (implode "v9"))])))
  /\ new_axiom_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_101 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
  (implode "v14") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v14")))
  [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2";
  implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  (MAP ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Let (SOME
  (implode "v13")) (ast_App ast_Opapp [ast_Var (Short (implode
  "type_of_aux")); ast_Var (Short (implode "v14"))]) (ast_If (ast_App
  ast_Equality [ast_Var (Short (implode "v13")); ast_Var (Short (implode
  "bool_ty"))]) (ast_Let (SOME (implode "v12")) (ast_Con (SOME (Short
  (implode "Sequent"))) [ast_Con (SOME (Short (implode "[]"))) []; ast_Var
  (Short (implode "v14"))]) (ast_Let (SOME (implode "v11")) (ast_App
  ast_Opderef [ast_Var (Short (implode "the_axioms"))]) (ast_Let (SOME
  (implode "v10")) (ast_App ast_Opassign [ast_Var (Short (implode
  "the_axioms")); ast_Con (SOME (Short (implode "::"))) [ast_Var (Short
  (implode "v12")); ast_Var (Short (implode "v11"))]]) (ast_Let (SOME
  (implode "v9")) (ast_App ast_Opapp [ast_Var (Short (implode "add_def"));
  ast_Con (SOME (Short (implode "Newaxiom"))) [ast_Var (Short (implode
  "v14"))]]) (ast_Var (Short (implode "v12"))))))) (ast_Raise (ast_Con (SOME
  (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "new_axiom: Not a proposition"))]))))) /\ axioms_v =
  semanticPrimitives_Closure (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_120 (merge_env ml_hol_kernel_funsProg_env_119
  (merge_env ml_hol_kernel_funsProg_env_108 (merge_env
  ml_hol_kernel_funsProg_env_105 (merge_env ml_hol_kernel_funsProg_env_104
  (merge_env ml_hol_kernel_funsProg_env_103 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))))) (implode "v1") (ast_Mat (ast_Var (Short
  (implode "v1"))) [(ast_Pcon NONE [],ast_App ast_Opderef [ast_Var (Short
  (implode "the_axioms"))])]) /\ inst_1_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_117 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))
  (implode "v5") (ast_Fun (implode "v6") (ast_Mat (ast_Var (Short (implode
  "v6"))) [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP ast_Pvar
  [implode "v4"; implode "v3"]),ast_Let NONE (ast_App ast_Opapp [ast_Var
  (Short (implode "check_tm_tm")); ast_Var (Short (implode "v5"))]) (ast_Let
  (SOME (implode "v2")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "image")); ast_App ast_Opapp [ast_Var (Short (implode "vsubst"));
  ast_Var (Short (implode "v5"))]]; ast_Var (Short (implode "v4"))]) (ast_Let
  (SOME (implode "v1")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "vsubst")); ast_Var (Short (implode "v5"))]; ast_Var (Short
  (implode "v3"))]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_Var
  (Short (implode "v2")); ast_Var (Short (implode "v1"))]))))]))
  /\ inst_type_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_116 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))) (implode
  "v5") (ast_Fun (implode "v6") (ast_Mat (ast_Var (Short (implode "v6")))
  [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v4";
  implode "v3"]),ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
  "check_ty_ty")); ast_Var (Short (implode "v5"))]) (ast_Let (SOME (implode
  "v2")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "image")); ast_App ast_Opapp [ast_Var (Short (implode "inst")); ast_Var
  (Short (implode "v5"))]]; ast_Var (Short (implode "v4"))]) (ast_Let (SOME
  (implode "v1")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "inst")); ast_Var (Short (implode "v5"))]; ast_Var (Short (implode
  "v3"))]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_Var (Short
  (implode "v2")); ast_Var (Short (implode "v1"))]))))]))
  /\ deduct_antisym_rule_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_113 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))) (implode
  "v9") (ast_Fun (implode "v8") (ast_Mat (ast_Var (Short (implode "v9")))
  [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v7";
  implode "v6"]),ast_Mat (ast_Var (Short (implode "v8"))) [(ast_Pcon (SOME
  (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v5"; implode
  "v4"]),ast_Let (SOME (implode "v3")) (ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "term_remove")); ast_Var (Short (implode "v4"))];
  ast_Var (Short (implode "v7"))]) (ast_Let (SOME (implode "v2")) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "term_remove"));
  ast_Var (Short (implode "v6"))]; ast_Var (Short (implode "v5"))]) (ast_Let
  (SOME (implode "v1")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "safe_mk_eq")); ast_Var (Short (implode "v6"))]; ast_Var (Short
  (implode "v4"))]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "term_union"));
  ast_Var (Short (implode "v3"))]; ast_Var (Short (implode "v2"))]; ast_Var
  (Short (implode "v1"))]))))])])) /\ eq_mp_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_99 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))) (implode "v24") (ast_Fun (implode "v23")
  (ast_Mat (ast_Var (Short (implode "v24"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) (MAP ast_Pvar [implode "v22"; implode "v21"]),ast_Mat (ast_Var
  (Short (implode "v23"))) [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP
  ast_Pvar [implode "v20"; implode "v19"]),ast_Mat (ast_Var (Short (implode
  "v21"))) [(ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pcon (SOME (Short
  (implode "Comb"))) [ast_Pcon (SOME (Short (implode "Const"))) [ast_Plit
  (ast_StrLit (implode "=")); ast_Pvar (implode "v14")]; ast_Pvar (implode
  "v12")]; ast_Pvar (implode "v11")],ast_If (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "aconv")); ast_Var (Short (implode
  "v12"))]; ast_Var (Short (implode "v19"))]) (ast_Con (SOME (Short (implode
  "Sequent"))) [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "term_union")); ast_Var (Short (implode "v22"))]; ast_Var (Short (implode
  "v20"))]; ast_Var (Short (implode "v11"))]) (ast_Raise (ast_Con (SOME
  (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode "EQ_MP"))])));
  (ast_Pvar (implode "v18"),ast_Raise (ast_Con (SOME (Short (implode
  "Failure"))) [ast_Lit (ast_StrLit (implode "EQ_MP"))]))])])])) /\ assume_v
  = semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_100
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))) (implode "v10")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v10"))) [(ast_Pcon (SOME
  (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Let (SOME
  (implode "v9")) (ast_App ast_Opapp [ast_Var (Short (implode
  "type_of_aux")); ast_Var (Short (implode "v10"))]) (ast_If (ast_App
  ast_Equality [ast_Var (Short (implode "v9")); ast_Var (Short (implode
  "bool_ty"))]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_Con (SOME
  (Short (implode "::"))) [ast_Var (Short (implode "v10")); ast_Con (SOME
  (Short (implode "[]"))) []]; ast_Var (Short (implode "v10"))]) (ast_Raise
  (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "ASSUME: not a proposition"))]))))) /\ beta_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_112 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))
  (implode "v28") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v28")))
  [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2";
  implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  (MAP ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v28"))) [(ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v23");
  ast_Pvar (implode "v21")]; ast_Pvar (implode "v20")],ast_If (ast_App
  ast_Equality [ast_Var (Short (implode "v20")); ast_Var (Short (implode
  "v23"))]) (ast_Let (SOME (implode "v19")) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "safe_mk_eq")); ast_Var (Short (implode
  "v28"))]; ast_Var (Short (implode "v21"))]) (ast_Con (SOME (Short (implode
  "Sequent"))) [ast_Con (SOME (Short (implode "[]"))) []; ast_Var (Short
  (implode "v19"))])) (ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "BETA: not a trivial beta-redex"))])));
  (ast_Pvar (implode "v27"),ast_Raise (ast_Con (SOME (Short (implode
  "Failure"))) [ast_Lit (ast_StrLit (implode
  "BETA: not a trivial beta-redex"))]))])) /\ abs_1_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_111
  (merge_env ml_hol_kernel_funsProg_env_108 (merge_env
  ml_hol_kernel_funsProg_env_105 (merge_env ml_hol_kernel_funsProg_env_104
  (merge_env ml_hol_kernel_funsProg_env_103 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))) (implode "v48") (ast_Fun (implode "v49")
  (ast_Mat (ast_Var (Short (implode "v49"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) (MAP ast_Pvar [implode "v47"; implode "v46"]),ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v48"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) (MAP ast_Pvar [implode "v2"; implode "v1"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Const"))) (MAP ast_Pvar [implode "v4";
  implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  (MAP ast_Pvar [implode "v6"; implode "v5"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Abs"))) (MAP ast_Pvar [implode "v8"; implode
  "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Con NONE [ast_Var (Short (implode
  "v48")); ast_Var (Short (implode "v46"))]) [(ast_Pcon NONE [ast_Pcon (SOME
  (Short (implode "Var"))) [ast_Pvar (implode "v35"); ast_Pvar (implode
  "v33")]; ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pcon (SOME (Short
  (implode "Comb"))) [ast_Pcon (SOME (Short (implode "Const"))) [ast_Plit
  (ast_StrLit (implode "=")); ast_Pvar (implode "v31")]; ast_Pvar (implode
  "v29")]; ast_Pvar (implode "v28")]],ast_If (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Long (implode "List") (Short (implode "exists")));
  ast_App ast_Opapp [ast_Var (Short (implode "vfree_in_aux")); ast_Var (Short
  (implode "v48"))]]; ast_Var (Short (implode "v47"))]) (ast_Raise (ast_Con
  (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "ABS: variable is free in assumptions"))])) (ast_Let (SOME (implode "v27"))
  (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "safe_mk_eq")); ast_Con (SOME (Short (implode "Abs"))) [ast_Var (Short
  (implode "v48")); ast_Var (Short (implode "v29"))]]; ast_Con (SOME (Short
  (implode "Abs"))) [ast_Var (Short (implode "v48")); ast_Var (Short (implode
  "v28"))]]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_Var (Short
  (implode "v47")); ast_Var (Short (implode "v27"))]))); (ast_Pcon NONE
  [ast_Pvar (implode "v44"); ast_Pvar (implode "v43")],ast_Raise (ast_Con
  (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "ABS: not an equation"))]))]))])) /\ mk_comb_1_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_110
  (merge_env ml_hol_kernel_funsProg_env_108 (merge_env
  ml_hol_kernel_funsProg_env_105 (merge_env ml_hol_kernel_funsProg_env_104
  (merge_env ml_hol_kernel_funsProg_env_103 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))) (implode "v7") (ast_Mat (ast_Var (Short
  (implode "v7"))) [(ast_Pcon NONE [ast_Pvar (implode "v6"); ast_Pvar
  (implode "v5")],ast_Mat (ast_Var (Short (implode "v6"))) [(ast_Pcon (SOME
  (Short (implode "Sequent"))) (MAP ast_Pvar [implode "v4"; implode
  "v3"]),ast_Mat (ast_Var (Short (implode "v5"))) [(ast_Pcon (SOME (Short
  (implode "Sequent"))) (MAP ast_Pvar [implode "v2"; implode "v1"]),ast_Raise
  (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "MK_COMB: not both equations"))]))])])]) /\ trans_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_109
  (merge_env ml_hol_kernel_funsProg_env_108 (merge_env
  ml_hol_kernel_funsProg_env_105 (merge_env ml_hol_kernel_funsProg_env_104
  (merge_env ml_hol_kernel_funsProg_env_103 (merge_env
  ml_hol_kernel_funsProg_env_98 (merge_env ml_hol_kernel_funsProg_env_96
  (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))))))))) (implode "v48") (ast_Fun (implode "v47")
  (ast_Mat (ast_Var (Short (implode "v48"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) (MAP ast_Pvar [implode "v46"; implode "v45"]),ast_Mat (ast_Var
  (Short (implode "v47"))) [(ast_Pcon (SOME (Short (implode "Sequent"))) (MAP
  ast_Pvar [implode "v44"; implode "v43"]),ast_Mat (ast_Con NONE [ast_Var
  (Short (implode "v45")); ast_Var (Short (implode "v43"))]) [(ast_Pcon NONE
  [ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pvar (implode "v38");
  ast_Pvar (implode "v36")]; ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pcon (SOME (Short (implode
  "Const"))) [ast_Plit (ast_StrLit (implode "=")); ast_Pvar (implode "v34")];
  ast_Pvar (implode "v32")]; ast_Pvar (implode "v31")]],ast_Mat (ast_Var
  (Short (implode "v38"))) [(ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pcon (SOME (Short (implode "Const"))) [ast_Plit (ast_StrLit (implode
  "=")); ast_Pvar (implode "v26")]; ast_Pvar (implode "v25")],ast_If (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "aconv")); ast_Var
  (Short (implode "v36"))]; ast_Var (Short (implode "v32"))]) (ast_Con (SOME
  (Short (implode "Sequent"))) [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Short (implode "term_union")); ast_Var (Short (implode "v46"))]; ast_Var
  (Short (implode "v44"))]; ast_Con (SOME (Short (implode "Comb"))) [ast_Var
  (Short (implode "v38")); ast_Var (Short (implode "v31"))]]) (ast_Raise
  (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "TRANS"))]))); (ast_Pvar (implode "v30"),ast_Raise (ast_Con (SOME (Short
  (implode "Failure"))) [ast_Lit (ast_StrLit (implode "TRANS"))]))]);
  (ast_Pvar (implode "v42"),ast_Raise (ast_Con (SOME (Short (implode
  "Failure"))) [ast_Lit (ast_StrLit (implode "TRANS"))]))])])])) /\ refl_v =
  semanticPrimitives_Closure (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))
  (implode "v10") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v10")))
  [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2";
  implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  (MAP ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Let (SOME
  (implode "v9")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "safe_mk_eq")); ast_Var (Short (implode "v10"))]; ast_Var (Short
  (implode "v10"))]) (ast_Con (SOME (Short (implode "Sequent"))) [ast_Con
  (SOME (Short (implode "[]"))) []; ast_Var (Short (implode "v9"))])))
  /\ concl_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_56 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (implode "v3") (ast_Mat
  (ast_Var (Short (implode "v3"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Var
  (Short (implode "v1")))]) /\ hyp_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_55 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (implode "v3") (ast_Mat
  (ast_Var (Short (implode "v3"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Var
  (Short (implode "v2")))]) /\ dest_thm_v = semanticPrimitives_Closure
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))) (implode "v3") (ast_Mat
  (ast_Var (Short (implode "v3"))) [(ast_Pcon (SOME (Short (implode
  "Sequent"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con
  NONE [ast_Var (Short (implode "v2")); ast_Var (Short (implode "v1"))])])
  /\ dest_eq_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_77 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode
  "v27") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v27"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v27"))) [(ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pcon (SOME (Short (implode
  "Const"))) [ast_Plit (ast_StrLit (implode "=")); ast_Pvar (implode "v22")];
  ast_Pvar (implode "v20")]; ast_Pvar (implode "v19")],ast_Con NONE [ast_Var
  (Short (implode "v20")); ast_Var (Short (implode "v19"))]); (ast_Pvar
  (implode "v26"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "dest_eq"))]))])) /\ rator_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_75
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode "v21")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon (SOME
  (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v16"); ast_Pvar (implode "v15")],ast_Var (Short
  (implode "v16"))); (ast_Pvar (implode "v20"),ast_Raise (ast_Con (SOME
  (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "rator: Not a combination"))]))])) /\ rand_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_76 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))) (implode "v21") (ast_Let NONE (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Var"))) (MAP
  ast_Pvar [implode "v2"; implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Const"))) (MAP ast_Pvar [implode "v4"; implode
  "v3"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb"))) (MAP
  ast_Pvar [implode "v6"; implode "v5"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Abs"))) (MAP ast_Pvar [implode "v8"; implode
  "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var (Short (implode "v21")))
  [(ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pvar (implode "v16");
  ast_Pvar (implode "v15")],ast_Var (Short (implode "v15"))); (ast_Pvar
  (implode "v20"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "rand: Not a combination"))]))])) /\ inst_v =
  semanticPrimitives_Closure (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))) (implode "v9")
  (ast_Fun (implode "v10") (ast_Let NONE (ast_App ast_Opapp [ast_Var (Short
  (implode "check_ty_ty")); ast_Var (Short (implode "v9"))]) (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v10"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) (MAP ast_Pvar [implode "v2"; implode "v1"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Const"))) (MAP ast_Pvar [implode "v4";
  implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  (MAP ast_Pvar [implode "v6"; implode "v5"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Abs"))) (MAP ast_Pvar [implode "v8"; implode
  "v7"]),ast_Con NONE [])]) (ast_If (ast_App ast_Equality [ast_Var (Short
  (implode "v9")); ast_Con (SOME (Short (implode "[]"))) []]) (ast_Var (Short
  (implode "v10"))) (ast_App ast_Opapp [ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "inst_aux")); ast_Con (SOME (Short (implode
  "[]"))) []]; ast_Var (Short (implode "v9"))]; ast_Var (Short (implode
  "v10"))]))))) /\ vsubst_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_102 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
  (implode "v15") (ast_Fun (implode "v16") (ast_Let NONE (ast_App ast_Opapp
  [ast_Var (Short (implode "check_tm_tm")); ast_Var (Short (implode "v15"))])
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v16"))) [(ast_Pcon (SOME
  (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_If (ast_App
  ast_Equality [ast_Var (Short (implode "v15")); ast_Con (SOME (Short
  (implode "[]"))) []]) (ast_Var (Short (implode "v16"))) (ast_Let (SOME
  (implode "v14")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short
  (implode "forall")); ast_Fun (implode "v13") (ast_Mat (ast_Var (Short
  (implode "v13"))) [(ast_Pcon NONE [ast_Pvar (implode "v12"); ast_Pvar
  (implode "v11")],ast_Let (SOME (implode "v10")) (ast_App ast_Opapp [ast_Var
  (Short (implode "type_of_aux")); ast_Var (Short (implode "v12"))]) (ast_Let
  (SOME (implode "v9")) (ast_App ast_Opapp [ast_Var (Short (implode
  "dest_var")); ast_Var (Short (implode "v11"))]) (ast_App ast_Equality
  [ast_Var (Short (implode "v10")); ast_App ast_Opapp [ast_Var (Short
  (implode "snd")); ast_Var (Short (implode "v9"))]])))])]; ast_Var (Short
  (implode "v15"))]) (ast_If (ast_Var (Short (implode "v14"))) (ast_App
  ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode "variant")); ast_Var
  (Short (implode "v15"))]; ast_Var (Short (implode "v16"))]) (ast_Raise
  (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "vsubst: Bad substitution list"))])))))))) /\ call_variant_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_52
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v10")
  (ast_Fun (implode "v9") (ast_Let NONE (ast_App ast_Opapp [ast_Var (Short
  (implode "check_tm")); ast_Var (Short (implode "v10"))]) (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v9"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar (implode "v4");
  ast_Pvar (implode "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Comb"))) [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8");
  ast_Pvar (implode "v7")],ast_Con NONE [])]) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "variant_aux")); ast_Var (Short (implode
  "v10"))]; ast_Var (Short (implode "v9"))])))) /\ call_type_vars_in_term_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_51
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v9")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v9"))) [(ast_Pcon (SOME
  (Short (implode "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode
  "v1")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const")))
  [ast_Pvar (implode "v4"); ast_Pvar (implode "v3")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pvar (implode "v6");
  ast_Pvar (implode "v5")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Abs"))) [ast_Pvar (implode "v8"); ast_Pvar (implode "v7")],ast_Con NONE
  [])]) (ast_App ast_Opapp [ast_Var (Short (implode
  "type_vars_in_term_aux")); ast_Var (Short (implode "v9"))]))
  /\ call_vfree_in_v = semanticPrimitives_Closure (merge_env
  ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v18")
  (ast_Fun (implode "v17") (ast_Let NONE (ast_Mat (ast_Var (Short (implode
  "v18"))) [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar (implode
  "v2"); ast_Pvar (implode "v1")],ast_Con NONE []); (ast_Pcon (SOME (Short
  (implode "Const"))) [ast_Pvar (implode "v4"); ast_Pvar (implode
  "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8"); ast_Pvar
  (implode "v7")],ast_Con NONE [])]) (ast_Let NONE (ast_Mat (ast_Var (Short
  (implode "v17"))) [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar
  (implode "v10"); ast_Pvar (implode "v9")],ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Const"))) [ast_Pvar (implode "v12"); ast_Pvar (implode
  "v11")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v14"); ast_Pvar (implode "v13")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v16");
  ast_Pvar (implode "v15")],ast_Con NONE [])]) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "vfree_in_aux")); ast_Var (Short
  (implode "v18"))]; ast_Var (Short (implode "v17"))])))) /\ call_freesin_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_47
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v10")
  (ast_Fun (implode "v9") (ast_Let NONE (ast_App ast_Opapp [ast_Var (Short
  (implode "check_tm")); ast_Var (Short (implode "v10"))]) (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v9"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar (implode "v4");
  ast_Pvar (implode "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Comb"))) [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8");
  ast_Pvar (implode "v7")],ast_Con NONE [])]) (ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "freesin_aux")); ast_Var (Short (implode
  "v10"))]; ast_Var (Short (implode "v9"))])))) /\ freesl_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_49
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v1")
  (ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode "check_tm"));
  ast_Var (Short (implode "v1"))]) (ast_App ast_Opapp [ast_App ast_Opapp
  [ast_App ast_Opapp [ast_Var (Short (implode "itlist")); ast_App ast_Opapp
  [ast_App ast_Opapp [ast_Var (Short (implode "o")); ast_Var (Short (implode
  "union_1"))]; ast_Var (Short (implode "frees_aux"))]]; ast_Var (Short
  (implode "v1"))]; ast_Con (SOME (Short (implode "[]"))) []]))
  /\ call_frees_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_48 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))) (implode "v9") (ast_Let NONE (ast_Mat (ast_Var (Short
  (implode "v9"))) [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar
  (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Const"))) [ast_Pvar (implode "v4"); ast_Pvar (implode
  "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8"); ast_Pvar
  (implode "v7")],ast_Con NONE [])]) (ast_App ast_Opapp [ast_Var (Short
  (implode "frees_aux")); ast_Var (Short (implode "v9"))])) /\ dest_abs_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_74
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode "v21")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon (SOME
  (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Abs")))
  [ast_Pvar (implode "v16"); ast_Pvar (implode "v15")],ast_Con NONE [ast_Var
  (Short (implode "v16")); ast_Var (Short (implode "v15"))]); (ast_Pvar
  (implode "v20"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "dest_abs: not an abstraction"))]))]))
  /\ dest_comb_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_73 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode
  "v21") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v16"); ast_Pvar (implode "v15")],ast_Con NONE [ast_Var
  (Short (implode "v16")); ast_Var (Short (implode "v15"))]); (ast_Pvar
  (implode "v20"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "dest_comb: not a combination"))]))]))
  /\ dest_const_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_72 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode
  "v21") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Const")))
  [ast_Pvar (implode "v16"); ast_Pvar (implode "v15")],ast_Con NONE [ast_Var
  (Short (implode "v16")); ast_Var (Short (implode "v15"))]); (ast_Pvar
  (implode "v20"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "dest_const: not a constant"))]))]))
  /\ dest_var_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_71 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode
  "v21") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Mat (ast_Var
  (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Var")))
  [ast_Pvar (implode "v16"); ast_Pvar (implode "v15")],ast_Con NONE [ast_Var
  (Short (implode "v16")); ast_Var (Short (implode "v15"))]); (ast_Pvar
  (implode "v20"),ast_Raise (ast_Con (SOME (Short (implode "Failure")))
  [ast_Lit (ast_StrLit (implode "dest_var: not a variable"))]))]))
  /\ mk_comb_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_90 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))) (implode "v33") (ast_Mat (ast_Var (Short (implode
  "v33"))) [(ast_Pcon NONE [ast_Pvar (implode "v32"); ast_Pvar (implode
  "v31")],ast_Let NONE (ast_Mat (ast_Var (Short (implode "v32"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v31"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) (MAP ast_Pvar [implode "v10"; implode "v9"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Const"))) (MAP ast_Pvar [implode "v12";
  implode "v11"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  (MAP ast_Pvar [implode "v14"; implode "v13"]),ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Abs"))) (MAP ast_Pvar [implode "v16"; implode
  "v15"]),ast_Con NONE [])]) (ast_Let (SOME (implode "v30")) (ast_App
  ast_Opapp [ast_Var (Short (implode "type_of_aux")); ast_Var (Short (implode
  "v32"))]) (ast_Let (SOME (implode "v29")) (ast_App ast_Opapp [ast_Var
  (Short (implode "type_of_aux")); ast_Var (Short (implode "v31"))]) (ast_Mat
  (ast_Var (Short (implode "v30"))) [(ast_Pcon (SOME (Short (implode
  "Tyapp"))) [ast_Plit (ast_StrLit (implode "fun")); ast_Pcon (SOME (Short
  (implode "::"))) [ast_Pvar (implode "v24"); ast_Pcon (SOME (Short (implode
  "::"))) [ast_Pvar (implode "v23"); ast_Pcon (SOME (Short (implode "[]")))
  []]]],ast_If (ast_App ast_Equality [ast_Var (Short (implode "v29"));
  ast_Var (Short (implode "v24"))]) (ast_Con (SOME (Short (implode "Comb")))
  [ast_Var (Short (implode "v32")); ast_Var (Short (implode "v31"))])
  (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit
  (implode "mk_comb: types do not agree"))]))); (ast_Pvar (implode
  "v28"),ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit
  (ast_StrLit (implode "mk_comb: types do not agree"))]))])))))]) /\ mk_abs_v
  = semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_78
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode "v31")
  (ast_Mat (ast_Var (Short (implode "v31"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v30"); ast_Pvar (implode "v29")],ast_Let NONE (ast_Mat (ast_Var
  (Short (implode "v30"))) [(ast_Pcon (SOME (Short (implode "Var"))) (MAP
  ast_Pvar [implode "v2"; implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Const"))) (MAP ast_Pvar [implode "v4"; implode
  "v3"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb"))) (MAP
  ast_Pvar [implode "v6"; implode "v5"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Abs"))) (MAP ast_Pvar [implode "v8"; implode
  "v7"]),ast_Con NONE [])]) (ast_Let NONE (ast_Mat (ast_Var (Short (implode
  "v29"))) [(ast_Pcon (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode
  "v10"; implode "v9"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Const"))) (MAP ast_Pvar [implode "v12"; implode "v11"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Comb"))) (MAP ast_Pvar [implode "v14";
  implode "v13"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs")))
  (MAP ast_Pvar [implode "v16"; implode "v15"]),ast_Con NONE [])]) (ast_Mat
  (ast_Var (Short (implode "v30"))) [(ast_Pcon (SOME (Short (implode "Var")))
  [ast_Pvar (implode "v24"); ast_Pvar (implode "v23")],ast_Con (SOME (Short
  (implode "Abs"))) [ast_Var (Short (implode "v30")); ast_Var (Short (implode
  "v29"))]); (ast_Pvar (implode "v28"),ast_Raise (ast_Con (SOME (Short
  (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "mk_abs: not a variable"))]))])))]) /\ mk_const_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_91
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))) (implode
  "v4") (ast_Mat (ast_Var (Short (implode "v4"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v3"); ast_Pvar (implode "v2")],ast_Let NONE (ast_App ast_Strlen
  [ast_Var (Short (implode "v3"))]) (ast_Let NONE (ast_App ast_Opapp [ast_Var
  (Short (implode "check_ty_ty")); ast_Var (Short (implode "v2"))]) (ast_Let
  (SOME (implode "v1")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "try")); ast_Var (Short (implode
  "get_const_type"))]; ast_Var (Short (implode "v3"))]; ast_Lit (ast_StrLit
  (implode "mk_const: not a constant name"))]) (ast_Con (SOME (Short (implode
  "Const"))) [ast_Var (Short (implode "v3")); ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "type_subst_aux")); ast_Var (Short
  (implode "v2"))]; ast_Var (Short (implode "v1"))]]))))]) /\ mk_var_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_38
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))) (implode "v6") (ast_Mat
  (ast_Var (Short (implode "v6"))) [(ast_Pcon NONE [ast_Pvar (implode "v5");
  ast_Pvar (implode "v4")],ast_Let NONE (ast_App ast_Strlen [ast_Var (Short
  (implode "v5"))]) (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v4")))
  [(ast_Pcon (SOME (Short (implode "Tyvar"))) [ast_Pvar (implode
  "v1")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Tyapp")))
  [ast_Pvar (implode "v3"); ast_Pvar (implode "v2")],ast_Con NONE [])])
  (ast_Con (SOME (Short (implode "Var"))) [ast_Var (Short (implode "v5"));
  ast_Var (Short (implode "v4"))])))]) /\ is_comb_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_37
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))) (implode "v21") (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar (implode "v4");
  ast_Pvar (implode "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Comb"))) [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8");
  ast_Pvar (implode "v7")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short
  (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pvar
  (implode "v16"); ast_Pvar (implode "v15")],ast_App (ast_Test (ast_Compare
  ast_Leq) ast_IntT) [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]);
  (ast_Pvar (implode "v20"),ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT)
  [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])])) /\ is_abs_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_36
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))) (implode "v21") (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar (implode "v4");
  ast_Pvar (implode "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Comb"))) [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8");
  ast_Pvar (implode "v7")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short
  (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar
  (implode "v16"); ast_Pvar (implode "v15")],ast_App (ast_Test (ast_Compare
  ast_Leq) ast_IntT) [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]);
  (ast_Pvar (implode "v20"),ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT)
  [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])])) /\ is_const_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_35
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))) (implode "v21") (ast_Let NONE
  (ast_Mat (ast_Var (Short (implode "v21"))) [(ast_Pcon (SOME (Short (implode
  "Var"))) [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar (implode "v4");
  ast_Pvar (implode "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Comb"))) [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE
  []); (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8");
  ast_Pvar (implode "v7")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short
  (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar
  (implode "v16"); ast_Pvar (implode "v15")],ast_App (ast_Test (ast_Compare
  ast_Leq) ast_IntT) [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]);
  (ast_Pvar (implode "v20"),ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT)
  [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])])) /\ is_var_v =
  semanticPrimitives_Closure (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))) (implode "v21") (ast_Let NONE (ast_Mat (ast_Var (Short
  (implode "v21"))) [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar
  (implode "v2"); ast_Pvar (implode "v1")],ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Const"))) [ast_Pvar (implode "v4"); ast_Pvar (implode
  "v3")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Comb")))
  [ast_Pvar (implode "v6"); ast_Pvar (implode "v5")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar (implode "v8"); ast_Pvar
  (implode "v7")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short (implode
  "v21"))) [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar (implode
  "v16"); ast_Pvar (implode "v15")],ast_App (ast_Test (ast_Compare ast_Leq)
  ast_IntT) [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]);
  (ast_Pvar (implode "v20"),ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT)
  [ast_Lit (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])]))
  /\ call_type_of_v = semanticPrimitives_Closure (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))) (implode
  "v9") (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v9"))) [(ast_Pcon
  (SOME (Short (implode "Var"))) (MAP ast_Pvar [implode "v2"; implode
  "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Const"))) (MAP
  ast_Pvar [implode "v4"; implode "v3"]),ast_Con NONE []); (ast_Pcon (SOME
  (Short (implode "Comb"))) (MAP ast_Pvar [implode "v6"; implode
  "v5"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Abs"))) (MAP
  ast_Pvar [implode "v8"; implode "v7"]),ast_Con NONE [])]) (ast_App
  ast_Opapp [ast_Var (Short (implode "type_of_aux")); ast_Var (Short (implode
  "v9"))])) /\ new_constant_v = semanticPrimitives_Closure (merge_env
  ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_95 (merge_env
  ml_hol_kernel_funsProg_env_92 (merge_env ml_hol_kernel_funsProg_env_88
  (merge_env ml_hol_kernel_funsProg_env_81 (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))))))) (implode "v7") (ast_Mat (ast_Var (Short (implode
  "v7"))) [(ast_Pcon NONE [ast_Pvar (implode "v6"); ast_Pvar (implode
  "v5")],ast_Let NONE (ast_App ast_Strlen [ast_Var (Short (implode "v6"))])
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v5"))) [(ast_Pcon (SOME
  (Short (implode "Tyvar"))) (MAP ast_Pvar [implode "v1"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Tyapp"))) (MAP ast_Pvar [implode "v3";
  implode "v2"]),ast_Con NONE [])]) (ast_Let (SOME (implode "v4")) (ast_App
  ast_Opapp [ast_Var (Short (implode "add_constants")); ast_Con (SOME (Short
  (implode "::"))) [ast_Con NONE [ast_Var (Short (implode "v6")); ast_Var
  (Short (implode "v5"))]; ast_Con (SOME (Short (implode "[]"))) []]])
  (ast_App ast_Opapp [ast_Var (Short (implode "add_def")); ast_Con (SOME
  (Short (implode "Newconst"))) [ast_Var (Short (implode "v6")); ast_Var
  (Short (implode "v5"))]]))))]) /\ get_const_type_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_89
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))) (implode
  "v2") (ast_Let NONE (ast_App ast_Strlen [ast_Var (Short (implode "v2"))])
  (ast_Let (SOME (implode "v1")) (ast_App ast_Opderef [ast_Var (Short
  (implode "the_term_constants"))]) (ast_App ast_Opapp [ast_App ast_Opapp
  [ast_Var (Short (implode "assoc")); ast_Var (Short (implode "v2"))];
  ast_Var (Short (implode "v1"))]))) /\ constants_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_122
  (merge_env ml_hol_kernel_funsProg_env_120 (merge_env
  ml_hol_kernel_funsProg_env_119 (merge_env ml_hol_kernel_funsProg_env_108
  (merge_env ml_hol_kernel_funsProg_env_105 (merge_env
  ml_hol_kernel_funsProg_env_104 (merge_env ml_hol_kernel_funsProg_env_103
  (merge_env ml_hol_kernel_funsProg_env_98 (merge_env
  ml_hol_kernel_funsProg_env_96 (merge_env ml_hol_kernel_funsProg_env_95
  (merge_env ml_hol_kernel_funsProg_env_92 (merge_env
  ml_hol_kernel_funsProg_env_88 (merge_env ml_hol_kernel_funsProg_env_81
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))))))))))))))) (implode
  "v1") (ast_Mat (ast_Var (Short (implode "v1"))) [(ast_Pcon NONE [],ast_App
  ast_Opderef [ast_Var (Short (implode "the_term_constants"))])])
  /\ call_type_subst_v = semanticPrimitives_Closure (merge_env
  ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))) (implode "v4") (ast_Fun (implode "v5") (ast_Let NONE
  (ast_App ast_Opapp [ast_Var (Short (implode "check_ty_ty")); ast_Var (Short
  (implode "v4"))]) (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v5")))
  [(ast_Pcon (SOME (Short (implode "Tyvar"))) [ast_Pvar (implode
  "v1")],ast_Con NONE []); (ast_Pcon (SOME (Short (implode "Tyapp")))
  [ast_Pvar (implode "v3"); ast_Pvar (implode "v2")],ast_Con NONE [])])
  (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short (implode
  "type_subst_aux")); ast_Var (Short (implode "v4"))]; ast_Var (Short
  (implode "v5"))])))) /\ call_tyvars_v = semanticPrimitives_Closure
  (merge_env ml_hol_kernel_funsProg_env_50 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))) (implode "v4") (ast_Let
  NONE (ast_Mat (ast_Var (Short (implode "v4"))) [(ast_Pcon (SOME (Short
  (implode "Tyvar"))) [ast_Pvar (implode "v1")],ast_Con NONE []); (ast_Pcon
  (SOME (Short (implode "Tyapp"))) [ast_Pvar (implode "v3"); ast_Pvar
  (implode "v2")],ast_Con NONE [])]) (ast_App ast_Opapp [ast_Var (Short
  (implode "tyvars_aux")); ast_Var (Short (implode "v4"))])) /\ is_vartype_v
  = semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_27
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))) (implode "v7")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v7"))) [(ast_Pcon (SOME
  (Short (implode "Tyvar"))) [ast_Pvar (implode "v1")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Tyapp"))) [ast_Pvar (implode "v3");
  ast_Pvar (implode "v2")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short
  (implode "v7"))) [(ast_Pcon (SOME (Short (implode "Tyvar"))) [ast_Pvar
  (implode "v4")],ast_App (ast_Test (ast_Compare ast_Leq) ast_IntT) [ast_Lit
  (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]); (ast_Pcon (SOME (Short
  (implode "Tyapp"))) [ast_Pvar (implode "v6"); ast_Pvar (implode
  "v5")],ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT) [ast_Lit
  (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])])) /\ is_type_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_26
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))) (implode "v7")
  (ast_Let NONE (ast_Mat (ast_Var (Short (implode "v7"))) [(ast_Pcon (SOME
  (Short (implode "Tyvar"))) [ast_Pvar (implode "v1")],ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Tyapp"))) [ast_Pvar (implode "v3");
  ast_Pvar (implode "v2")],ast_Con NONE [])]) (ast_Mat (ast_Var (Short
  (implode "v7"))) [(ast_Pcon (SOME (Short (implode "Tyvar"))) [ast_Pvar
  (implode "v4")],ast_App (ast_Test (ast_Compare ast_Lt) ast_IntT) [ast_Lit
  (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))]); (ast_Pcon (SOME (Short
  (implode "Tyapp"))) [ast_Pvar (implode "v6"); ast_Pvar (implode
  "v5")],ast_App (ast_Test (ast_Compare ast_Leq) ast_IntT) [ast_Lit
  (ast_IntLit (&0)); ast_Lit (ast_IntLit (&0))])])) /\ dest_vartype_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_70
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode "v7") (ast_Let
  NONE (ast_Mat (ast_Var (Short (implode "v7"))) [(ast_Pcon (SOME (Short
  (implode "Tyvar"))) (MAP ast_Pvar [implode "v1"]),ast_Con NONE []);
  (ast_Pcon (SOME (Short (implode "Tyapp"))) (MAP ast_Pvar [implode "v3";
  implode "v2"]),ast_Con NONE [])]) (ast_Mat (ast_Var (Short (implode "v7")))
  [(ast_Pcon (SOME (Short (implode "Tyvar"))) (MAP ast_Pvar [implode
  "v4"]),ast_Var (Short (implode "v4"))); (ast_Pcon (SOME (Short (implode
  "Tyapp"))) (MAP ast_Pvar [implode "v6"; implode "v5"]),ast_Raise (ast_Con
  (SOME (Short (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "dest_vartype: type constructor not a variable"))]))])) /\ dest_type_v =
  semanticPrimitives_Closure (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_69 (merge_env ml_hol_kernel_funsProg_env_57
  (merge_env ml_hol_kernel_funsProg_env_54 (merge_env
  ml_hol_kernel_funsProg_env_53 (merge_env ml_hol_kernel_funsProg_env_46
  (merge_env ml_hol_kernel_funsProg_env_39 (merge_env
  ml_hol_kernel_funsProg_env_34 (merge_env ml_hol_kernel_funsProg_env_31
  (merge_env ml_hol_kernel_funsProg_env_30 (merge_env
  ml_hol_kernel_funsProg_env_28 (merge_env ml_hol_kernel_funsProg_env_25
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_4
  init_env)))))))))))))) (implode "v7") (ast_Let NONE (ast_Mat (ast_Var
  (Short (implode "v7"))) [(ast_Pcon (SOME (Short (implode "Tyvar"))) (MAP
  ast_Pvar [implode "v1"]),ast_Con NONE []); (ast_Pcon (SOME (Short (implode
  "Tyapp"))) (MAP ast_Pvar [implode "v3"; implode "v2"]),ast_Con NONE [])])
  (ast_Mat (ast_Var (Short (implode "v7"))) [(ast_Pcon (SOME (Short (implode
  "Tyvar"))) (MAP ast_Pvar [implode "v4"]),ast_Raise (ast_Con (SOME (Short
  (implode "Failure"))) [ast_Lit (ast_StrLit (implode
  "dest_type: type variable not a constructor"))])); (ast_Pcon (SOME (Short
  (implode "Tyapp"))) (MAP ast_Pvar [implode "v6"; implode "v5"]),ast_Con
  NONE [ast_Var (Short (implode "v6")); ast_Var (Short (implode "v5"))])]))
  /\ mk_vartype_v = semanticPrimitives_Closure (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))) (implode "v1")
  (ast_Let NONE (ast_App ast_Strlen [ast_Var (Short (implode "v1"))])
  (ast_Con (SOME (Short (implode "Tyvar"))) [ast_Var (Short (implode
  "v1"))])) /\ mk_type_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_80 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode
  "v4") (ast_Mat (ast_Var (Short (implode "v4"))) [(ast_Pcon NONE [ast_Pvar
  (implode "v3"); ast_Pvar (implode "v2")],ast_Let NONE (ast_App ast_Strlen
  [ast_Var (Short (implode "v3"))]) (ast_Let NONE (ast_App ast_Opapp [ast_Var
  (Short (implode "check_ty")); ast_Var (Short (implode "v2"))]) (ast_Let
  (SOME (implode "v1")) (ast_App ast_Opapp [ast_App ast_Opapp [ast_App
  ast_Opapp [ast_Var (Short (implode "try")); ast_Var (Short (implode
  "get_type_arity"))]; ast_Var (Short (implode "v3"))]; ast_App ast_Opapp
  [ast_App ast_Opapp [ast_Var (Long (implode "String") (Short (implode
  "strcat"))); ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Long (implode
  "String") (Short (implode "strcat"))); ast_Lit (ast_StrLit (implode
  "mk_type: type "))]; ast_Var (Short (implode "v3"))]]; ast_Lit (ast_StrLit
  (implode " has not been defined"))]]) (ast_If (ast_App (ast_Test ast_Equal
  ast_IntT) [ast_Var (Short (implode "v1")); ast_App ast_Opapp [ast_Var (Long
  (implode "List") (Short (implode "length"))); ast_Var (Short (implode
  "v2"))]]) (ast_Con (SOME (Short (implode "Tyapp"))) [ast_Var (Short
  (implode "v3")); ast_Var (Short (implode "v2"))]) (ast_Raise (ast_Con (SOME
  (Short (implode "Failure"))) [ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Long (implode "String") (Short (implode "strcat"))); ast_Lit (ast_StrLit
  (implode "mk_type: wrong number of arguments to "))]; ast_Var (Short
  (implode "v3"))]]))))))]) /\ call_new_type_v = semanticPrimitives_Closure
  (merge_env ml_prog_empty_env (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))
  (implode "v3") (ast_Mat (ast_Var (Short (implode "v3"))) [(ast_Pcon NONE
  [ast_Pvar (implode "v2"); ast_Pvar (implode "v1")],ast_Let NONE (ast_App
  ast_Strlen [ast_Var (Short (implode "v2"))]) (ast_If (ast_App (ast_Test
  (ast_Compare ast_Leq) ast_IntT) [ast_Lit (ast_IntLit (&0)); ast_Var (Short
  (implode "v1"))]) (ast_App ast_Opapp [ast_Var (Short (implode
  "new_type_num")); ast_Con NONE [ast_Var (Short (implode "v2")); ast_Let
  (SOME (implode "k")) (ast_Var (Short (implode "v1"))) (ast_If (ast_App
  (ast_Test (ast_Compare ast_Lt) ast_IntT) [ast_Var (Short (implode "k"));
  ast_Lit (ast_IntLit (&0))]) (ast_App (ast_Arith ast_Sub ast_IntT) [ast_Lit
  (ast_IntLit (&0)); ast_Var (Short (implode "k"))]) (ast_Var (Short (implode
  "k"))))]]) (ast_Raise (ast_Con (SOME (Short (implode "Failure"))) [ast_Lit
  (ast_StrLit (implode "negative arity"))]))))]) /\ get_type_arity_v =
  semanticPrimitives_Closure (merge_env ml_hol_kernel_funsProg_env_79
  (merge_env ml_hol_kernel_funsProg_env_69 (merge_env
  ml_hol_kernel_funsProg_env_57 (merge_env ml_hol_kernel_funsProg_env_54
  (merge_env ml_hol_kernel_funsProg_env_53 (merge_env
  ml_hol_kernel_funsProg_env_46 (merge_env ml_hol_kernel_funsProg_env_39
  (merge_env ml_hol_kernel_funsProg_env_34 (merge_env
  ml_hol_kernel_funsProg_env_31 (merge_env ml_hol_kernel_funsProg_env_30
  (merge_env ml_hol_kernel_funsProg_env_28 (merge_env
  ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env (merge_env
  ml_hol_kernel_funsProg_env_4 init_env)))))))))))))) (implode "v2") (ast_Let
  NONE (ast_App ast_Strlen [ast_Var (Short (implode "v2"))]) (ast_Let (SOME
  (implode "v1")) (ast_App ast_Opderef [ast_Var (Short (implode
  "the_type_constants"))]) (ast_App ast_Opapp [ast_App ast_Opapp [ast_Var
  (Short (implode "assoc")); ast_Var (Short (implode "v2"))]; ast_Var (Short
  (implode "v1"))]))) /\ types_v = semanticPrimitives_Closure (merge_env
  ml_hol_kernel_funsProg_env_121 (merge_env ml_hol_kernel_funsProg_env_120
  (merge_env ml_hol_kernel_funsProg_env_119 (merge_env
  ml_hol_kernel_funsProg_env_108 (merge_env ml_hol_kernel_funsProg_env_105
  (merge_env ml_hol_kernel_funsProg_env_104 (merge_env
  ml_hol_kernel_funsProg_env_103 (merge_env ml_hol_kernel_funsProg_env_98
  (merge_env ml_hol_kernel_funsProg_env_96 (merge_env
  ml_hol_kernel_funsProg_env_95 (merge_env ml_hol_kernel_funsProg_env_92
  (merge_env ml_hol_kernel_funsProg_env_88 (merge_env
  ml_hol_kernel_funsProg_env_81 (merge_env ml_hol_kernel_funsProg_env_69
  (merge_env ml_hol_kernel_funsProg_env_57 (merge_env
  ml_hol_kernel_funsProg_env_54 (merge_env ml_hol_kernel_funsProg_env_53
  (merge_env ml_hol_kernel_funsProg_env_46 (merge_env
  ml_hol_kernel_funsProg_env_39 (merge_env ml_hol_kernel_funsProg_env_34
  (merge_env ml_hol_kernel_funsProg_env_31 (merge_env
  ml_hol_kernel_funsProg_env_30 (merge_env ml_hol_kernel_funsProg_env_28
  (merge_env ml_hol_kernel_funsProg_env_25 (merge_env ml_prog_empty_env
  (merge_env ml_hol_kernel_funsProg_env_4 init_env))))))))))))))))))))))))))
  (implode "v1") (ast_Mat (ast_Var (Short (implode "v1"))) [(ast_Pcon NONE
  [],ast_App ast_Opderef [ast_Var (Short (implode "the_type_constants"))])])`,
  CHEAT_TAC);;

(* [compute] *)
let candle_kernel_vals_abs_v_def = abs_v_def;;

let kernel_locs_def = new_definition
  `kernel_locs =
     {l | semanticPrimitives_Loc T l IN
       {the_type_constants,the_term_constants,the_axioms,the_context}}`;;

let IN_kernel_locs = prove
 (`n IN kernel_locs <=>
   semanticPrimitives_Loc T n = the_type_constants \/
   semanticPrimitives_Loc T n = the_term_constants \/
   semanticPrimitives_Loc T n = the_axioms \/
   semanticPrimitives_Loc T n = the_context`,
  CHEAT_TAC);;

(* HOL4 candle_kernel_valsScript.sml:123-125: ML code, not ported *)

(* HOL4 candle_kernel_valsScript.sml:127: HOL4 computes this statement *)
let refs_defs = prove
 (`cv_t_refs = [] /\ cv_f_refs = [] /\ init_context_refs = []
  /\ init_axioms_refs = [] /\ init_term_constants_refs = []
  /\ init_type_constants_refs = [] /\ raw_stdin_refs = [] /\ stderr_refs = []
  /\ stdout_refs = [] /\ poszero64_refs = [] /\ posmin64_refs = []
  /\ neginf64_refs = [] /\ posinf64_refs = [] /\ twicemaxulp_refs = []
  /\ maxulp_refs = [] /\ flt_max_refs = [] /\ empty_1_refs = []
  /\ SetProg_delta_refs = [] /\ SetProg_ratio_refs = [] /\ empty_refs = []
  /\ MapProg_delta_refs = [] /\ MapProg_ratio_refs = []
  /\ some_chars_vector_refs = [] /\ pp_fun_refs = [] /\ maxsmall_dec_refs =
  [] /\ padlen_dec_refs = [] /\ exp_for_dec_enc_refs = []`,
  CHEAT_TAC);;

let kernel_locs =
  SIMP_RULE [the_type_constants_def; the_term_constants_def; the_axioms_def;
  the_context_def; refs_defs] IN_kernel_locs;;

let kernel_perms_def = new_definition
  `kernel_perms = IMAGE RefMention kernel_locs UNION {RefUpdate}`;;

(* HOL4 candle_kernel_valsScript.sml:140-143: ML code, not ported *)

(* HOL4 candle_kernel_valsScript.sml:145: the overload type_ctors_set, which
   the port expands *)
(* HOL4 candle_kernel_valsScript.sml:146: the overload term_ctors_set, which
   the port expands *)
(* HOL4 candle_kernel_valsScript.sml:147: the overload thm_ctors_set, which
   the port expands *)

let kernel_ctors_def = new_definition
  `kernel_ctors = type_ctors_set UNION
                  term_ctors_set UNION
                  thm_ctors_set`;;

(* HOL4 candle_kernel_valsScript.sml:155-156: ML code, not ported *)

(* HOL4 candle_kernel_valsScript.sml:158: the overload type_stamp_n, which
   the port expands *)
(* HOL4 candle_kernel_valsScript.sml:159: the overload term_stamp_n, which
   the port expands *)
(* HOL4 candle_kernel_valsScript.sml:160: the overload thm_stamp_n, which
   the port expands *)

let kernel_types_def = new_definition
  `kernel_types = ({type_stamp_n,term_stamp_n,thm_stamp_n}:num->bool)`;;

let inferred = cake_inductive
  `((!ctxt f.
        f IN kernel_funs ==>
          inferred ctxt f)) /\
   ((!ctxt ty v.
        TYPE ctxt ty /\
        TYPE_TYPE ty v ==>
          inferred ctxt v)) /\
   ((!ctxt tm v.
        TERM ctxt tm /\
        TERM_TYPE tm v ==>
          inferred ctxt v)) /\
   ((!ctxt th v.
        THM ctxt th /\
        THM_TYPE th v ==>
          inferred ctxt v))`;;

let kernel_ffi_def,kernel_ffi_ind = define_guess
  `kernel_ffi = (implode "kernel_ffi")`;;

let thm2bytes_def = new_definition
  `thm2bytes ctxt th =
     MAP (n2w:num->word8) (MAP ORD (explode (thm_to_string ctxt th)))`;;

(* the bytes written on the kernel channel can be read back: the context the
   theorem was proved in is recoverable from the event alone *)

let bytes2str_def = new_definition
  `bytes2str (out:word8 list) = implode (MAP (CHR o w2n) out)`;;

let bytes2str_thm2bytes = prove
 (`bytes2str (thm2bytes ctxt th) = thm_to_string ctxt th`,
  CHEAT_TAC);;

let ok_event_def = new_definition
  `ok_event (IO_event n out y) <=>
     n = ffi_ExtCall kernel_ffi ==>
       (?ctxt th. THM ctxt th /\
                 thm2bytes ctxt th = out /\ extends ctxt init_ctxt)`;;

(* -------------------------------------------------------------------------
 * Versions of TERM, THM that only match the outermost structure
 * ------------------------------------------------------------------------- *)

let TYPE_TYPE_HEAD_def = new_definition
  `TYPE_TYPE_HEAD v <=>
     (?s vs. v = semanticPrimitives_Conv (SOME (TypeStamp s type_stamp_n))
       vs /\
            s IN type_ctors_set)`;;

let TERM_TYPE_HEAD_def = new_definition
  `TERM_TYPE_HEAD v <=>
     (?s vs. v = semanticPrimitives_Conv (SOME (TypeStamp s term_stamp_n))
       vs /\
            s IN term_ctors_set)`;;

let THM_TYPE_HEAD_def = new_definition
  `THM_TYPE_HEAD v <=>
     (?s vs. v = semanticPrimitives_Conv (SOME (TypeStamp s thm_stamp_n)) vs
       /\
            s IN thm_ctors_set)`;;

(* [allow_rebind] *)
let candle_kernel_vals_THM_TYPE_HEAD_def = SIMP_RULE [] THM_TYPE_HEAD_def;;

let LIST_TYPE_HEAD_def = new_definition
  `LIST_TYPE_HEAD h v = (?(l:1 list). LIST_TYPE (K h) l v)`;;

let PAIR_TYPE_HEAD_def = new_definition
  `PAIR_TYPE_HEAD h1 h2 v = PAIR_TYPE (K h1) (K h2) (one,one) v`;;

let STRING_TYPE_HEAD_def = new_definition
  `STRING_TYPE_HEAD v <=> (?s. STRING_TYPE s v)`;;

let INT_HEAD_def = new_definition
  `INT_HEAD v <=> (?n. INT n v)`;;

(* -------------------------------------------------------------------------
 * THM, TERM, TYPE lemmas
 * ------------------------------------------------------------------------- *)

let kernel_funs_inferred = prove
 (`(!ty. v IN kernel_funs ==> ~(TYPE_TYPE ty v)) /\
   (!tm. v IN kernel_funs ==> ~(TERM_TYPE tm v)) /\
   (!th. v IN kernel_funs ==> ~(THM_TYPE th v))`,
  CHEAT_TAC);;
add_simp kernel_funs_inferred;;

let TYPE_from_TYPE_TYPE = prove
 (`inferred ctxt v /\
   TYPE_TYPE ty v ==>
     TYPE ctxt ty`,
  CHEAT_TAC);;

let TERM_from_TERM_TYPE = prove
 (`inferred ctxt v /\
   TERM_TYPE tm v ==>
     TERM ctxt tm`,
  CHEAT_TAC);;

let THM_from_THM_TYPE = prove
 (`inferred ctxt v /\
   THM_TYPE th v ==>
     THM ctxt th`,
  CHEAT_TAC);;

(* -------------------------------------------------------------------------
 * Theorems applying kernel functions to *any* arguments (incl. wrong type)
 * ------------------------------------------------------------------------- *)

(* HOL4 candle_kernel_valsScript.sml:331: the ML values that the definitions
   below antiquote *)

(* HOL4 candle_kernel_valsScript.sml:333-339: the ML values that the
   definitions below antiquote *)

let do_opapp_clos = prove
 (`semanticPrimitives_do_opapp [semanticPrimitives_Closure env v e; argv] =
  SOME (env1,e1) <=> sem_env_v_fupd (K (nsBind v argv (sem_env_v env)))
   env = env1 /\ e = e1`,
  CHEAT_TAC);;

(* HOL4 candle_kernel_valsScript.sml:348-353: this statement as HOL4 prints
   it *)
let do_partial_app_clos = prove
 (`do_partial_app (semanticPrimitives_Closure (env:semanticPrimitives_v
  sem_env) (v:mlstring) (ast_Fun (n:mlstring) (e:ast_exp)))
  (argv:semanticPrimitives_v) = SOME (g:semanticPrimitives_v) <=>
  semanticPrimitives_Closure (sem_env_v_fupd (K (nsBind v argv (sem_env_v
  env))) env) n e = g`,
  CHEAT_TAC);;

(* [local] *)
let same_clock_exists = prove
 (`(?k. s = semanticPrimitives_state_clock_fupd (K k) s) = T /\
   (?k. semanticPrimitives_state_clock_fupd (K k') s =
     semanticPrimitives_state_clock_fupd (K k) s) = T`,
  CHEAT_TAC);;

let evaluate_unit_check = prove
 (`evaluate (s:'a semanticPrimitives_state) (sem_env_v_fupd (K (nsBind v w
  env1)) env)
     [ast_Mat (ast_Var (Short v)) [(ast_Pcon NONE [],ee)]] = (s',res) ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             UNIT_TYPE one w`,
  CHEAT_TAC);;

let evaluate_str_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Strlen [ast_Var (Short v)]) ee] = (s',res)
       /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             STRING_TYPE_HEAD w /\ evaluate (s:'a semanticPrimitives_state)
             env [ee] = (s',res)`,
  CHEAT_TAC);;

let evaluate_ty_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE
        (ast_Mat (ast_Var (Short v))
           [(ast_Pcon (SOME (Short (implode "Tyvar"))) [ast_Pvar a1],ast_Con
             NONE []);
            (ast_Pcon (SOME (Short (implode "Tyapp"))) [ast_Pvar a3;
              ast_Pvar a4],ast_Con NONE [])]) ee] = (s',res) /\
   nsLookup (sem_env_c env) (Short (implode "Tyvar")) = SOME (1,TypeStamp
     (implode "Tyvar") type_stamp_n) /\
   nsLookup (sem_env_c env) (Short (implode "Tyapp")) = SOME (2,TypeStamp
     (implode "Tyapp") type_stamp_n) /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TYPE_TYPE_HEAD w /\ evaluate (s:'a semanticPrimitives_state) env
             [ee] = (s',res)`,
  CHEAT_TAC);;

let evaluate_tm_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE
        (ast_Mat (ast_Var (Short v))
           [(ast_Pcon (SOME (Short (implode "Var"))) [ast_Pvar a1; ast_Pvar
             a2],ast_Con NONE []);
            (ast_Pcon (SOME (Short (implode "Const"))) [ast_Pvar a3;
              ast_Pvar a4],ast_Con NONE []);
            (ast_Pcon (SOME (Short (implode "Comb"))) [ast_Pvar a5; ast_Pvar
              a6],ast_Con NONE []);
            (ast_Pcon (SOME (Short (implode "Abs"))) [ast_Pvar a7; ast_Pvar
              a8],ast_Con NONE [])]) ee] = (s',res) /\
   nsLookup (sem_env_c env) (Short (implode "Var")) = SOME (2,TypeStamp
     (implode "Var") term_stamp_n) /\
   nsLookup (sem_env_c env) (Short (implode "Const")) = SOME (2,TypeStamp
     (implode "Const") term_stamp_n) /\
   nsLookup (sem_env_c env) (Short (implode "Comb")) = SOME (2,TypeStamp
     (implode "Comb") term_stamp_n) /\
   nsLookup (sem_env_c env) (Short (implode "Abs")) = SOME (2,TypeStamp
     (implode "Abs") term_stamp_n) /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TERM_TYPE_HEAD w /\ evaluate (s:'a semanticPrimitives_state) env
             [ee] = (s',res)`,
  CHEAT_TAC);;

let evaluate_thm_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE
       (ast_Mat (ast_Var (Short v))
         [(ast_Pcon (SOME (Short (implode "Sequent"))) [ast_Pvar a1;
           ast_Pvar a2],ast_Con NONE [])]) ee] =
     (s',res) /\
   nsLookup (sem_env_c env) (Short (implode "Sequent")) = SOME (2,TypeStamp
     (implode "Sequent") thm_stamp_n) /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             THM_TYPE_HEAD w /\ evaluate (s:'a semanticPrimitives_state) env
             [ee] = (s',res)`,
  CHEAT_TAC);;

let evaluate_mat_pair = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Mat (ast_Var (Short v)) [(ast_Pcon NONE [ast_Pvar a1; ast_Pvar
       a2],ee)]] = (s',res) /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   (?v1 v2. w = semanticPrimitives_Conv NONE [v1; v2] /\
     evaluate s (sem_env_v_fupd (K (nsBind a2 v2 (nsBind a1 v1 (sem_env_v
       env)))) env) [ee] = (s',res))`,
  CHEAT_TAC);;

let evaluate_mat_thm = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Mat (ast_Var (Short v))
        [(ast_Pcon (SOME (Short (implode "Sequent"))) [ast_Pvar a1; ast_Pvar
          a2],ee)]] = (s',res) /\
   nsLookup (sem_env_c env) (Short (implode "Sequent")) = SOME (2,TypeStamp
     (implode "Sequent") thm_stamp_n) /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/ res = Rerr (Rraise
            semanticPrimitives_bind_exn_v) \/ res = (Rerr (Rabort
            Rtimeout_error):(semanticPrimitives_v
            list,semanticPrimitives_v)semanticPrimitives_result))) \/
   (?v1 v2.
     THM_TYPE_HEAD w /\
     evaluate (s:'a semanticPrimitives_state) (sem_env_v_fupd (K (nsBind
       a2 v2 (nsBind a1 v1 (sem_env_v env)))) env) [ee] = (s',res))`,
  CHEAT_TAC);;

let check_tm_head = prove
 (`!v s.
     ?env e s' res.
       semanticPrimitives_do_opapp [check_tm_v; v] = SOME (env,e) /\
       evaluate (evaluate_dec_clock (s:'a semanticPrimitives_state)) env [e]
         = (s',res) /\
       ((?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
         semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/ res = Rerr (Rraise
            semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
        (?k z. s' = semanticPrimitives_state_clock_fupd (K k) s /\ res =
          Rval [z] /\
        LIST_TYPE_HEAD TERM_TYPE_HEAD v))`,
  CHEAT_TAC);;

let check_ty_head = prove
 (`!v s.
     ?env e s' res.
       semanticPrimitives_do_opapp [check_ty_v; v] = SOME (env,e) /\
       evaluate (evaluate_dec_clock (s:'a semanticPrimitives_state)) env [e]
         = (s',res) /\
       ((?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
         semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/ res = Rerr (Rraise
            semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
        (?k z. s' = semanticPrimitives_state_clock_fupd (K k) s /\ res =
          Rval [z] /\
        LIST_TYPE_HEAD TYPE_TYPE_HEAD v))`,
  CHEAT_TAC);;

let check_thm_head = prove
 (`!v s.
     ?env e s' res.
       semanticPrimitives_do_opapp [check_thm_v; v] = SOME (env,e) /\
       evaluate (evaluate_dec_clock (s:'a semanticPrimitives_state)) env [e]
         = (s',res) /\
       ((?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
         semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/ (?k z.
             s' = semanticPrimitives_state_clock_fupd (K k) s /\ res = Rval [z]
             /\
        LIST_TYPE_HEAD THM_TYPE_HEAD v))`,
  CHEAT_TAC);;

let check_tm_tm_head = prove
 (`!v s.
     ?env e s' res.
       semanticPrimitives_do_opapp [check_tm_tm_v; v] = SOME (env,e) /\
       evaluate (evaluate_dec_clock (s:'a semanticPrimitives_state)) env [e]
         = (s',res) /\
       ((?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
         semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/ res
         = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/ (?k z.
             s' = semanticPrimitives_state_clock_fupd (K k) s /\ res = Rval [z]
             /\
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v))`,
  CHEAT_TAC);;

let check_ty_ty_head = prove
 (`!v s.
     ?env e s' res.
       semanticPrimitives_do_opapp [check_ty_ty_v; v] = SOME (env,e) /\
       evaluate (evaluate_dec_clock (s:'a semanticPrimitives_state)) env [e]
         = (s',res) /\
       ((?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
         semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/ res
         = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/ (?k z.
             s' = semanticPrimitives_state_clock_fupd (K k) s /\ res = Rval [z]
             /\
        LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v))`,
  CHEAT_TAC);;

let evaluate_ty_list_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode "check_ty"));
       ast_Var (Short v)]) ee] = (s',res) /\
   nsLookup (sem_env_v env) (Short (implode "check_ty")) = SOME check_ty_v
     /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   LIST_TYPE_HEAD TYPE_TYPE_HEAD w /\
   (?k. evaluate (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) env [ee] = (s',res))`,
  CHEAT_TAC);;

let evaluate_thm_list_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
       "check_thm")); ast_Var (Short v)]) ee] = (s',res) /\
   nsLookup (sem_env_v env) (Short (implode "check_thm")) = SOME check_thm_v
     /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/ res = Rerr (Rraise
            semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   LIST_TYPE_HEAD THM_TYPE_HEAD w /\
   (?k. evaluate (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) env [ee] = (s',res))`,
  CHEAT_TAC);;

let evaluate_ty_ty_list_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
       "check_ty_ty")); ast_Var (Short v)]) ee] = (s',res) /\
   nsLookup (sem_env_v env) (Short (implode "check_ty_ty")) = SOME
     check_ty_ty_v /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) w /\
   (?k. evaluate (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) env [ee] = (s',res))`,
  CHEAT_TAC);;

let evaluate_tm_list_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode "check_tm"));
       ast_Var (Short v)]) ee] = (s',res) /\
   nsLookup (sem_env_v env) (Short (implode "check_tm")) = SOME check_tm_v
     /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   LIST_TYPE_HEAD TERM_TYPE_HEAD w /\
   (?k. evaluate (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) env [ee] = (s',res))`,
  CHEAT_TAC);;

let evaluate_tm_tm_list_check = prove
 (`evaluate (s:'a semanticPrimitives_state) env
     [ast_Let NONE (ast_App ast_Opapp [ast_Var (Short (implode
       "check_tm_tm")); ast_Var (Short v)]) ee] = (s',res) /\
   nsLookup (sem_env_v env) (Short (implode "check_tm_tm")) = SOME
     check_tm_tm_v /\
   nsLookup (sem_env_v env) (Short v) = SOME w ==>
   (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
   LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) w /\
   (?k. evaluate (semanticPrimitives_state_clock_fupd (K k) (s:'a
     semanticPrimitives_state)) env [ee] = (s',res))`,
  CHEAT_TAC);;

let types_v_head = prove
 (`semanticPrimitives_do_opapp [types_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     UNIT_TYPE one v`,
  CHEAT_TAC);;

let constants_v_head = prove
 (`semanticPrimitives_do_opapp [constants_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             UNIT_TYPE one v`,
  CHEAT_TAC);;

let axioms_v_head = prove
 (`semanticPrimitives_do_opapp [axioms_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     UNIT_TYPE one v`,
  CHEAT_TAC);;

let mk_vartype_v_head = prove
 (`semanticPrimitives_do_opapp [mk_vartype_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     (?x. STRING_TYPE x v)`,
  CHEAT_TAC);;

let call_new_type_v_head = prove
 (`semanticPrimitives_do_opapp [call_new_type_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             PAIR_TYPE_HEAD STRING_TYPE_HEAD INT_HEAD v`,
  CHEAT_TAC);;

(* HOL4 candle_kernel_valsScript.sml:1069-1091: a proof *)

let is_type_v_head = prove
 (`semanticPrimitives_do_opapp [is_type_v; w] = SOME (env,exp) /\
   evaluate s env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TYPE_TYPE_HEAD w`,
  CHEAT_TAC);;

let concl_v_head = prove
 (`semanticPrimitives_do_opapp [concl_v; v] = SOME (env,exp) /\
   evaluate s env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let trans_v_head = prove
 (`do_partial_app trans_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate s env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v /\ THM_TYPE_HEAD w`,
  CHEAT_TAC);;

let beta_v_head = prove
 (`semanticPrimitives_do_opapp [beta_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_variant_v_head = prove
 (`do_partial_app call_variant_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD TERM_TYPE_HEAD v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let vsubst_v_head = prove
 (`do_partial_app vsubst_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/ res =
       Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let dest_type_v_head = prove
 (`semanticPrimitives_do_opapp [dest_type_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let is_vartype_v_head = prove
 (`semanticPrimitives_do_opapp [is_vartype_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let is_var_v_head = prove
 (`semanticPrimitives_do_opapp [is_var_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let is_const_v_head = prove
 (`semanticPrimitives_do_opapp [is_const_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let is_abs_v_head = prove
 (`semanticPrimitives_do_opapp [is_abs_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let is_comb_v_head = prove
 (`semanticPrimitives_do_opapp [is_comb_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let rand_v_head = prove
 (`semanticPrimitives_do_opapp [rand_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let rator_v_head = prove
 (`semanticPrimitives_do_opapp [rator_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_var_v_head = prove
 (`semanticPrimitives_do_opapp [dest_var_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_const_v_head = prove
 (`semanticPrimitives_do_opapp [dest_const_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_comb_v_head = prove
 (`semanticPrimitives_do_opapp [dest_comb_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_abs_v_head = prove
 (`semanticPrimitives_do_opapp [dest_abs_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_vartype_v_head = prove
 (`semanticPrimitives_do_opapp [dest_vartype_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_eq_v_head = prove
 (`semanticPrimitives_do_opapp [dest_eq_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_tyvars_v_head = prove
 (`semanticPrimitives_do_opapp [call_tyvars_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_type_vars_in_term_v_head = prove
 (`semanticPrimitives_do_opapp [call_type_vars_in_term_v; v] = SOME (env,exp)
  /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let new_basic_definition_v_head = prove
 (`semanticPrimitives_do_opapp [new_basic_definition_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let new_specification_v_head = prove
 (`semanticPrimitives_do_opapp [new_specification_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let get_const_type_v_head = prove
 (`semanticPrimitives_do_opapp [get_const_type_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     STRING_TYPE_HEAD v`,
  CHEAT_TAC);;

let new_constant_v_head = prove
 (`semanticPrimitives_do_opapp [new_constant_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let mk_var_v_head = prove
 (`semanticPrimitives_do_opapp [mk_var_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD STRING_TYPE_HEAD TYPE_TYPE_HEAD v`,
  CHEAT_TAC);;

let mk_comb_v_head = prove
 (`semanticPrimitives_do_opapp [mk_comb_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let get_type_arity_v_head = prove
 (`semanticPrimitives_do_opapp [get_type_arity_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     STRING_TYPE_HEAD v`,
  CHEAT_TAC);;

let mk_type_v_head = prove
 (`semanticPrimitives_do_opapp [mk_type_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD STRING_TYPE_HEAD (LIST_TYPE_HEAD TYPE_TYPE_HEAD) v`,
  CHEAT_TAC);;

let refl_v_head = prove
 (`semanticPrimitives_do_opapp [refl_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let mk_const_v_head = prove
 (`semanticPrimitives_do_opapp [mk_const_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD STRING_TYPE_HEAD
       (LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD)) v`,
  CHEAT_TAC);;

let freesl_v_head = prove
 (`semanticPrimitives_do_opapp [freesl_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let assume_v_head = prove
 (`semanticPrimitives_do_opapp [assume_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let hyp_v_head = prove
 (`semanticPrimitives_do_opapp [hyp_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let dest_thm_v_head = prove
 (`semanticPrimitives_do_opapp [dest_thm_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let mk_comb_1_v_head = prove
 (`semanticPrimitives_do_opapp [mk_comb_1_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             PAIR_TYPE_HEAD THM_TYPE_HEAD THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let new_basic_type_definition_v_head = prove
 (`semanticPrimitives_do_opapp [new_basic_type_definition_v; v] = SOME
  (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     (PAIR_TYPE_HEAD STRING_TYPE_HEAD (
        PAIR_TYPE_HEAD STRING_TYPE_HEAD
           (PAIR_TYPE_HEAD STRING_TYPE_HEAD THM_TYPE_HEAD))) v`,
  CHEAT_TAC);;

let call_type_subst_v_head = prove
 (`do_partial_app call_type_subst_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/ res =
       Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v /\
     TYPE_TYPE_HEAD w`,
  CHEAT_TAC);;

let inst_v_head = prove
 (`do_partial_app inst_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD TYPE_TYPE_HEAD) v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let abs_v_head = prove
 (`do_partial_app abs_1_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD w /\
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let eq_mp_v_head = prove
 (`do_partial_app eq_mp_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v /\
     THM_TYPE_HEAD w`,
  CHEAT_TAC);;

let deduct_antisym_rule_v_head = prove
 (`do_partial_app deduct_antisym_rule_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v /\
     THM_TYPE_HEAD w`,
  CHEAT_TAC);;

let inst_type_v_head = prove
 (`do_partial_app inst_type_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD w /\ LIST_TYPE_HEAD (PAIR_TYPE_HEAD TYPE_TYPE_HEAD
       TYPE_TYPE_HEAD) v`,
  CHEAT_TAC);;

let inst_1_v_head = prove
 (`do_partial_app inst_1_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/ res =
       Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD w /\
     LIST_TYPE_HEAD (PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD) v`,
  CHEAT_TAC);;

let new_axiom_v_head = prove
 (`semanticPrimitives_do_opapp [new_axiom_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
             TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_type_of_v_head = prove
 (`semanticPrimitives_do_opapp [call_type_of_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_vfree_in_v_head = prove
 (`do_partial_app call_vfree_in_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/ res = Rerr (Rraise
            semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let call_freesin_v_head = prove
 (`do_partial_app call_freesin_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD TERM_TYPE_HEAD v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let mk_abs_v_head = prove
 (`semanticPrimitives_do_opapp [mk_abs_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD TERM_TYPE_HEAD TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

let call_frees_v_head = prove
 (`semanticPrimitives_do_opapp [call_frees_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\ (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     TERM_TYPE_HEAD v`,
  CHEAT_TAC);;

(* Kernel_print_thm_v_head *)
let kernel_print_thm_v_head = prove
 (`semanticPrimitives_do_opapp [Kernel_print_thm_v; v] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     THM_TYPE_HEAD v`,
  CHEAT_TAC);;

let compute_add_v_head = prove
 (`do_partial_app compute_add_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     LIST_TYPE_HEAD THM_TYPE_HEAD v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

let compute_v_head = prove
 (`do_partial_app compute_v v = SOME g /\
   semanticPrimitives_do_opapp [g; w] = SOME (env,exp) /\
   evaluate (s:'a semanticPrimitives_state) env [exp] = (s',res) ==>
     (?k. s' = (semanticPrimitives_state_clock_fupd (K k) (s:'a
       semanticPrimitives_state)) /\
          (res = Rerr (Rabort Rtype_error) \/
           res = Rerr (Rraise semanticPrimitives_bind_exn_v) \/
           res = (Rerr (Rabort Rtimeout_error):(semanticPrimitives_v
             list,semanticPrimitives_v)semanticPrimitives_result))) \/
     PAIR_TYPE_HEAD (LIST_TYPE_HEAD THM_TYPE_HEAD)
                    (LIST_TYPE_HEAD THM_TYPE_HEAD) v /\
     TERM_TYPE_HEAD w`,
  CHEAT_TAC);;

(* -------------------------------------------------------------------------
 * Misc. simps
 * ------------------------------------------------------------------------- *)

let Conv_NOT_IN_kernel_funs = prove
 (`~(semanticPrimitives_Conv opt vs IN kernel_funs)`,
  CHEAT_TAC);;
add_simp Conv_NOT_IN_kernel_funs;;

let list_not_TERM_TYPE = prove
 (`~(TERM_TYPE tm (semanticPrimitives_Conv (SOME (TypeStamp nm
  list_type_num)) vs))`,
  CHEAT_TAC);;
add_simp list_not_TERM_TYPE;;

let list_not_THM_TYPE = prove
 (`~(THM_TYPE th (semanticPrimitives_Conv (SOME (TypeStamp nm list_type_num))
  vs))`,
  CHEAT_TAC);;
add_simp list_not_THM_TYPE;;

let list_type_NOTIN_kernel_types = prove
 (`~(list_type_num IN kernel_types)`,
  CHEAT_TAC);;
add_simp list_type_NOTIN_kernel_types;;

let bool_type_NOTIN_kernel_types = prove
 (`~(bool_type_num IN kernel_types)`,
  CHEAT_TAC);;
add_simp bool_type_NOTIN_kernel_types;;

let TYPE_TYPE_Vectorv = prove
 (`~(TYPE_TYPE ty (semanticPrimitives_Vectorv vs))`,
  CHEAT_TAC);;
add_simp TYPE_TYPE_Vectorv;;

let TERM_TYPE_Vectorv = prove
 (`~(TERM_TYPE tm (semanticPrimitives_Vectorv vs))`,
  CHEAT_TAC);;
add_simp TERM_TYPE_Vectorv;;

let THM_TYPE_Vectorv = prove
 (`~(THM_TYPE th (semanticPrimitives_Vectorv vs))`,
  CHEAT_TAC);;
add_simp THM_TYPE_Vectorv;;

let inferred_Vectorv = prove
 (`~(inferred ctxt (semanticPrimitives_Vectorv vs))`,
  CHEAT_TAC);;
add_simp inferred_Vectorv;;

let inferred_Conv = prove
 (`inferred ctxt (semanticPrimitives_Conv (SOME stamp) vs) ==>
     (?tag m. stamp = TypeStamp tag m /\ m IN kernel_types)`,
  CHEAT_TAC);;

let inferred_Conv_NONE = prove
 (`~(inferred ctxt (semanticPrimitives_Conv NONE vs))`,
  CHEAT_TAC);;
add_simp inferred_Conv_NONE;;

let inferred_Loc = prove
 (`~(inferred ctxt (semanticPrimitives_Loc b loc))`,
  CHEAT_TAC);;
add_simp inferred_Loc;;

let inferred_Env = prove
 (`~(inferred ctxt1 (semanticPrimitives_Env env id))`,
  CHEAT_TAC);;
add_simp inferred_Env;;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["id"];;

(* and the interface *)
let _ = unhide_overloads ();;
