(* ======================================================== *)
(*  ml_hol_kernel_funsProg: ported from HOL4's
    candle/standard/ml_kernel/ml_hol_kernel_funsProgScript.sml
    A definition theory, with 16 definitions and 10 theorems.
    Needed by 8 files of the port.  *)
(* ======================================================== *)

(*
  Apply the monadic translator to the Candle kernel to generate the
  deeply embedded CakeML code for the kernel. As a side effect, the
  monadic translator proves certificate theorems that state a formal
  connection between the generated code and the input HOL functions.
*)

needs "basis/CharProg.ml";;
needs "basis/DoubleProg.ml";;
needs "basis/IntProg.ml";;
needs "basis/MapProg.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/SetProg.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/basisProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "candle/standard/ml_kernel/runtime_check.ml";;
(* Adds runtime type checks *)
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/monadic/holKernelPmatch.ml";;
needs "candle/standard/syntax/holAxiomsSyntax.ml";;
(* for setting up the context *)
needs "candle/standard/syntax/holSyntax.ml";;
needs "candle/standard/syntax/holSyntaxExtra.ml";;
needs "characteristic/cf.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "characteristic/cfStore.ml";;
needs "compiler/backend/clos_call.ml";;
needs "lib/patternMatches.ml";;
needs "lib/peg.ml";;
needs "lib/set_sep.ml";;
needs "lib/ternaryComparisons.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/namespace.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_pmatch.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_translator.ml";;
needs "translator/monadic/ml_monad_translator.ml";;
needs "translator/monadic/ml_monad_translatorBase.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "ml_hol_kernel_funsProg"
  ["ast"; "basisProg"; "cf"; "cfHeapsBase"; "cfStore"; "cfTactics";
   "evaluate"; "holAxiomsSyntax"; "holKernel"; "holKernelPmatch";
   "ml_monadBase"; "ml_monadStore"; "ml_monad_translator"; "ml_pmatch";
   "ml_prog"; "ml_translator"; "runtime_check"; "semanticPrimitives"];;

(* HOL4 ml_hol_kernel_funsProgScript.sml:25: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:27: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:31: the type abbreviation state,
   which the port expands *)

(* construct type refinement invariants *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:35-37: ML code, not ported *)

(* check ``:type`` is known to be an EqualityType *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:40: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:42-44: ML code, not ported *)

(* add an abbreviation mapping hol_type to type for HOL Light *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:48-50: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:52: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:54: ML code, not ported *)

(* Initialize the translation *)

let init_type_constants_def = new_definition
  `init_type_constants = [((implode "bool"),0); ((implode "fun"),(2:num))]`;;

let init_term_constants_def = new_definition
  `init_term_constants = [((implode "="),
     holSyntax_Tyapp (implode "fun")
       [holSyntax_Tyvar (implode "A");
        holSyntax_Tyapp (implode "fun")
          [holSyntax_Tyvar (implode "A");
           holSyntax_Tyapp (implode "bool") []]])]`;;

let init_axioms_def = new_definition
  `init_axioms = ([]:thm list)`;;

(* [local] *)
let init_axioms_alt = prove
 (`init_axioms = match [holKernel_Sequent [] (holSyntax_Var (implode "")
  (holSyntax_Tyvar (implode "")))] with [] -> []
                 | (CONS _ xs) -> xs`,
  CHEAT_TAC);;

(* the right hand side is the one that the ML of the source
   computes, computed the same way *)
let init_context_def = new_definition
  (cake_def_of "init_context" []
   (rhs (concl init_ctxt_def)));;


(* HOL4 ml_hol_kernel_funsProgScript.sml:87-94: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:96-97: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:99-101: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:103-105: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:107-117: ML code, not ported *)

(* Translate type-checking code from checkTheory *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:121-125: ML code, not ported *)

(**************************************************************************************************)
(**************************************************************************************************)
(* --- perform translation --- *)

(* TODO: want builtin support for these *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:132-145: code that the source has
   in a comment *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:147-149: ML code, not ported *)

(* -- *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:152-156: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:158: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:160-162: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:164: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:166: ML code, not ported *)

let call_type_subst_def = new_definition
  `call_type_subst i ty = holKernel_type_subst i ty`;;
add_simp call_type_subst_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:171-173: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:175: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:177: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:179: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:181-182: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:184: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:186: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:188-192: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:194: ML code, not ported *)

let call_frees_def = new_definition
  `call_frees tm = frees tm`;;
add_simp call_frees_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:199-201: ML code, not ported *)

let call_freesin_def = new_definition
  `call_freesin acc tm = freesin acc tm`;;
add_simp call_freesin_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:206-208: ML code, not ported *)

let call_vfree_in_def = new_definition
  `call_vfree_in v tm = vfree_in v tm`;;
add_simp call_vfree_in_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:213-215: ML code, not ported *)

let call_tyvars_def = new_definition
  `call_tyvars x = holKernel_tyvars x`;;
add_simp call_tyvars_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:220-222: ML code, not ported *)

let call_type_vars_in_term_def = new_definition
  `call_type_vars_in_term tm = type_vars_in_term tm`;;
add_simp call_type_vars_in_term_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:227-229: ML code, not ported *)

let call_variant_def = new_definition
  `call_variant avoid v = variant avoid v`;;
add_simp call_variant_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:234-236: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:238: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:240: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:242-248: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:250: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:252: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:254: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:256-258: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:260: ML code, not ported *)

let type_compare_def,type_compare_ind = define_guess
  `(type_compare t1 t2 =
         match (t1,t2) with (holSyntax_Tyvar x1,holSyntax_Tyvar x2) ->
             mlstring_compare x1 x2
         | (holSyntax_Tyvar x1,holSyntax_Tyapp _ _) -> LESS
         | (holSyntax_Tyapp x1 a1,holSyntax_Tyvar _) -> GREATER
         | (holSyntax_Tyapp x1 a1,holSyntax_Tyapp x2 a2) ->
             (match mlstring_compare x1 x2 with EQUAL -> type_list_compare
                 a1 a2
             | other -> other)) /\
   (type_list_compare ts1 ts2 =
         match (ts1,ts2) with ([],[]) -> EQUAL
         | ([],CONS t2 ts2) -> LESS
         | (CONS t1 ts1,[]) -> GREATER
         | (CONS t1 ts1,CONS t2 ts2) ->
             (match type_compare t1 t2 with EQUAL -> type_list_compare ts1
                 ts2
              | other -> other))`;;

(* HOL4 ml_hol_kernel_funsProgScript.sml:283-293: a theorem that HOL4 states
   as the value of an ML expression: type_cmp_thm *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:295: ML code, not ported *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:296-298: HOL4 computes this
   statement *)
(* type_cmp_ind *)
let ml_hol_kernel_funsProg_type_cmp_ind = prove
 (`!(P0:type->type->bool) (P1:type list->type list->bool). (!(t1:type)
  (t2:type). (!(v2:type) (v11:type) (x1':mlstring) (a1:type list)
  (x2':mlstring) (a2:type list). (t1,t2) = (v2,v11) /\ v2 = holSyntax_Tyapp
  x1' a1 /\ v11 = holSyntax_Tyapp x2' a2 /\ mlstring_compare x1' x2' = EQUAL
  ==> P1 a1 a2) ==> P0 t1 t2) /\ (!(ts1:type list) (ts2:type list). (!(v:type
  list) (v1:type list) (t1:type) (ts1':type list) (t2':type) (ts2':type
  list). (ts1,ts2) = (v,v1) /\ v = CONS t1 ts1' /\ v1 = CONS t2' ts2'
  /\ type_cmp t1 t2' = EQUAL ==> P1 ts1' ts2') /\ (!(v:type list) (v1:type
  list) (t1:type) (ts1':type list) (t2':type) (ts2':type list). (ts1,ts2) =
  (v,v1) /\ v = CONS t1 ts1' /\ v1 = CONS t2' ts2' ==> P0 t1 t2') ==> P1 ts1
  ts2) ==> (!(v01:type) (v11:type). P0 v01 v11) /\ (!(v0:type list) (v1:type
  list). P1 v0 v1)`,
  CHEAT_TAC);;

let term_compare_def,term_compare_ind = define_guess
  `term_compare t1 t2 =
      match (t1,t2) with
        (holSyntax_Var x1 ty1,holSyntax_Var x2 ty2) ->
          (match mlstring_compare x1 x2 with
             LESS -> LESS
           | EQUAL -> type_cmp ty1 ty2
           | GREATER -> GREATER)
      | (holSyntax_Var x1 ty1,holSyntax_Const v52 v53) -> LESS
      | (holSyntax_Var x1 ty1,holSyntax_Comb v54 v55) -> LESS
      | (holSyntax_Var x1 ty1,holSyntax_Abs v56 v57) -> LESS
      | (holSyntax_Const x1' ty1',holSyntax_Var v66 v67) -> GREATER
      | (holSyntax_Const x1' ty1',holSyntax_Const x2' ty2') ->
          (match mlstring_compare x1' x2' with
             LESS -> LESS
           | EQUAL -> type_cmp ty1' ty2'
           | GREATER -> GREATER)
      | (holSyntax_Const x1' ty1',holSyntax_Comb v70 v71) -> LESS
      | (holSyntax_Const x1' ty1',holSyntax_Abs v72 v73) -> LESS
      | (holSyntax_Comb s1 t1,holSyntax_Var v82 v83) -> GREATER
      | (holSyntax_Comb s1 t1,holSyntax_Const v84 v85) -> GREATER
      | (holSyntax_Comb s1 t1,holSyntax_Comb s2 t2) ->
          (match term_compare s1 s2 with
             LESS -> LESS
           | EQUAL -> term_compare t1 t2
           | GREATER -> GREATER)
      | (holSyntax_Comb s1 t1,holSyntax_Abs v88 v89) -> LESS
      | (holSyntax_Abs s1' t1',holSyntax_Var v98 v99) -> GREATER
      | (holSyntax_Abs s1' t1',holSyntax_Const v100 v101) -> GREATER
      | (holSyntax_Abs s1' t1',holSyntax_Comb v102 v103) -> GREATER
      | (holSyntax_Abs s1' t1',holSyntax_Abs s2' t2') ->
          (match term_compare s1' s2' with
            LESS -> LESS
          | EQUAL -> term_compare t1' t2'
          | GREATER -> GREATER)`;;

(* term_cmp_thm[local] *)
let ml_hol_kernel_funsProg_term_cmp_thm = prove
 (`term_cmp = term_compare`,
  CHEAT_TAC);;

(* HOL4 ml_hol_kernel_funsProgScript.sml:349: ML code, not ported *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:350-352: HOL4 computes this
   statement *)
(* term_cmp_ind *)
let ml_hol_kernel_funsProg_term_cmp_ind = prove
 (`!(P:holSyntax_term->holSyntax_term->bool). (!(t1:holSyntax_term)
  (t2:holSyntax_term). (!(v:holSyntax_term) (v1:holSyntax_term)
  (s1':holSyntax_term) (t1':holSyntax_term) (s2':holSyntax_term)
  (t2':holSyntax_term). (t1,t2) = (v,v1) /\ v = holSyntax_Abs s1' t1' /\ v1 =
  holSyntax_Abs s2' t2' /\ term_cmp s1' s2' = EQUAL ==> P t1' t2')
  /\ (!(v:holSyntax_term) (v1:holSyntax_term) (s1':holSyntax_term)
  (t1':holSyntax_term) (s2':holSyntax_term) (t2':holSyntax_term). (t1,t2) =
  (v,v1) /\ v = holSyntax_Abs s1' t1' /\ v1 = holSyntax_Abs s2' t2' ==> P s1'
  s2') /\ (!(v:holSyntax_term) (v1:holSyntax_term) (s1:holSyntax_term)
  (t1':holSyntax_term) (s2:holSyntax_term) (t2':holSyntax_term). (t1,t2) =
  (v,v1) /\ v = holSyntax_Comb s1 t1' /\ v1 = holSyntax_Comb s2 t2'
  /\ term_cmp s1 s2 = EQUAL ==> P t1' t2') /\ (!(v:holSyntax_term)
  (v1:holSyntax_term) (s1:holSyntax_term) (t1':holSyntax_term)
  (s2:holSyntax_term) (t2':holSyntax_term). (t1,t2) = (v,v1) /\ v =
  holSyntax_Comb s1 t1' /\ v1 = holSyntax_Comb s2 t2' ==> P s1 s2) ==> P t1
  t2) ==> (!(v:holSyntax_term) (v1:holSyntax_term). P v v1)`,
  CHEAT_TAC);;

(* HOL4 ml_hol_kernel_funsProgScript.sml:354-359: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:361-364: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:366: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:368-376: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:378-380: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:382: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:384-387: ML code, not ported *)

let call_type_of_def = new_definition
  `call_type_of tm = type_of tm`;;
add_simp call_type_of_def;;
(* HOL4 ml_hol_kernel_funsProgScript.sml:392-394: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:396-397: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:399: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:401-404: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:406: ML code, not ported *)

let check_for_dups_def,check_for_dups_ind = define_guess
  `check_for_dups ls cs =
     match ls with [] -> st_ex_return one
     | (CONS x xs) -> if MEMBER x cs then
                    raise_Failure
                       (strcat (strcat (implode "add_constants: ") x)
                        (implode
                          " appears twice or has already been declared"))
                  else check_for_dups xs (CONS x cs)`;;

let add_constants_alt = prove
 (`add_constants ls =
        st_ex_bind get_the_term_constants (\cs.
        st_ex_bind (check_for_dups (MAP FST ls) (MAP FST cs)) (\u.
          (set_the_term_constants (APPEND ls cs))))`,
  CHEAT_TAC);;

(* HOL4 ml_hol_kernel_funsProgScript.sml:437-438: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:440: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:442: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:444: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:446: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:448: ML code, not ported *)

let call_new_type_def = new_definition
  `call_new_type ((n:mlstring),(arity:int)) =
     if (&0) <= arity then new_type (n,num_of_int (abs arity))
     else raise_Failure (implode "negative arity")`;;
add_simp call_new_type_def;;

(* HOL4 ml_hol_kernel_funsProgScript.sml:456-457: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:459: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:461-462: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:464-466: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:468-469: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:471: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:473: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:475: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:477: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:479: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:481-483: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:485: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:487-490: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:492-497: a theorem that HOL4 states
   as the value of an ML expression: MK_COMB_lemma *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:499: ML code, not ported *)
(* workaround contamination of translator's guts by DoubleProg.abs *)
(* HOL4 ml_hol_kernel_funsProgScript.sml:501: the overload abs_v, which the
   port expands *)
(* abs_1_v, which the next block uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "abs_1_v" `:semanticPrimitives_v`;;

(* ml_hol_kernel_funsProg_env_111, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_111" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_108, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_108" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_105, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_105" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_104, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_104" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_103, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_103" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_98, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_98" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_96, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_96" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_95, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_95" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_92, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_92" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_88, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_88" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_81, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_81" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_69, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_69" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_57, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_57" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_54, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_54" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_53, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_53" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_46, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_46" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_39, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_39" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_34, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_34" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_31, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_31" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_30, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_30" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_28, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_28" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_25, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_25" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_4, which the next block uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_4" `:semanticPrimitives_v sem_env`;;

(* HOL4 ml_hol_kernel_funsProgScript.sml:502: HOL4 computes this statement *)
let abs_v_def = prove
 (`abs_1_v = semanticPrimitives_Closure (merge_env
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
  (ast_StrLit (implode "ABS: not an equation"))]))]))]))`,
  CHEAT_TAC);;
(* init_type_constants_refs, which the next block uses, is made by ML code
   of the source; this is its definition *)
let init_type_constants_refs_def = new_definition
  `init_type_constants_refs = []`;;

(* the_type_constants, which the next block uses, is made by ML code of the
   source; this is its definition *)
let the_type_constants_def = new_definition
  `the_type_constants = semanticPrimitives_Loc T (LENGTH exp_for_dec_enc_refs
  + LENGTH padlen_dec_refs + LENGTH maxsmall_dec_refs + LENGTH pp_fun_refs +
  LENGTH some_chars_vector_refs + LENGTH MapProg_ratio_refs + LENGTH
  MapProg_delta_refs + LENGTH empty_refs + LENGTH SetProg_ratio_refs + LENGTH
  SetProg_delta_refs + LENGTH empty_1_refs + 1 + LENGTH flt_max_refs + LENGTH
  maxulp_refs + LENGTH twicemaxulp_refs + LENGTH posinf64_refs + LENGTH
  neginf64_refs + LENGTH posmin64_refs + LENGTH poszero64_refs + 1 + LENGTH
  stdout_refs + LENGTH stderr_refs + LENGTH raw_stdin_refs + LENGTH
  init_type_constants_refs)`;;

(* TYPE_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let TYPE_TYPE_def = new_specification ["TYPE_TYPE"] (prove
 (`?(TYPE_TYPE':type->semanticPrimitives_v->bool). (!(x_3_x2_1_:mlstring)
  (x_2_x2_2_:type list) (v:semanticPrimitives_v). TYPE_TYPE' (holSyntax_Tyapp
  x_3_x2_1_ x_2_x2_2_) v <=> (?(v2_1:semanticPrimitives_v)
  (v2_2:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "Tyapp") 21)) [v2_1; v2_2] /\ STRING_TYPE x_3_x2_1_ v2_1
  /\ LIST_TYPE TYPE_TYPE' x_2_x2_2_ v2_2)) /\ (!(x_1_x1_1_:mlstring)
  (v:semanticPrimitives_v). TYPE_TYPE' (holSyntax_Tyvar x_1_x1_1_) v <=>
  (?(v1_1:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "Tyvar") 21)) [v1_1] /\ STRING_TYPE x_1_x1_1_ v1_1))`,
  CHEAT_TAC));;

(* init_term_constants_refs, which the next block uses, is made by ML code
   of the source; this is its definition *)
let init_term_constants_refs_def = new_definition
  `init_term_constants_refs = []`;;

(* the_term_constants, which the next block uses, is made by ML code of the
   source; this is its definition *)
let the_term_constants_def = new_definition
  `the_term_constants = semanticPrimitives_Loc T (LENGTH exp_for_dec_enc_refs
  + LENGTH padlen_dec_refs + LENGTH maxsmall_dec_refs + LENGTH pp_fun_refs +
  LENGTH some_chars_vector_refs + LENGTH MapProg_ratio_refs + LENGTH
  MapProg_delta_refs + LENGTH empty_refs + LENGTH SetProg_ratio_refs + LENGTH
  SetProg_delta_refs + LENGTH empty_1_refs + 1 + LENGTH flt_max_refs + LENGTH
  maxulp_refs + LENGTH twicemaxulp_refs + LENGTH posinf64_refs + LENGTH
  neginf64_refs + LENGTH posmin64_refs + LENGTH poszero64_refs + 1 + LENGTH
  stdout_refs + LENGTH stderr_refs + LENGTH raw_stdin_refs + LENGTH
  init_type_constants_refs + 1 + LENGTH init_term_constants_refs)`;;

(* TERM_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let TERM_TYPE_def = new_specification ["TERM_TYPE"] (prove
 (`?(TERM_TYPE':holSyntax_term->semanticPrimitives_v->bool).
  (!(x_8_x4_1_:holSyntax_term) (x_7_x4_2_:holSyntax_term)
  (v:semanticPrimitives_v). TERM_TYPE' (holSyntax_Abs x_8_x4_1_ x_7_x4_2_) v
  <=> (?(v4_1:semanticPrimitives_v) (v4_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Abs") 22)) [v4_1; v4_2]
  /\ TERM_TYPE' x_8_x4_1_ v4_1 /\ TERM_TYPE' x_7_x4_2_ v4_2))
  /\ (!(x_6_x3_1_:holSyntax_term) (x_5_x3_2_:holSyntax_term)
  (v:semanticPrimitives_v). TERM_TYPE' (holSyntax_Comb x_6_x3_1_ x_5_x3_2_) v
  <=> (?(v3_1:semanticPrimitives_v) (v3_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Comb") 22)) [v3_1; v3_2]
  /\ TERM_TYPE' x_6_x3_1_ v3_1 /\ TERM_TYPE' x_5_x3_2_ v3_2))
  /\ (!(x_4_x2_1_:mlstring) (x_3_x2_2_:type) (v:semanticPrimitives_v).
  TERM_TYPE' (holSyntax_Const x_4_x2_1_ x_3_x2_2_) v <=>
  (?(v2_1:semanticPrimitives_v) (v2_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Const") 22)) [v2_1;
  v2_2] /\ STRING_TYPE x_4_x2_1_ v2_1 /\ TYPE_TYPE x_3_x2_2_ v2_2))
  /\ (!(x_2_x1_1_:mlstring) (x_1_x1_2_:type) (v:semanticPrimitives_v).
  TERM_TYPE' (holSyntax_Var x_2_x1_1_ x_1_x1_2_) v <=>
  (?(v1_1:semanticPrimitives_v) (v1_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Var") 22)) [v1_1; v1_2]
  /\ STRING_TYPE x_2_x1_1_ v1_1 /\ TYPE_TYPE x_1_x1_2_ v1_2))`,
  CHEAT_TAC));;

(* THM_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let THM_TYPE_def = new_specification ["THM_TYPE"] (prove
 (`?(THM_TYPE':thm->semanticPrimitives_v->bool). !(x_2_x1_1_:holSyntax_term
  list) (x_1_x1_2_:holSyntax_term) (v:semanticPrimitives_v). THM_TYPE'
  (holKernel_Sequent x_2_x1_1_ x_1_x1_2_) v <=> (?(v1_1:semanticPrimitives_v)
  (v1_2:semanticPrimitives_v). v = semanticPrimitives_Conv (SOME (TypeStamp
  (implode "Sequent") 23)) [v1_1; v1_2] /\ LIST_TYPE TERM_TYPE x_2_x1_1_ v1_1
  /\ TERM_TYPE x_1_x1_2_ v1_2)`,
  CHEAT_TAC));;

(* init_axioms_refs, which the next block uses, is made by ML code of the
   source; this is its definition *)
let init_axioms_refs_def = new_definition
  `init_axioms_refs = []`;;

(* the_axioms, which the next block uses, is made by ML code of the source;
   this is its definition *)
let the_axioms_def = new_definition
  `the_axioms = semanticPrimitives_Loc T (LENGTH exp_for_dec_enc_refs +
  LENGTH padlen_dec_refs + LENGTH maxsmall_dec_refs + LENGTH pp_fun_refs +
  LENGTH some_chars_vector_refs + LENGTH MapProg_ratio_refs + LENGTH
  MapProg_delta_refs + LENGTH empty_refs + LENGTH SetProg_ratio_refs + LENGTH
  SetProg_delta_refs + LENGTH empty_1_refs + 1 + LENGTH flt_max_refs + LENGTH
  maxulp_refs + LENGTH twicemaxulp_refs + LENGTH posinf64_refs + LENGTH
  neginf64_refs + LENGTH posmin64_refs + LENGTH poszero64_refs + 1 + LENGTH
  stdout_refs + LENGTH stderr_refs + LENGTH raw_stdin_refs + LENGTH
  init_type_constants_refs + 1 + LENGTH init_term_constants_refs + 1 + LENGTH
  init_axioms_refs)`;;

(* UPDATE_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let UPDATE_TYPE_def = new_specification ["UPDATE_TYPE"] (prove
 (`?(UPDATE_TYPE':holSyntax_update->semanticPrimitives_v->bool).
  (!(x_11_x5_1_:holSyntax_term) (v:semanticPrimitives_v). UPDATE_TYPE'
  (NewAxiom x_11_x5_1_) v <=> (?(v5_1:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Newaxiom") 24)) [v5_1]
  /\ TERM_TYPE x_11_x5_1_ v5_1)) /\ (!(x_10_x4_1_:mlstring) (x_9_x4_2_:type)
  (v:semanticPrimitives_v). UPDATE_TYPE' (NewConst x_10_x4_1_ x_9_x4_2_) v
  <=> (?(v4_1:semanticPrimitives_v) (v4_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Newconst") 24)) [v4_1;
  v4_2] /\ STRING_TYPE x_10_x4_1_ v4_1 /\ TYPE_TYPE x_9_x4_2_ v4_2))
  /\ (!(x_8_x3_1_:mlstring) (x_7_x3_2_:num) (v:semanticPrimitives_v).
  UPDATE_TYPE' (NewType x_8_x3_1_ x_7_x3_2_) v <=>
  (?(v3_1:semanticPrimitives_v) (v3_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Newtype") 24)) [v3_1;
  v3_2] /\ STRING_TYPE x_8_x3_1_ v3_1 /\ NUM x_7_x3_2_ v3_2))
  /\ (!(x_6_x2_1_:mlstring) (x_5_x2_2_:holSyntax_term) (x_4_x2_3_:mlstring)
  (x_3_x2_4_:mlstring) (v:semanticPrimitives_v). UPDATE_TYPE' (TypeDefn
  x_6_x2_1_ x_5_x2_2_ x_4_x2_3_ x_3_x2_4_) v <=>
  (?(v2_1:semanticPrimitives_v) (v2_2:semanticPrimitives_v)
  (v2_3:semanticPrimitives_v) (v2_4:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Typedefn") 24)) [v2_1;
  v2_2; v2_3; v2_4] /\ STRING_TYPE x_6_x2_1_ v2_1 /\ TERM_TYPE x_5_x2_2_ v2_2
  /\ STRING_TYPE x_4_x2_3_ v2_3 /\ STRING_TYPE x_3_x2_4_ v2_4))
  /\ (!(x_2_x1_1_:(mlstring#holSyntax_term) list) (x_1_x1_2_:holSyntax_term)
  (v:semanticPrimitives_v). UPDATE_TYPE' (ConstSpec x_2_x1_1_ x_1_x1_2_) v
  <=> (?(v1_1:semanticPrimitives_v) (v1_2:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Constspec") 24)) [v1_1;
  v1_2] /\ LIST_TYPE (PAIR_TYPE STRING_TYPE TERM_TYPE) x_2_x1_1_ v1_1
  /\ TERM_TYPE x_1_x1_2_ v1_2))`,
  CHEAT_TAC));;

(* init_context_refs, which the next block uses, is made by ML code of the
   source; this is its definition *)
let init_context_refs_def = new_definition
  `init_context_refs = []`;;

(* the_context, which the next block uses, is made by ML code of the source;
   this is its definition *)
let the_context_def = new_definition
  `the_context = semanticPrimitives_Loc T (LENGTH exp_for_dec_enc_refs +
  LENGTH padlen_dec_refs + LENGTH maxsmall_dec_refs + LENGTH pp_fun_refs +
  LENGTH some_chars_vector_refs + LENGTH MapProg_ratio_refs + LENGTH
  MapProg_delta_refs + LENGTH empty_refs + LENGTH SetProg_ratio_refs + LENGTH
  SetProg_delta_refs + LENGTH empty_1_refs + 1 + LENGTH flt_max_refs + LENGTH
  maxulp_refs + LENGTH twicemaxulp_refs + LENGTH posinf64_refs + LENGTH
  neginf64_refs + LENGTH posmin64_refs + LENGTH poszero64_refs + 1 + LENGTH
  stdout_refs + LENGTH stderr_refs + LENGTH raw_stdin_refs + LENGTH
  init_type_constants_refs + 1 + LENGTH init_term_constants_refs + 1 + LENGTH
  init_axioms_refs + 1 + LENGTH init_context_refs)`;;

(* HOL_STORE, which the next block uses, is made by ML code of the source;
   this is its definition *)
let HOL_STORE_def = new_definition
  `HOL_STORE = (\(state:hol_refs). REF_REL (LIST_TYPE (PAIR_TYPE STRING_TYPE
  NUM)) the_type_constants (hol_refs_the_type_constants state) * REF_REL
  (LIST_TYPE (PAIR_TYPE STRING_TYPE TYPE_TYPE)) the_term_constants
  (hol_refs_the_term_constants state) * REF_REL (LIST_TYPE THM_TYPE)
  the_axioms (hol_refs_the_axioms state) * REF_REL (LIST_TYPE UPDATE_TYPE)
  the_context (hol_refs_the_context state))`;;

(* HOL_EXN_TYPE, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let HOL_EXN_TYPE_def = new_specification ["HOL_EXN_TYPE"] (prove
 (`?(HOL_EXN_TYPE':hol_exn->semanticPrimitives_v->bool).
  (!(x_2_x2_1_:holSyntax_term) (v:semanticPrimitives_v). HOL_EXN_TYPE'
  (holKernel_Clash x_2_x2_1_) v <=> (?(v2_1:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (ExnStamp 9)) [v2_1] /\ TERM_TYPE x_2_x2_1_
  v2_1)) /\ (!(x_1_x1_1_:mlstring) (v:semanticPrimitives_v). HOL_EXN_TYPE'
  (holKernel_Failure x_1_x1_1_) v <=> (?(v1_1:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (ExnStamp 10)) [v1_1] /\ STRING_TYPE
  x_1_x1_1_ v1_1))`,
  CHEAT_TAC));;

(* HOL4 ml_hol_kernel_funsProgScript.sml:503: HOL4 computes this statement *)
let abs_v_thm = prove
 (`ArrowP F (HOL_STORE,(p:('ffi->(mlstring,ffi)fmap)#(mlstring
  list#(mlstring->(8 word) list->(8 word) list->ffi->(ffi
  cfHeapsBase_ffi_result) option)) list)) (PURE TERM_TYPE) (ArrowM F
  (HOL_STORE,p) (PURE THM_TYPE) (MONAD THM_TYPE HOL_EXN_TYPE)) ABS abs_1_v`,
  CHEAT_TAC);;

(* HOL4 ml_hol_kernel_funsProgScript.sml:505: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:507-510: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:512-515: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:517: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:519: ML code, not ported *)

(* HOL4 ml_hol_kernel_funsProgScript.sml:521: ML code, not ported *)

(* [local] *)
let axioms_eq = prove
 (`axioms u = 1_CASE u get_the_axioms`,
  CHEAT_TAC);;

(* [local] *)
let types_eq = prove
 (`types u = 1_CASE u get_the_type_constants`,
  CHEAT_TAC);;

(* [local] *)
let constants_eq = prove
 (`constants u = 1_CASE u get_the_term_constants`,
  CHEAT_TAC);;

(* HOL4 ml_hol_kernel_funsProgScript.sml:541-543: ML code, not ported *)

(* The kernel module is closed in subsequent script files:
   ml_hol_kernelProgScript.sml and candle_kernelProgScript.sml *)

(* init_type_constants_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "init_type_constants_v" `:semanticPrimitives_v`;;

(* init_term_constants_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "init_term_constants_v" `:semanticPrimitives_v`;;

(* init_axioms_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "init_axioms_v" `:semanticPrimitives_v`;;

(* init_context_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "init_context_v" `:semanticPrimitives_v`;;

(* bool_ty_refs, which another file uses, is made by ML code of the source;
   this is its definition *)
let bool_ty_refs_def = new_definition
  `bool_ty_refs = []`;;

(* aty_refs, which another file uses, is made by ML code of the source; this
   is its definition *)
let aty_refs_def = new_definition
  `aty_refs = []`;;

(* bty_refs, which another file uses, is made by ML code of the source; this
   is its definition *)
let bty_refs_def = new_definition
  `bty_refs = []`;;

(* types_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "types_v" `:semanticPrimitives_v`;;

(* get_type_arity_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "get_type_arity_v" `:semanticPrimitives_v`;;

(* call_new_type_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_new_type_v" `:semanticPrimitives_v`;;

(* mk_type_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "mk_type_v" `:semanticPrimitives_v`;;

(* mk_vartype_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "mk_vartype_v" `:semanticPrimitives_v`;;

(* dest_type_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_type_v" `:semanticPrimitives_v`;;

(* dest_vartype_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "dest_vartype_v" `:semanticPrimitives_v`;;

(* is_type_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "is_type_v" `:semanticPrimitives_v`;;

(* is_vartype_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "is_vartype_v" `:semanticPrimitives_v`;;

(* call_tyvars_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "call_tyvars_v" `:semanticPrimitives_v`;;

(* call_type_subst_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_type_subst_v" `:semanticPrimitives_v`;;

(* constants_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "constants_v" `:semanticPrimitives_v`;;

(* get_const_type_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "get_const_type_v" `:semanticPrimitives_v`;;

(* new_constant_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "new_constant_v" `:semanticPrimitives_v`;;

(* call_type_of_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_type_of_v" `:semanticPrimitives_v`;;

(* is_var_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "is_var_v" `:semanticPrimitives_v`;;

(* is_const_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "is_const_v" `:semanticPrimitives_v`;;

(* is_abs_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "is_abs_v" `:semanticPrimitives_v`;;

(* is_comb_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "is_comb_v" `:semanticPrimitives_v`;;

(* mk_var_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "mk_var_v" `:semanticPrimitives_v`;;

(* mk_const_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "mk_const_v" `:semanticPrimitives_v`;;

(* mk_abs_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "mk_abs_v" `:semanticPrimitives_v`;;

(* mk_comb_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "mk_comb_v" `:semanticPrimitives_v`;;

(* dest_var_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_var_v" `:semanticPrimitives_v`;;

(* dest_const_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_const_v" `:semanticPrimitives_v`;;

(* dest_comb_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_comb_v" `:semanticPrimitives_v`;;

(* dest_abs_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_abs_v" `:semanticPrimitives_v`;;

(* call_frees_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "call_frees_v" `:semanticPrimitives_v`;;

(* freesl_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "freesl_v" `:semanticPrimitives_v`;;

(* call_freesin_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_freesin_v" `:semanticPrimitives_v`;;

(* call_vfree_in_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_vfree_in_v" `:semanticPrimitives_v`;;

(* call_type_vars_in_term_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "call_type_vars_in_term_v" `:semanticPrimitives_v`;;

(* call_variant_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "call_variant_v" `:semanticPrimitives_v`;;

(* vsubst_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "vsubst_v" `:semanticPrimitives_v`;;

(* inst_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "inst_v" `:semanticPrimitives_v`;;

(* rand_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "rand_v" `:semanticPrimitives_v`;;

(* rator_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "rator_v" `:semanticPrimitives_v`;;

(* dest_eq_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "dest_eq_v" `:semanticPrimitives_v`;;

(* dest_thm_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_thm_v" `:semanticPrimitives_v`;;

(* hyp_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "hyp_v" `:semanticPrimitives_v`;;

(* concl_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "concl_v" `:semanticPrimitives_v`;;

(* refl_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "refl_v" `:semanticPrimitives_v`;;

(* trans_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "trans_v" `:semanticPrimitives_v`;;

(* mk_comb_1_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "mk_comb_1_v" `:semanticPrimitives_v`;;

(* beta_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "beta_v" `:semanticPrimitives_v`;;

(* assume_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "assume_v" `:semanticPrimitives_v`;;

(* eq_mp_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "eq_mp_v" `:semanticPrimitives_v`;;

(* deduct_antisym_rule_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "deduct_antisym_rule_v" `:semanticPrimitives_v`;;

(* inst_type_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "inst_type_v" `:semanticPrimitives_v`;;

(* inst_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "inst_1_v" `:semanticPrimitives_v`;;

(* axioms_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "axioms_v" `:semanticPrimitives_v`;;

(* new_axiom_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "new_axiom_v" `:semanticPrimitives_v`;;

(* new_basic_definition_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "new_basic_definition_v" `:semanticPrimitives_v`;;

(* new_basic_type_definition_v, which another file uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
cake_declare "new_basic_type_definition_v" `:semanticPrimitives_v`;;

(* new_specification_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "new_specification_v" `:semanticPrimitives_v`;;

(* ml_hol_kernel_funsProg_env_122, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_122" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_120, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_120" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_119, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_119" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_123, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_123" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_114, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_114" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_118, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_118" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_115, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_115" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_101, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_101" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_117, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_117" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_116, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_116" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_113, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_113" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_99, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_99" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_100, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_100" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_112, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_112" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_110, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_110" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_109, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_109" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_56, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_56" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_55, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_55" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_77, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_77" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_75, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_75" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_76, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_76" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_102, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_102" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_52, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_52" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_51, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_51" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_47, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_47" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_49, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_49" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_48, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_48" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_74, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_74" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_73, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_73" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_72, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_72" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_71, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_71" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_90, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_90" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_78, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_78" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_91, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_91" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_38, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_38" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_37, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_37" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_36, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_36" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_35, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_35" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_89, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_89" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_50, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_50" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_27, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_27" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_26, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_26" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_70, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_70" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_80, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_80" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_79, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_79" `:semanticPrimitives_v sem_env`;;

(* ml_hol_kernel_funsProg_env_121, which another file uses, is made by ML
   code of the source; its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_env_121" `:semanticPrimitives_v sem_env`;;

(* check_tm_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_tm_v" `:semanticPrimitives_v`;;

(* check_ty_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_ty_v" `:semanticPrimitives_v`;;

(* check_thm_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_thm_v" `:semanticPrimitives_v`;;

(* check_tm_tm_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_tm_tm_v" `:semanticPrimitives_v`;;

(* check_ty_ty_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_ty_ty_v" `:semanticPrimitives_v`;;

(* string_lt_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "string_lt_v" `:semanticPrimitives_v`;;

(* string_le_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "string_le_v" `:semanticPrimitives_v`;;

(* map_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_map_1_v" `:semanticPrimitives_v`;;

(* vfree_in_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "vfree_in_v" `:semanticPrimitives_v`;;

(* variant_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "variant_v" `:semanticPrimitives_v`;;

(* assoc_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "assoc_v" `:semanticPrimitives_v`;;

(* alphavars_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "alphavars_v" `:semanticPrimitives_v`;;

(* raconv_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "raconv_v" `:semanticPrimitives_v`;;

(* aconv_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "aconv_v" `:semanticPrimitives_v`;;

(* try_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "try_v" `:semanticPrimitives_v`;;

(* rev_assocd_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "rev_assocd_v" `:semanticPrimitives_v`;;

(* type_subst_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "type_subst_v" `:semanticPrimitives_v`;;

(* itlist_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "itlist_v" `:semanticPrimitives_v`;;

(* insert_1_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_insert_1_v" `:semanticPrimitives_v`;;

(* union_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "ml_hol_kernel_funsProg_union_1_v" `:semanticPrimitives_v`;;

(* subtract_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "subtract_v" `:semanticPrimitives_v`;;

(* forall_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "forall_v" `:semanticPrimitives_v`;;

(* tyvars_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "tyvars_v" `:semanticPrimitives_v`;;

(* frees_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "frees_v" `:semanticPrimitives_v`;;

(* freesin_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "freesin_v" `:semanticPrimitives_v`;;

(* type_vars_in_term_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "type_vars_in_term_v" `:semanticPrimitives_v`;;

(* vsubst_aux_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "vsubst_aux_v" `:semanticPrimitives_v`;;

(* inst_aux_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "inst_aux_v" `:semanticPrimitives_v`;;

(* type_cmp_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "type_cmp_v" `:semanticPrimitives_v`;;

(* term_cmp_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "term_cmp_v" `:semanticPrimitives_v`;;

(* ordav_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "ordav_v" `:semanticPrimitives_v`;;

(* codomain_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "codomain_v" `:semanticPrimitives_v`;;

(* typeof_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "typeof_v" `:semanticPrimitives_v`;;

(* orda_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "orda_v" `:semanticPrimitives_v`;;

(* term_union_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "term_union_v" `:semanticPrimitives_v`;;

(* image_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "image_v" `:semanticPrimitives_v`;;

(* term_remove_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "term_remove_v" `:semanticPrimitives_v`;;

(* can_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "can_v" `:semanticPrimitives_v`;;

(* subset_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "subset_v" `:semanticPrimitives_v`;;

(* bool_ty_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "bool_ty_v" `:semanticPrimitives_v`;;

(* aty_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "aty_v" `:semanticPrimitives_v`;;

(* mk_fun_ty_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "mk_fun_ty_v" `:semanticPrimitives_v`;;

(* type_of_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "type_of_v" `:semanticPrimitives_v`;;

(* mk_eq_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "mk_eq_v" `:semanticPrimitives_v`;;

(* safe_mk_eq_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "safe_mk_eq_v" `:semanticPrimitives_v`;;

(* check_for_dups_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "check_for_dups_v" `:semanticPrimitives_v`;;

(* add_constants_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "add_constants_v" `:semanticPrimitives_v`;;

(* add_def_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "add_def_v" `:semanticPrimitives_v`;;

(* add_type_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "add_type_v" `:semanticPrimitives_v`;;

(* new_type_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "new_type_v" `:semanticPrimitives_v`;;

(* and the interface *)
let _ = unhide_overloads ();;
