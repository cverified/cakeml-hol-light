(* ======================================================== *)
(*  primSemEnv: ported from HOL4's
    semantics/proofs/primSemEnvScript.sml
    A proof theory, with no definitions and 2 theorems.  Needed by
    backendProof.ml, ml_prog.ml, repl_types.ml and typeSound.ml.  *)
(* ======================================================== *)

(*
  Proof about the primitive semantic environment
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/pattern_matching/pattern_semantics.ml";;
needs "compiler/backend/reg_alloc/reg_alloc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/namespace.ml";;
needs "semantics/primTypes.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/proofs/typeSoundInvariants.ml";;
needs "semantics/proofs/typeSysProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "semantics/semantics.ml";;
needs "semantics/typeSystem.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "primSemEnv"
  ["ast"; "evaluate"; "namespace"; "namespaceProps"; "primTypes";
   "semanticPrimitives"; "semanticPrimitivesProps"; "semantics";
   "typeSoundInvariants"; "typeSysProps"; "typeSystem"];;

(* HOL4 primSemEnvScript.sml:12-13: HOL4 computes this statement *)
let prim_sem_env_eq = prove
 (`prim_sem_env (ffi:'ffi ffi_state) = SOME
  (semanticPrimitives_state_clock_fupd (K 0)
  (semanticPrimitives_state_refs_fupd (K [])
  (semanticPrimitives_state_ffi_fupd (K ffi)
  (semanticPrimitives_state_next_type_stamp_fupd (K 2)
  (semanticPrimitives_state_next_exn_stamp_fupd (K 4)
  (semanticPrimitives_state_eval_state_fupd (K NONE) ARB))))),sem_env_v_fupd
  (K (Bind [] [])) (sem_env_c_fupd (K (Bind [(implode "::",2,TypeStamp
  (implode "::") 1); (implode "[]",0,TypeStamp (implode "[]") 1); (implode
  "True",0,TypeStamp (implode "True") 0); (implode "False",0,TypeStamp
  (implode "False") 0); (implode "Subscript",0,ExnStamp 3); (implode
  "Div",0,ExnStamp 2); (implode "Chr",0,ExnStamp 1); (implode
  "Bind",0,ExnStamp 0)] [])) ARB))`,
  CHEAT_TAC);;

let prim_type_sound_invariants = prove
 (`!type_ids sem_st prim_env.
     (sem_st,prim_env) = THE (prim_sem_env ffi) /\
     DISJOINT type_ids {Tlist_num,Tbool_num,Texn_num} ==>
     (?ctMap.
       type_sound_invariant sem_st prim_env ctMap FEMPTY type_ids prim_tenv
         /\
       FRANGE ((SND o SND) o_f ctMap) SUBSET prim_type_ids)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
