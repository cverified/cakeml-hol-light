(* ======================================================== *)
(*  candle_kernelProg: ported from HOL4's
    candle/prover/candle_kernelProgScript.sml
    A definition theory, with no definitions and 7 theorems.  Needed
    by 9 files of the port.  *)
(* ======================================================== *)

(*
  Adds Candle specific functions to the kernel module from ml_hol_kernel_funsProg
*)

needs "basis/CharProg.ml";;
needs "basis/DoubleProg.ml";;
needs "basis/IntProg.ml";;
needs "basis/MapProg.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/SetProg.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "candle/prover/compute/compute.ml";;
needs "candle/prover/compute/compute_eval.ml";;
needs "candle/prover/compute/compute_pmatch.ml";;
needs "candle/prover/compute/compute_syntax.ml";;
needs "candle/standard/ml_kernel/ml_hol_kernel_funsProg.ml";;
needs "candle/standard/ml_kernel/print_thm.ml";;
(* compute: *)
needs "candle/standard/ml_kernel/runtime_check.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "candle_kernelProg"
  ["compute"; "compute_eval"; "compute_pmatch"; "compute_syntax";
   "ml_hol_kernel_funsProg"; "ml_monad_translator"; "ml_prog";
   "ml_translator"; "print_thm"; "runtime_check"];;

(* HOL4 candle_kernelProgScript.sml:13: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:15: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:17: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:19-23: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:25: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:27-36: ML code, not ported *)
(* compute primitive *)

(* HOL4 candle_kernelProgScript.sml:39: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:41-47: ML code, not ported *)

(* dest_cexp_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let dest_cexp_side_def = new_specification ["dest_cexp_side"] (prove
 (`?(dest_cexp_side':holSyntax_term->bool). !(a0:holSyntax_term).
  dest_cexp_side' a0 <=> (!(x16_v58_:holSyntax_term) (x15_v57_:holSyntax_term
  list). list_dest_comb [] a0 = CONS x16_v58_ x15_v57_ ==>
  (!(x14_v52_:mlstring) (x13_v51_:type). x16_v58_ = holSyntax_Const x14_v52_
  x13_v51_ ==> (holSyntax_Const x14_v52_ x13_v51_ = holSyntax_Const (implode
  "LET") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval") []];
  holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "cval") []]]) ==> (!(x9_v28_:holSyntax_term)
  (x8_v27_:holSyntax_term list). x15_v57_ = CONS x9_v28_ x8_v27_ ==>
  (!(x7_v26_:holSyntax_term) (x6_v25_:holSyntax_term). x9_v28_ =
  holSyntax_Abs x7_v26_ x6_v25_ ==> (!(x5_v18_:mlstring) (x4_v17_:type).
  x7_v26_ = holSyntax_Var x5_v18_ x4_v17_ ==> (!(x3_v16_:holSyntax_term)
  (x2_v15_:holSyntax_term list). x8_v27_ = CONS x3_v16_ x2_v15_ ==> x2_v15_ =
  [] ==> x4_v17_ = holSyntax_Tyapp (implode "cval") [] ==>
  (!(x1_v12_:compute_exp). (T /\ dest_cexp_side' x3_v16_) /\ (dest_cexp
  x3_v16_ = SOME x1_v12_ ==> T /\ dest_cexp_side' x6_v25_)))))))
  /\ (~(holSyntax_Const x14_v52_ x13_v51_ = holSyntax_Const (implode "LET")
  (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval") []];
  holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "cval") []]])) ==> (!(x11_v48_:compute_exp option)
  (x10_v47_:(compute_exp option) list). MAP dest_cexp x15_v57_ = CONS
  x11_v48_ x10_v47_ ==> x10_v47_ = [] ==> holSyntax_Const x14_v52_ x13_v51_ =
  holSyntax_Const (implode "Cexp_num") (holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "num") []; holSyntax_Tyapp (implode "cval") []])
  ==> ~(x15_v57_ = [])) /\ (!(x12_v50_:holSyntax_term). x12_v50_ IN
  set_of_list x15_v57_ ==> T /\ dest_cexp_side' x12_v50_))))`,
  CHEAT_TAC));;

(* [local] *)
let dest_cexp_side = prove
 (`!x. dest_cexp_side x`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:56: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:58-63: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:65: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:67: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:69: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:71: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:73-74: ML code, not ported *)

(* check_cexp_closed_ind, which the next block uses, is made by ML code of
   the source; this is its definition *)
let check_cexp_closed_ind_def = new_definition
  `check_cexp_closed_ind <=> (!(P:mlstring list->compute_exp->bool).
  (!(v22:mlstring list) (v23:compute_exp). (!(x19_v3_:compute_exp)
  (x18_v2_:compute_exp) (x17_v8_:mlstring) (x16_v7_:compute_exp list)
  (x15_v12_:compute_exp) (x14_v11_:compute_exp) (x13_v10_:compute_exp)
  (x12_v15_:mlstring) (x11_v14_:compute_exp) (x10_v13_:compute_exp)
  (x9_v17_:uop) (x8_v16_:compute_exp) (x7_v21_:compute_syntax_binop)
  (x6_v20_:compute_exp) (x5_v19_:compute_exp). (v23 = compute_syntax_Pair
  x19_v3_ x18_v2_ ==> (!(x1_v1_:compute_exp). x1_v1_ IN set_of_list [x19_v3_;
  x18_v2_] ==> P v22 x1_v1_)) /\ (v23 = compute_syntax_App x17_v8_ x16_v7_
  ==> (!(x2_v6_:compute_exp). x2_v6_ IN set_of_list x16_v7_ ==> P v22
  x2_v6_)) /\ (v23 = compute_syntax_If x15_v12_ x14_v11_ x13_v10_ ==>
  (!(x3_v9_:compute_exp). x3_v9_ IN set_of_list [x15_v12_; x14_v11_;
  x13_v10_] ==> P v22 x3_v9_)) /\ (v23 = compute_syntax_Let x12_v15_ x11_v14_
  x10_v13_ ==> P v22 x11_v14_ /\ (check_cexp_closed v22 x11_v14_ ==> P (CONS
  x12_v15_ v22) x10_v13_)) /\ (v23 = compute_syntax_Uop x9_v17_ x8_v16_ ==> P
  v22 x8_v16_) /\ (v23 = compute_syntax_Binop x7_v21_ x6_v20_ x5_v19_ ==>
  (!(x4_v18_:compute_exp). x4_v18_ IN set_of_list [x6_v20_; x5_v19_] ==> P
  v22 x4_v18_))) ==> P v22 v23) ==> (!(v22:mlstring list) (v23:compute_exp).
  P v22 v23))`;;

(* HOL4 candle_kernelProgScript.sml:76-87: this statement as HOL4 prints it *)
(* [local] *)
let check_cexp_closed_ind = prove
 (`check_cexp_closed_ind`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:89-90: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:92: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:94-95: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:97-100: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:102-122: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:124-125: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:127: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:129-133: ML code, not ported *)

(* HOL4 candle_kernelProgScript.sml:135-136: ML code, not ported *)

(* extract the interesting theorem *)

(* HOL4 candle_kernelProgScript.sml:142-144: ML code, not ported *)

(* candle_code, which the next block uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "candle_code" `:dec list`;;

(* candle_init_env, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "candle_init_env" `:semanticPrimitives_v sem_env`;;

(* compute_thms_refs, which the next block uses, is made by ML code of the
   source; this is its definition *)
let compute_thms_refs_def = new_definition
  `compute_thms_refs = []`;;

(* compute_default_clock_refs, which the next block uses, is made by ML code
   of the source; this is its definition *)
let compute_default_clock_refs_def = new_definition
  `compute_default_clock_refs = []`;;

(* cv_t_refs, which the next block uses, is made by ML code of the source;
   this is its definition *)
let cv_t_refs_def = new_definition
  `cv_t_refs = []`;;

(* cv_f_refs, which the next block uses, is made by ML code of the source;
   this is its definition *)
let cv_f_refs_def = new_definition
  `cv_f_refs = []`;;

(* candle_init_state, which the next block uses, is made by ML code of the
   source; this is its definition *)
let candle_init_state_def = new_definition
  `candle_init_state (ffi:'a ffi_state) = semanticPrimitives_state_clock_fupd
  (K 0) (semanticPrimitives_state_refs_fupd (K (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  exp_for_dec_enc_refs padlen_dec_refs) maxsmall_dec_refs) pp_fun_refs)
  some_chars_vector_refs) MapProg_ratio_refs) MapProg_delta_refs) empty_refs)
  SetProg_ratio_refs) SetProg_delta_refs) empty_1_refs)
  [semanticPrimitives_W8array [n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0]]) flt_max_refs)
  maxulp_refs) twicemaxulp_refs) posinf64_refs) neginf64_refs) posmin64_refs)
  poszero64_refs) [semanticPrimitives_W8array [n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0]]) stdout_refs) stderr_refs) raw_stdin_refs) init_type_constants_refs)
  [semanticPrimitives_Refv init_type_constants_v]) init_term_constants_refs)
  [semanticPrimitives_Refv init_term_constants_v]) init_axioms_refs)
  [semanticPrimitives_Refv init_axioms_v]) init_context_refs)
  [semanticPrimitives_Refv init_context_v]) bool_ty_refs) aty_refs) bty_refs)
  compute_thms_refs) compute_default_clock_refs) cv_t_refs) cv_f_refs))
  (semanticPrimitives_state_ffi_fupd (K ffi)
  (semanticPrimitives_state_next_type_stamp_fupd (K 30)
  (semanticPrimitives_state_next_exn_stamp_fupd (K 11)
  (semanticPrimitives_state_eval_state_fupd (K NONE) ARB)))))`;;

(* HOL4 candle_kernelProgScript.sml:146-153: HOL4 computes this statement *)
let candle_prog_thm = prove
 (`Decls init_env (ml_prog_init_state (ffi:'a ffi_state)) candle_code
  candle_init_env (candle_init_state ffi)`,
  CHEAT_TAC);;

(* extract some other other theorems *)

(* HOL4 candle_kernelProgScript.sml:157: HOL4 computes this statement *)
let EqualityType_TYPE_TYPE = prove
 (`EqualityType TYPE_TYPE`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:159: HOL4 computes this statement *)
let EqualityType_TERM_TYPE = prove
 (`EqualityType TERM_TYPE`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:161: HOL4 computes this statement *)
let EqualityType_THM_TYPE = prove
 (`EqualityType THM_TYPE`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:163: HOL4 computes this statement *)
let EqualityType_UPDATE_TYPE = prove
 (`EqualityType UPDATE_TYPE`,
  CHEAT_TAC);;

(* HOL4 candle_kernelProgScript.sml:165: ML code, not ported *)

(* Kernel_print_thm_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "Kernel_print_thm_v" `:semanticPrimitives_v`;;

(* compute_add_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "compute_add_v" `:semanticPrimitives_v`;;

(* compute_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "compute_v" `:semanticPrimitives_v`;;

(* candle_kernelProg_env_56, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "candle_kernelProg_env_56" `:semanticPrimitives_v sem_env`;;

(* candle_kernelProg_env_55, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "candle_kernelProg_env_55" `:semanticPrimitives_v sem_env`;;

(* candle_kernelProg_env_4, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "candle_kernelProg_env_4" `:semanticPrimitives_v sem_env`;;

(* candle_kernelProg_env_3, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "candle_kernelProg_env_3" `:semanticPrimitives_v sem_env`;;

(* ty_to_v_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "ty_to_v_v" `:semanticPrimitives_v`;;

(* term_to_v_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "term_to_v_v" `:semanticPrimitives_v`;;

(* thm_to_v_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "thm_to_v_v" `:semanticPrimitives_v`;;

(* update_to_v_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "update_to_v_v" `:semanticPrimitives_v`;;

(* thm_to_string_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "thm_to_string_v" `:semanticPrimitives_v`;;

(* app_type_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "app_type_v" `:semanticPrimitives_v`;;

(* cv2term_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "cv2term_v" `:semanticPrimitives_v`;;

(* safemod_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "safemod_v" `:semanticPrimitives_v`;;

(* safediv_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "safediv_v" `:semanticPrimitives_v`;;

(* option_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "option_v" `:semanticPrimitives_v`;;

(* check_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "check_v" `:semanticPrimitives_v`;;

(* get_code_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "get_code_v" `:semanticPrimitives_v`;;

(* env_lookup_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "env_lookup_v" `:semanticPrimitives_v`;;

(* exec_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "exec_v" `:semanticPrimitives_v`;;

(* cv_t_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "cv_t_v" `:semanticPrimitives_v`;;

(* cv_f_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "cv_f_v" `:semanticPrimitives_v`;;

(* to_num_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "to_num_v" `:semanticPrimitives_v`;;

(* monop_fst_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "monop_fst_v" `:semanticPrimitives_v`;;

(* monop_snd_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "monop_snd_v" `:semanticPrimitives_v`;;

(* monop_ispair_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "monop_ispair_v" `:semanticPrimitives_v`;;

(* monop_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "monop_v" `:semanticPrimitives_v`;;

(* binop_add_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_add_v" `:semanticPrimitives_v`;;

(* binop_sub_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_sub_v" `:semanticPrimitives_v`;;

(* binop_mul_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_mul_v" `:semanticPrimitives_v`;;

(* binop_div_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_div_v" `:semanticPrimitives_v`;;

(* binop_mod_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_mod_v" `:semanticPrimitives_v`;;

(* binop_eq_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_eq_v" `:semanticPrimitives_v`;;

(* binop_less_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "binop_less_v" `:semanticPrimitives_v`;;

(* binop_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "binop_v" `:semanticPrimitives_v`;;

(* findi_1_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "findi_1_v" `:semanticPrimitives_v`;;

(* to_ce_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "to_ce_v" `:semanticPrimitives_v`;;

(* compile_to_ce_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "compile_to_ce_v" `:semanticPrimitives_v`;;

(* build_funs_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "build_funs_v" `:semanticPrimitives_v`;;

(* compute_thms_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "compute_thms_v" `:semanticPrimitives_v`;;

(* compute_init_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "compute_init_v" `:semanticPrimitives_v`;;

(* list_dest_comb_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "list_dest_comb_v" `:semanticPrimitives_v`;;

(* mapoption_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "mapoption_v" `:semanticPrimitives_v`;;

(* dest_num_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_num_v" `:semanticPrimitives_v`;;

(* dest_numeral_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "dest_numeral_v" `:semanticPrimitives_v`;;

(* dest_binary_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_binary_v" `:semanticPrimitives_v`;;

(* dest_numeral_opt_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "dest_numeral_opt_v" `:semanticPrimitives_v`;;

(* dest_cexp_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "dest_cexp_v" `:semanticPrimitives_v`;;

(* check_cexp_closed_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "check_cexp_closed_v" `:semanticPrimitives_v`;;

(* map_2_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
cake_declare "map_2_v" `:semanticPrimitives_v`;;

(* check_var_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_var_v" `:semanticPrimitives_v`;;

(* var_list_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "var_list_v" `:semanticPrimitives_v`;;

(* check_eqn_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "check_eqn_v" `:semanticPrimitives_v`;;

(* const_list_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
cake_declare "const_list_v" `:semanticPrimitives_v`;;

(* check_consts_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "check_consts_v" `:semanticPrimitives_v`;;

(* compute_default_clock_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "compute_default_clock_v" `:semanticPrimitives_v`;;

(* and the interface *)
let _ = unhide_overloads ();;
