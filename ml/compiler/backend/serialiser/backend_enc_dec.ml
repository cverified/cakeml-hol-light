(* ======================================================== *)
(*  backend_enc_dec: ported from HOL4's
    compiler/backend/serialiser/backend_enc_decScript.sml
    A definition theory, with 14 definitions and 11 theorems.
    Needed by backend_asm.ml, backend_cv.ml, decodeProg.ml and
    replProof.ml.  *)
(* ======================================================== *)

(*
  Encoders and decoders to/from configuration types in backend.
*)

needs "basis/pure/mlstring.ml";;
needs "basis/pure/mlvector.ml";;
needs "compiler/backend/backend.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvi.ml";;
needs "compiler/backend/bvl.ml";;
needs "compiler/backend/bvl_to_bvi.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_known.ml";;
needs "compiler/backend/clos_to_bvl.ml";;
needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/flat_pattern.ml";;
needs "compiler/backend/lab_to_target.ml";;
needs "compiler/backend/presLang.ml";;
needs "compiler/backend/serialiser/num_list_enc_dec.ml";;
needs "compiler/backend/serialiser/num_tree_enc_dec.ml";;
needs "compiler/backend/source_to_flat.ml";;
needs "compiler/backend/stack_to_lab.ml";;
needs "compiler/backend/word_to_stack.ml";;
needs "compiler/backend/word_to_word.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_prog.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "backend_enc_dec"
  ["ast"; "backend"; "backend_common"; "evaluateProps"; "fpSem"; "misc";
   "ml_prog"; "ml_translator"; "mlstring"; "mlvector"; "num_list_enc_dec";
   "num_tree_enc_dec"; "semanticPrimitives"; "semanticPrimitivesProps"];;
(* HOL4 ancestors outside the port: integer *)

(* HOL4 backend_enc_decScript.sml:12: ML code, not ported *)

(* automation *)

(* Creates fully-qualified types, with some (basic) exceptions. *)
(* Shadows Hol_pp.type_to_string, whose string output depends on the grammar *)
(* HOL4 backend_enc_decScript.sml:18-23: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:25-31: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:33-34: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:36-52: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:54-69: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:71-109: the ML values that the definitions
   below antiquote *)

(* HOL4 backend_enc_decScript.sml:111-123: a proof *)

(* backend_common_tra *)

(* HOL4 backend_enc_decScript.sml:127: ML code, not ported *)

cake_declare "backend_common_tra_enc'" `:tra->num_tree`;;

(* HOL4 backend_enc_decScript.sml:129-131: the definition *)

cake_declare "backend_common_tra_dec'" `:num_tree->tra`;;

(* HOL4 backend_enc_decScript.sml:133-147: the definition *)

let backend_common_tra_enc'_thm = prove
 (`backend_common_tra_dec' (backend_common_tra_enc' x) = x`,
  CHEAT_TAC);;
add_simp backend_common_tra_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:156: ML code, not ported *)

(* some simple ones *)

(* HOL4 backend_enc_decScript.sml:160-167: ML code, not ported *)

(* closLang_const *)

(* HOL4 backend_enc_decScript.sml:171: ML code, not ported *)

(* mlstring_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let backend_enc_dec_mlstring_enc'_def = new_specification
  ["backend_enc_dec_mlstring_enc'"] (prove
 (`?(mlstring_enc'':mlstring->num_tree). !(v0:char list). mlstring_enc''
  (implode v0) = Tree 0 [list_enc' chr_enc' v0]`,
  CHEAT_TAC));;

cake_declare "closLang_const_enc'" `:const->num_tree`;;

(* HOL4 backend_enc_decScript.sml:173-177: the definition *)

(* mlstring_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let backend_enc_dec_mlstring_dec'_def = new_specification
  ["backend_enc_dec_mlstring_dec'"] (prove
 (`?(mlstring_dec'':num_tree->mlstring). !(n:num) (xs:num_tree list).
  mlstring_dec'' (Tree n xs) = implode (num_tree_enc_dec_list_dec' chr_dec'
  (num_tree_enc_dec_nth 0 xs))`,
  CHEAT_TAC));;

cake_declare "closLang_const_dec'" `:num_tree->const`;;

(* HOL4 backend_enc_decScript.sml:179-191: the definition *)

let closLang_const_enc'_thm = prove
 (`closLang_const_dec' (closLang_const_enc' x) = x`,
  CHEAT_TAC);;
add_simp closLang_const_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:204: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:206-222: ML code, not ported *)

(* closLang's exp *)

(* HOL4 backend_enc_decScript.sml:226: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:228-235: this statement as HOL4 prints it *)
make_size "clos_exp";;
(* [local] *)
let MEM_exp_size = prove
 (`(!(xs1:clos_exp list) (x1:clos_exp). x1 IN set_of_list xs1 ==>
  clos_exp_size x1 <= list_size clos_exp_size xs1) /\ (!(xs:(num#clos_exp)
  list) (x:num) (y:clos_exp). (x,y) IN set_of_list xs ==> clos_exp_size y <=
  list_size (pair_size (\x. x) clos_exp_size) xs)`,
  CHEAT_TAC);;

(* closLang_int_op_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_int_op_enc'_def = new_specification
  ["closLang_int_op_enc'"] (prove
 (`?(closLang_int_op_enc'':clos_int_op->num_tree). (!(v01:int).
  closLang_int_op_enc'' (clos_Const v01) = Tree 0 [int_enc' v01])
  /\ closLang_int_op_enc'' clos_Add = Tree 1 [] /\ closLang_int_op_enc''
  clos_Sub = Tree 2 [] /\ closLang_int_op_enc'' clos_Mult = Tree 3 []
  /\ closLang_int_op_enc'' clos_Div = Tree 4 [] /\ closLang_int_op_enc''
  clos_Mod = Tree 5 [] /\ closLang_int_op_enc'' clos_Less = Tree 6 []
  /\ closLang_int_op_enc'' clos_LessEq = Tree 7 [] /\ closLang_int_op_enc''
  clos_Greater = Tree 8 [] /\ closLang_int_op_enc'' clos_GreaterEq = Tree 9
  [] /\ (!(v0:num). closLang_int_op_enc'' (clos_LessConstSmall v0) = Tree 10
  [num_enc' v0])`,
  CHEAT_TAC));;

(* ast_word_size_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_word_size_enc'_def = new_specification ["ast_word_size_enc'"] (prove
 (`?(ast_word_size_enc'':word_size->num_tree). ast_word_size_enc'' ast_W8 =
  Tree 0 [] /\ ast_word_size_enc'' ast_W64 = Tree 1 []`,
  CHEAT_TAC));;

(* backend_common_opw_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let backend_common_opw_enc'_def = new_specification
  ["backend_common_opw_enc'"] (prove
 (`?(backend_common_opw_enc'':opw->num_tree). backend_common_opw_enc''
  backend_common_Andw = Tree 0 [] /\ backend_common_opw_enc''
  backend_common_Orw = Tree 1 [] /\ backend_common_opw_enc''
  backend_common_Xor = Tree 2 [] /\ backend_common_opw_enc''
  backend_common_Add = Tree 3 [] /\ backend_common_opw_enc''
  backend_common_Sub = Tree 4 []`,
  CHEAT_TAC));;

(* ast_shift_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_shift_enc'_def = new_specification ["ast_shift_enc'"] (prove
 (`?(ast_shift_enc'':ast_shift->num_tree). ast_shift_enc'' Lsl = Tree 0 []
  /\ ast_shift_enc'' Lsr = Tree 1 [] /\ ast_shift_enc'' Asr = Tree 2 []
  /\ ast_shift_enc'' Ror = Tree 3 []`,
  CHEAT_TAC));;

(* ast_opb_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_opb_enc'_def = new_specification ["ast_opb_enc'"] (prove
 (`?(ast_opb_enc'':opb->num_tree). ast_opb_enc'' ast_Lt = Tree 0 []
  /\ ast_opb_enc'' ast_Gt = Tree 1 [] /\ ast_opb_enc'' ast_Leq = Tree 2 []
  /\ ast_opb_enc'' ast_Geq = Tree 3 []`,
  CHEAT_TAC));;

(* ast_test_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_test_enc'_def = new_specification ["ast_test_enc'"] (prove
 (`?(ast_test_enc'':ast_test->num_tree). ast_test_enc'' ast_Equal = Tree 0 []
  /\ (!(v0:opb). ast_test_enc'' (ast_Compare v0) = Tree 1 [ast_opb_enc' v0])
  /\ (!(v0:opb). ast_test_enc'' (ast_AltCompare v0) = Tree 2 [ast_opb_enc'
  v0])`,
  CHEAT_TAC));;

(* fpSem_fp_cmp_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_cmp_enc'_def = new_specification ["fpSem_fp_cmp_enc'"] (prove
 (`?(fpSem_fp_cmp_enc'':fp_cmp->num_tree). fpSem_fp_cmp_enc'' FP_Less = Tree
  0 [] /\ fpSem_fp_cmp_enc'' FP_LessEqual = Tree 1 [] /\ fpSem_fp_cmp_enc''
  FP_Greater = Tree 2 [] /\ fpSem_fp_cmp_enc'' FP_GreaterEqual = Tree 3 []
  /\ fpSem_fp_cmp_enc'' FP_Equal = Tree 4 []`,
  CHEAT_TAC));;

(* fpSem_fp_uop_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_uop_enc'_def = new_specification ["fpSem_fp_uop_enc'"] (prove
 (`?(fpSem_fp_uop_enc'':fp_uop->num_tree). fpSem_fp_uop_enc'' fpSem_FP_Abs =
  Tree 0 [] /\ fpSem_fp_uop_enc'' fpSem_FP_Neg = Tree 1 []
  /\ fpSem_fp_uop_enc'' fpSem_FP_Sqrt = Tree 2 []`,
  CHEAT_TAC));;

(* fpSem_fp_bop_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_bop_enc'_def = new_specification ["fpSem_fp_bop_enc'"] (prove
 (`?(fpSem_fp_bop_enc'':fp_bop->num_tree). fpSem_fp_bop_enc'' fpSem_FP_Add =
  Tree 0 [] /\ fpSem_fp_bop_enc'' fpSem_FP_Sub = Tree 1 []
  /\ fpSem_fp_bop_enc'' fpSem_FP_Mul = Tree 2 [] /\ fpSem_fp_bop_enc''
  fpSem_FP_Div = Tree 3 []`,
  CHEAT_TAC));;

(* fpSem_fp_top_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_top_enc'_def = new_specification ["fpSem_fp_top_enc'"] (prove
 (`?(fpSem_fp_top_enc'':fp_top->num_tree). fpSem_fp_top_enc'' FP_Fma = Tree 0
  []`,
  CHEAT_TAC));;

(* closLang_word_op_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_word_op_enc'_def = new_specification
  ["closLang_word_op_enc'"] (prove
 (`?(closLang_word_op_enc'':clos_word_op->num_tree). (!(v05:word_size)
  (v12:opw). closLang_word_op_enc'' (WordOpw v05 v12) = Tree 0
  [ast_word_size_enc' v05; backend_common_opw_enc' v12]) /\ (!(v05:word_size)
  (v11:ast_shift) (v2:num). closLang_word_op_enc'' (WordShift v05 v11 v2) =
  Tree 1 [ast_word_size_enc' v05; ast_shift_enc' v11; num_enc' v2])
  /\ (!(v05:word_size) (v1:ast_test). closLang_word_op_enc'' (WordTest v05
  v1) = Tree 2 [ast_word_size_enc' v05; ast_test_enc' v1])
  /\ closLang_word_op_enc'' WordFromInt = Tree 3 [] /\ closLang_word_op_enc''
  WordToInt = Tree 4 [] /\ (!(v04:bool). closLang_word_op_enc'' (WordFromWord
  v04) = Tree 5 [bool_enc' v04]) /\ (!(v03:fp_cmp). closLang_word_op_enc''
  (FP_cmp v03) = Tree 6 [fpSem_fp_cmp_enc' v03]) /\ (!(v02:fp_uop).
  closLang_word_op_enc'' (FP_uop v02) = Tree 7 [fpSem_fp_uop_enc' v02])
  /\ (!(v01:fp_bop). closLang_word_op_enc'' (FP_bop v01) = Tree 8
  [fpSem_fp_bop_enc' v01]) /\ (!(v0:fp_top). closLang_word_op_enc'' (FP_top
  v0) = Tree 9 [fpSem_fp_top_enc' v0])`,
  CHEAT_TAC));;

(* closLang_const_part_enc', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let closLang_const_part_enc'_def = new_specification
  ["closLang_const_part_enc'"] (prove
 (`?(closLang_const_part_enc'':const_part->num_tree). (!(v03:num) (v1:num
  list). closLang_const_part_enc'' (clos_Con v03 v1) = Tree 0 [num_enc' v03;
  list_enc' num_enc' v1]) /\ (!(v02:int). closLang_const_part_enc'' (clos_Int
  v02) = Tree 1 [int_enc' v02]) /\ (!(v01:mlstring).
  closLang_const_part_enc'' (clos_Str v01) = Tree 2
  [backend_enc_dec_mlstring_enc' v01]) /\ (!(v0:64 word).
  closLang_const_part_enc'' (clos_W64 v0) = Tree 3 [word64_enc' v0])`,
  CHEAT_TAC));;

(* closLang_block_op_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_block_op_enc'_def = new_specification
  ["closLang_block_op_enc'"] (prove
 (`?(closLang_block_op_enc'':block_op->num_tree). (!(v03:num).
  closLang_block_op_enc'' (clos_Cons v03) = Tree 0 [num_enc' v03])
  /\ (!(v03:num). closLang_block_op_enc'' (clos_ElemAt v03) = Tree 1
  [num_enc' v03]) /\ (!(v03:num) (v1:num). closLang_block_op_enc''
  (clos_TagLenEq v03 v1) = Tree 2 [num_enc' v03; num_enc' v1])
  /\ (!(v03:num). closLang_block_op_enc'' (clos_LenEq v03) = Tree 3 [num_enc'
  v03]) /\ (!(v03:num). closLang_block_op_enc'' (clos_TagEq v03) = Tree 4
  [num_enc' v03]) /\ closLang_block_op_enc'' clos_LengthBlock = Tree 5 []
  /\ (!(v04:ast_test). closLang_block_op_enc'' (clos_BoolTest v04) = Tree 6
  [ast_test_enc' v04]) /\ closLang_block_op_enc'' clos_BoolNot = Tree 7 []
  /\ closLang_block_op_enc'' clos_BoundsCheckBlock = Tree 8 []
  /\ (!(v03:num). closLang_block_op_enc'' (clos_ConsExtend v03) = Tree 9
  [num_enc' v03]) /\ (!(v03:num). closLang_block_op_enc'' (clos_FromList v03)
  = Tree 10 [num_enc' v03]) /\ closLang_block_op_enc'' clos_ListAppend = Tree
  11 [] /\ (!(v02:const). closLang_block_op_enc'' (clos_Constant v02) = Tree
  12 [closLang_const_enc' v02]) /\ closLang_block_op_enc'' clos_Equal = Tree
  13 [] /\ (!(v01:const_part). closLang_block_op_enc'' (clos_EqualConst v01)
  = Tree 14 [closLang_const_part_enc' v01]) /\ (!(v0:const_part list).
  closLang_block_op_enc'' (clos_Build v0) = Tree 15 [list_enc'
  closLang_const_part_enc' v0])`,
  CHEAT_TAC));;

(* closLang_glob_op_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_glob_op_enc'_def = new_specification
  ["closLang_glob_op_enc'"] (prove
 (`?(closLang_glob_op_enc'':glob_op->num_tree). (!(v0:num).
  closLang_glob_op_enc'' (clos_Global v0) = Tree 0 [num_enc' v0])
  /\ (!(v0:num). closLang_glob_op_enc'' (clos_SetGlobal v0) = Tree 1
  [num_enc' v0]) /\ closLang_glob_op_enc'' clos_AllocGlobal = Tree 2 []
  /\ closLang_glob_op_enc'' clos_GlobalsPtr = Tree 3 []
  /\ closLang_glob_op_enc'' clos_SetGlobalsPtr = Tree 4 []`,
  CHEAT_TAC));;

(* closLang_mem_op_enc', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_mem_op_enc'_def = new_specification
  ["closLang_mem_op_enc'"] (prove
 (`?(closLang_mem_op_enc'':clos_mem_op->num_tree). closLang_mem_op_enc''
  clos_Ref = Tree 0 [] /\ closLang_mem_op_enc'' clos_Update = Tree 1 []
  /\ closLang_mem_op_enc'' clos_El = Tree 2 [] /\ closLang_mem_op_enc''
  clos_Length = Tree 3 [] /\ closLang_mem_op_enc'' clos_LengthByte = Tree 4
  [] /\ (!(v01:bool). closLang_mem_op_enc'' (clos_RefByte v01) = Tree 5
  [bool_enc' v01]) /\ closLang_mem_op_enc'' clos_RefArray = Tree 6 []
  /\ closLang_mem_op_enc'' clos_DerefByte = Tree 7 []
  /\ closLang_mem_op_enc'' clos_UpdateByte = Tree 8 []
  /\ closLang_mem_op_enc'' clos_ConcatByteVec = Tree 9 [] /\ (!(v01:bool).
  closLang_mem_op_enc'' (clos_CopyByte v01) = Tree 10 [bool_enc' v01])
  /\ closLang_mem_op_enc'' clos_FromListByte = Tree 11 []
  /\ closLang_mem_op_enc'' clos_ToListByte = Tree 12 []
  /\ closLang_mem_op_enc'' clos_LengthByteVec = Tree 13 []
  /\ closLang_mem_op_enc'' clos_DerefByteVec = Tree 14 [] /\ (!(v01:bool)
  (v11:opb). closLang_mem_op_enc'' (clos_StringCmp v01 v11) = Tree 15
  [bool_enc' v01; ast_opb_enc' v11]) /\ closLang_mem_op_enc'' clos_XorByte =
  Tree 16 [] /\ closLang_mem_op_enc'' clos_BoundsCheckArray = Tree 17 []
  /\ (!(v01:bool). closLang_mem_op_enc'' (clos_BoundsCheckByte v01) = Tree 18
  [bool_enc' v01]) /\ (!(v0:num) (v1:num). closLang_mem_op_enc''
  (clos_MutCons v0 v1) = Tree 19 [num_enc' v0; num_enc' v1])
  /\ closLang_mem_op_enc'' clos_UpdateCons = Tree 20 []
  /\ closLang_mem_op_enc'' clos_FinaliseCons = Tree 21 []
  /\ closLang_mem_op_enc'' clos_ConfigGC = Tree 22 []`,
  CHEAT_TAC));;

(* ast_thunk_mode_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_thunk_mode_enc'_def = new_specification ["ast_thunk_mode_enc'"] (prove
 (`?(ast_thunk_mode_enc'':thunk_mode->num_tree). ast_thunk_mode_enc''
  Evaluated = Tree 0 [] /\ ast_thunk_mode_enc'' NotEvaluated = Tree 1 []`,
  CHEAT_TAC));;

(* ast_thunk_op_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_thunk_op_enc'_def = new_specification ["ast_thunk_op_enc'"] (prove
 (`?(ast_thunk_op_enc'':ast_thunk_op->num_tree). (!(v0:thunk_mode).
  ast_thunk_op_enc'' (AllocThunk v0) = Tree 0 [ast_thunk_mode_enc' v0])
  /\ (!(v0:thunk_mode). ast_thunk_op_enc'' (UpdateThunk v0) = Tree 1
  [ast_thunk_mode_enc' v0]) /\ ast_thunk_op_enc'' ForceThunk = Tree 2 []`,
  CHEAT_TAC));;

(* closLang_op_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let closLang_op_enc'_def = new_specification ["closLang_op_enc'"] (prove
 (`?(closLang_op_enc'':clos_op->num_tree). (!(v07:num). closLang_op_enc''
  (clos_Label v07) = Tree 0 [num_enc' v07]) /\ (!(v06:mlstring).
  closLang_op_enc'' (clos_FFI v06) = Tree 1 [backend_enc_dec_mlstring_enc'
  v06]) /\ (!(v05:clos_int_op). closLang_op_enc'' (clos_IntOp v05) = Tree 2
  [closLang_int_op_enc' v05]) /\ (!(v04:clos_word_op). closLang_op_enc''
  (clos_WordOp v04) = Tree 3 [closLang_word_op_enc' v04])
  /\ (!(v03:block_op). closLang_op_enc'' (clos_BlockOp v03) = Tree 4
  [closLang_block_op_enc' v03]) /\ (!(v02:glob_op). closLang_op_enc''
  (clos_GlobOp v02) = Tree 5 [closLang_glob_op_enc' v02])
  /\ (!(v01:clos_mem_op). closLang_op_enc'' (clos_MemOp v01) = Tree 6
  [closLang_mem_op_enc' v01]) /\ closLang_op_enc'' clos_Install = Tree 7 []
  /\ (!(v0:ast_thunk_op). closLang_op_enc'' (clos_ThunkOp v0) = Tree 8
  [ast_thunk_op_enc' v0])`,
  CHEAT_TAC));;

cake_declare "closLang_exp_enc'" `:clos_exp->num_tree`;;

(* HOL4 backend_enc_decScript.sml:237-242: the definition *)

(* closLang_int_op_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_int_op_dec'_def = new_specification
  ["closLang_int_op_dec'"] (prove
 (`?(closLang_int_op_dec'':num_tree->clos_int_op). !(n:num) (xs:num_tree
  list). closLang_int_op_dec'' (Tree n xs) = (if n = 0 then clos_Const
  (int_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 1 then clos_Add else
  (if n = 2 then clos_Sub else (if n = 3 then clos_Mult else (if n = 4 then
  clos_Div else (if n = 5 then clos_Mod else (if n = 6 then clos_Less else
  (if n = 7 then clos_LessEq else (if n = 8 then clos_Greater else (if n = 9
  then clos_GreaterEq else clos_LessConstSmall (num_dec'
  (num_tree_enc_dec_nth 0 xs))))))))))))`,
  CHEAT_TAC));;

(* ast_word_size_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_word_size_dec'_def = new_specification ["ast_word_size_dec'"] (prove
 (`?(ast_word_size_dec'':num_tree->word_size). !(n:num) (xs:num_tree list).
  ast_word_size_dec'' (Tree n xs) = (if n = 0 then ast_W8 else ast_W64)`,
  CHEAT_TAC));;

(* backend_common_opw_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let backend_common_opw_dec'_def = new_specification
  ["backend_common_opw_dec'"] (prove
 (`?(backend_common_opw_dec'':num_tree->opw). !(n:num) (xs:num_tree list).
  backend_common_opw_dec'' (Tree n xs) = (if n = 0 then backend_common_Andw
  else (if n = 1 then backend_common_Orw else (if n = 2 then
  backend_common_Xor else (if n = 3 then backend_common_Add else
  backend_common_Sub))))`,
  CHEAT_TAC));;

(* ast_shift_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_shift_dec'_def = new_specification ["ast_shift_dec'"] (prove
 (`?(ast_shift_dec'':num_tree->ast_shift). !(n:num) (xs:num_tree list).
  ast_shift_dec'' (Tree n xs) = (if n = 0 then Lsl else (if n = 1 then Lsr
  else (if n = 2 then Asr else Ror)))`,
  CHEAT_TAC));;

(* ast_opb_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_opb_dec'_def = new_specification ["ast_opb_dec'"] (prove
 (`?(ast_opb_dec'':num_tree->opb). !(n:num) (xs:num_tree list). ast_opb_dec''
  (Tree n xs) = (if n = 0 then ast_Lt else (if n = 1 then ast_Gt else (if n =
  2 then ast_Leq else ast_Geq)))`,
  CHEAT_TAC));;

(* ast_test_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_test_dec'_def = new_specification ["ast_test_dec'"] (prove
 (`?(ast_test_dec'':num_tree->ast_test). !(n:num) (xs:num_tree list).
  ast_test_dec'' (Tree n xs) = (if n = 0 then ast_Equal else (if n = 1 then
  ast_Compare (ast_opb_dec' (num_tree_enc_dec_nth 0 xs)) else ast_AltCompare
  (ast_opb_dec' (num_tree_enc_dec_nth 0 xs))))`,
  CHEAT_TAC));;

(* fpSem_fp_cmp_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_cmp_dec'_def = new_specification ["fpSem_fp_cmp_dec'"] (prove
 (`?(fpSem_fp_cmp_dec'':num_tree->fp_cmp). !(n:num) (xs:num_tree list).
  fpSem_fp_cmp_dec'' (Tree n xs) = (if n = 0 then FP_Less else (if n = 1 then
  FP_LessEqual else (if n = 2 then FP_Greater else (if n = 3 then
  FP_GreaterEqual else FP_Equal))))`,
  CHEAT_TAC));;

(* fpSem_fp_uop_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_uop_dec'_def = new_specification ["fpSem_fp_uop_dec'"] (prove
 (`?(fpSem_fp_uop_dec'':num_tree->fp_uop). !(n:num) (xs:num_tree list).
  fpSem_fp_uop_dec'' (Tree n xs) = (if n = 0 then fpSem_FP_Abs else (if n = 1
  then fpSem_FP_Neg else fpSem_FP_Sqrt))`,
  CHEAT_TAC));;

(* fpSem_fp_bop_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_bop_dec'_def = new_specification ["fpSem_fp_bop_dec'"] (prove
 (`?(fpSem_fp_bop_dec'':num_tree->fp_bop). !(n:num) (xs:num_tree list).
  fpSem_fp_bop_dec'' (Tree n xs) = (if n = 0 then fpSem_FP_Add else (if n = 1
  then fpSem_FP_Sub else (if n = 2 then fpSem_FP_Mul else fpSem_FP_Div)))`,
  CHEAT_TAC));;

(* fpSem_fp_top_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let fpSem_fp_top_dec'_def = new_specification ["fpSem_fp_top_dec'"] (prove
 (`?(fpSem_fp_top_dec'':num_tree->fp_top). !(n:num) (xs:num_tree list).
  fpSem_fp_top_dec'' (Tree n xs) = FP_Fma`,
  CHEAT_TAC));;

(* closLang_word_op_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_word_op_dec'_def = new_specification
  ["closLang_word_op_dec'"] (prove
 (`?(closLang_word_op_dec'':num_tree->clos_word_op). !(n:num) (xs:num_tree
  list). closLang_word_op_dec'' (Tree n xs) = (if n = 0 then WordOpw
  (ast_word_size_dec' (num_tree_enc_dec_nth 0 xs)) (backend_common_opw_dec'
  (num_tree_enc_dec_nth 1 xs)) else (if n = 1 then WordShift
  (ast_word_size_dec' (num_tree_enc_dec_nth 0 xs)) (ast_shift_dec'
  (num_tree_enc_dec_nth 1 xs)) (num_dec' (num_tree_enc_dec_nth 2 xs)) else
  (if n = 2 then WordTest (ast_word_size_dec' (num_tree_enc_dec_nth 0 xs))
  (ast_test_dec' (num_tree_enc_dec_nth 1 xs)) else (if n = 3 then WordFromInt
  else (if n = 4 then WordToInt else (if n = 5 then WordFromWord (bool_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 6 then FP_cmp (fpSem_fp_cmp_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 7 then FP_uop (fpSem_fp_uop_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 8 then FP_bop (fpSem_fp_bop_dec'
  (num_tree_enc_dec_nth 0 xs)) else FP_top (fpSem_fp_top_dec'
  (num_tree_enc_dec_nth 0 xs)))))))))))`,
  CHEAT_TAC));;

(* closLang_const_part_dec', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let closLang_const_part_dec'_def = new_specification
  ["closLang_const_part_dec'"] (prove
 (`?(closLang_const_part_dec'':num_tree->const_part). !(n:num) (xs:num_tree
  list). closLang_const_part_dec'' (Tree n xs) = (if n = 0 then clos_Con
  (num_dec' (num_tree_enc_dec_nth 0 xs)) (num_tree_enc_dec_list_dec' num_dec'
  (num_tree_enc_dec_nth 1 xs)) else (if n = 1 then clos_Int (int_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 2 then clos_Str
  (backend_enc_dec_mlstring_dec' (num_tree_enc_dec_nth 0 xs)) else clos_W64
  (word64_dec' (num_tree_enc_dec_nth 0 xs)))))`,
  CHEAT_TAC));;

(* closLang_block_op_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_block_op_dec'_def = new_specification
  ["closLang_block_op_dec'"] (prove
 (`?(closLang_block_op_dec'':num_tree->block_op). !(n:num) (xs:num_tree
  list). closLang_block_op_dec'' (Tree n xs) = (if n = 0 then clos_Cons
  (num_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 1 then clos_ElemAt
  (num_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 2 then clos_TagLenEq
  (num_dec' (num_tree_enc_dec_nth 0 xs)) (num_dec' (num_tree_enc_dec_nth 1
  xs)) else (if n = 3 then clos_LenEq (num_dec' (num_tree_enc_dec_nth 0 xs))
  else (if n = 4 then clos_TagEq (num_dec' (num_tree_enc_dec_nth 0 xs)) else
  (if n = 5 then clos_LengthBlock else (if n = 6 then clos_BoolTest
  (ast_test_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 7 then
  clos_BoolNot else (if n = 8 then clos_BoundsCheckBlock else (if n = 9 then
  clos_ConsExtend (num_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 10 then
  clos_FromList (num_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 11 then
  clos_ListAppend else (if n = 12 then clos_Constant (closLang_const_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 13 then clos_Equal else (if n =
  14 then clos_EqualConst (closLang_const_part_dec' (num_tree_enc_dec_nth 0
  xs)) else clos_Build (num_tree_enc_dec_list_dec' closLang_const_part_dec'
  (num_tree_enc_dec_nth 0 xs)))))))))))))))))`,
  CHEAT_TAC));;

(* closLang_glob_op_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_glob_op_dec'_def = new_specification
  ["closLang_glob_op_dec'"] (prove
 (`?(closLang_glob_op_dec'':num_tree->glob_op). !(n:num) (xs:num_tree list).
  closLang_glob_op_dec'' (Tree n xs) = (if n = 0 then clos_Global (num_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 1 then clos_SetGlobal (num_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 2 then clos_AllocGlobal else (if
  n = 3 then clos_GlobalsPtr else clos_SetGlobalsPtr))))`,
  CHEAT_TAC));;

(* closLang_mem_op_dec', which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let closLang_mem_op_dec'_def = new_specification
  ["closLang_mem_op_dec'"] (prove
 (`?(closLang_mem_op_dec'':num_tree->clos_mem_op). !(n:num) (xs:num_tree
  list). closLang_mem_op_dec'' (Tree n xs) = (if n = 0 then clos_Ref else (if
  n = 1 then clos_Update else (if n = 2 then clos_El else (if n = 3 then
  clos_Length else (if n = 4 then clos_LengthByte else (if n = 5 then
  clos_RefByte (bool_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 6 then
  clos_RefArray else (if n = 7 then clos_DerefByte else (if n = 8 then
  clos_UpdateByte else (if n = 9 then clos_ConcatByteVec else (if n = 10 then
  clos_CopyByte (bool_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 11 then
  clos_FromListByte else (if n = 12 then clos_ToListByte else (if n = 13 then
  clos_LengthByteVec else (if n = 14 then clos_DerefByteVec else (if n = 15
  then clos_StringCmp (bool_dec' (num_tree_enc_dec_nth 0 xs)) (ast_opb_dec'
  (num_tree_enc_dec_nth 1 xs)) else (if n = 16 then clos_XorByte else (if n =
  17 then clos_BoundsCheckArray else (if n = 18 then clos_BoundsCheckByte
  (bool_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 19 then clos_MutCons
  (num_dec' (num_tree_enc_dec_nth 0 xs)) (num_dec' (num_tree_enc_dec_nth 1
  xs)) else (if n = 20 then clos_UpdateCons else (if n = 21 then
  clos_FinaliseCons else clos_ConfigGC))))))))))))))))))))))`,
  CHEAT_TAC));;

(* ast_thunk_mode_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_thunk_mode_dec'_def = new_specification ["ast_thunk_mode_dec'"] (prove
 (`?(ast_thunk_mode_dec'':num_tree->thunk_mode). !(n:num) (xs:num_tree list).
  ast_thunk_mode_dec'' (Tree n xs) = (if n = 0 then Evaluated else
  NotEvaluated)`,
  CHEAT_TAC));;

(* ast_thunk_op_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ast_thunk_op_dec'_def = new_specification ["ast_thunk_op_dec'"] (prove
 (`?(ast_thunk_op_dec'':num_tree->ast_thunk_op). !(n:num) (xs:num_tree list).
  ast_thunk_op_dec'' (Tree n xs) = (if n = 0 then AllocThunk
  (ast_thunk_mode_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 1 then
  UpdateThunk (ast_thunk_mode_dec' (num_tree_enc_dec_nth 0 xs)) else
  ForceThunk))`,
  CHEAT_TAC));;

(* closLang_op_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let closLang_op_dec'_def = new_specification ["closLang_op_dec'"] (prove
 (`?(closLang_op_dec'':num_tree->clos_op). !(n:num) (xs:num_tree list).
  closLang_op_dec'' (Tree n xs) = (if n = 0 then clos_Label (num_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 1 then clos_FFI
  (backend_enc_dec_mlstring_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 2
  then clos_IntOp (closLang_int_op_dec' (num_tree_enc_dec_nth 0 xs)) else (if
  n = 3 then clos_WordOp (closLang_word_op_dec' (num_tree_enc_dec_nth 0 xs))
  else (if n = 4 then clos_BlockOp (closLang_block_op_dec'
  (num_tree_enc_dec_nth 0 xs)) else (if n = 5 then clos_GlobOp
  (closLang_glob_op_dec' (num_tree_enc_dec_nth 0 xs)) else (if n = 6 then
  clos_MemOp (closLang_mem_op_dec' (num_tree_enc_dec_nth 0 xs)) else (if n =
  7 then clos_Install else clos_ThunkOp (ast_thunk_op_dec'
  (num_tree_enc_dec_nth 0 xs))))))))))`,
  CHEAT_TAC));;

cake_declare "closLang_exp_dec'" `:num_tree->clos_exp`;;

(* HOL4 backend_enc_decScript.sml:244-258: the definition *)

(* HOL4 backend_enc_decScript.sml:260-265: this statement as HOL4 prints it *)
make_size "bvl_exp";;
(* [local] *)
let bvl_MEM_exp_size = prove
 (`!(xs:bvl_exp list) (x:bvl_exp). x IN set_of_list xs ==> bvl_exp_size x <=
  list_size bvl_exp_size xs`,
  CHEAT_TAC);;

let closLang_exp_enc'_thm = prove
 (`!x. closLang_exp_dec' (closLang_exp_enc' x) = x`,
  CHEAT_TAC);;
add_simp closLang_exp_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:279: ML code, not ported *)

(* BVL's exp *)

(* HOL4 backend_enc_decScript.sml:283: ML code, not ported *)

cake_declare "bvl_exp_enc'" `:bvl_exp->num_tree`;;

(* HOL4 backend_enc_decScript.sml:285-290: the definition *)

cake_declare "bvl_exp_dec'" `:num_tree->bvl_exp`;;

(* HOL4 backend_enc_decScript.sml:292-304: the definition *)

let bvl_exp_enc'_thm = prove
 (`!x. bvl_exp_dec' (bvl_exp_enc' x) = x`,
  CHEAT_TAC);;
add_simp bvl_exp_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:316: ML code, not ported *)

(* BVI's exp *)

make_size "bvi_exp";;
(* [local] *)
let bvi_MEM_exp_size = prove
 (`(!xs x. MEM x xs ==> bvi_exp_size x <= list_size bvi_exp_size xs)`,
  CHEAT_TAC);;

(* HOL4 backend_enc_decScript.sml:327: ML code, not ported *)

cake_declare "bvi_exp_enc'" `:bvi_exp->num_tree`;;

(* HOL4 backend_enc_decScript.sml:329-334: the definition *)

cake_declare "bvi_exp_dec'" `:num_tree->bvi_exp`;;

(* HOL4 backend_enc_decScript.sml:336-352: the definition *)

let bvi_exp_enc'_thm = prove
 (`!x. bvi_exp_dec' (bvi_exp_enc' x) = x`,
  CHEAT_TAC);;
add_simp bvi_exp_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:367: ML code, not ported *)

(* val_approx *)

(* HOL4 backend_enc_decScript.sml:371: ML code, not ported *)

cake_declare "clos_known_val_approx_enc'" `:val_approx->num_tree`;;

(* HOL4 backend_enc_decScript.sml:373-375: the definition *)

cake_declare "clos_known_val_approx_dec'" `:num_tree->val_approx`;;

(* HOL4 backend_enc_decScript.sml:377-390: the definition *)

let clos_known_val_approx_enc'_thm = prove
 (`!x. clos_known_val_approx_dec' (clos_known_val_approx_enc' x) = x`,
  CHEAT_TAC);;
add_simp clos_known_val_approx_enc'_thm;;

(* HOL4 backend_enc_decScript.sml:402: ML code, not ported *)

(* automation for producing enc/dec for record types *)

(* HOL4 backend_enc_decScript.sml:406-415: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:417-421: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:423-426: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:428: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:430: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:432-443: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:445: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:447-458: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:460-462: ML code, not ported *)
(*
  val (name,ty) = first (not o can get_enc_dec_ok'_thm) xs
*)
(* HOL4 backend_enc_decScript.sml:466-499: ML code, not ported *)

(* HOL4 backend_enc_decScript.sml:501-515: ML code, not ported *)

(* source_to_flat_next_indices_dec, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_next_indices_dec_def = new_definition
  `source_to_flat_next_indices_dec (x:num list) = (##)
  (\((p1:num),(p1':num),(p2:num)). ?_next_indices recordtype p1 p1' p2) I
  (prod_dec num_dec (prod_dec num_dec num_dec) x)`;;

(* source_to_flat_var_name_dec', which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let source_to_flat_var_name_dec'_def = new_specification
  ["source_to_flat_var_name_dec'"] (prove
 (`?(source_to_flat_var_name_dec'':num_tree->var_name). !(n:num) (xs:num_tree
  list). source_to_flat_var_name_dec'' (Tree n xs) = (if n = 0 then
  source_to_flat_Glob (backend_common_tra_dec' (num_tree_enc_dec_nth 0 xs))
  (num_dec' (num_tree_enc_dec_nth 1 xs)) else source_to_flat_Local
  (backend_common_tra_dec' (num_tree_enc_dec_nth 0 xs))
  (num_tree_enc_dec_mlstring_dec' (num_tree_enc_dec_nth 1 xs)))`,
  CHEAT_TAC));;

(* source_to_flat_var_name_dec, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_var_name_dec_def = new_definition
  `source_to_flat_var_name_dec = (source_to_flat_var_name_dec' ## I) o
  num_tree_dec`;;

(* source_to_flat_environment_dec, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_environment_dec_def = new_definition
  `source_to_flat_environment_dec (x:num list) = (##)
  (\((p1:(mlstring,mlstring,num#(num#(num#num) list)
  option)namespace),(p2:(mlstring,mlstring,var_name)namespace)).
  ?_environment recordtype p1 p2) I (prod_dec (namespace_dec (prod_dec
  num_dec (option_dec (prod_dec num_dec (list_dec (prod_dec num_dec
  num_dec)))))) (namespace_dec source_to_flat_var_name_dec) x)`;;

(* flat_pattern_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let flat_pattern_config_dec_def = new_definition
  `flat_pattern_config_dec (x:num list) = (##) (\(y:num). ?_config recordtype
  y) I (num_dec x)`;;

(* source_to_flat_environment_store_dec, which the next block uses, is made
   by ML code of the source; this is its definition *)
let source_to_flat_environment_store_dec_def = new_definition
  `source_to_flat_environment_store_dec (x:num list) = (##)
  (\((p1:num),(p2:(source_to_flat_environment spt) spt)). ?_environment_store
  recordtype p1 p2) I (prod_dec num_dec (spt_dec (spt_dec
  source_to_flat_environment_dec)) x)`;;

(* source_to_flat_config_dec, which the next block uses, is made by ML code
   of the source; this is its definition *)
let source_to_flat_config_dec_def = new_definition
  `source_to_flat_config_dec (x:num list) = (##)
  (\((p1:next_indices),(p1':source_to_flat_environment),
  (p1'':flat_pattern_config),(p2:environment_store)). ?_config recordtype p1
  p1' p1'' p2) I (prod_dec source_to_flat_next_indices_dec (prod_dec
  source_to_flat_environment_dec (prod_dec flat_pattern_config_dec
  source_to_flat_environment_store_dec)) x)`;;

(* clos_known_val_approx_dec, which the next block uses, is made by ML code
   of the source; this is its definition *)
let clos_known_val_approx_dec_def = new_definition
  `clos_known_val_approx_dec = (clos_known_val_approx_dec' ## I) o
  num_tree_dec`;;

(* clos_known_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let clos_known_config_dec_def = new_definition
  `clos_known_config_dec (x:num list) = (##)
  (\((p1:num),(p1':num),(p1'':num),(p2:val_approx spt)). ?_config recordtype
  p1 p1' p1'' p2) I (prod_dec num_dec (prod_dec num_dec (prod_dec num_dec
  (spt_dec clos_known_val_approx_dec))) x)`;;

(* closLang_exp_dec, which the next block uses, is made by ML code of the
   source; this is its definition *)
let closLang_exp_dec_def = new_definition
  `closLang_exp_dec = (closLang_exp_dec' ## I) o num_tree_dec`;;

(* clos_to_bvl_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let clos_to_bvl_config_dec_def = new_definition
  `clos_to_bvl_config_dec (x:num list) = (##)
  (\((p1:num),(p1':num),(p1'':bool),(p13:clos_known_config
  option),(p12:bool),((p11:1 spt),(p2:(num#num#clos_exp) list)),(p2':num)).
  ?_config recordtype p1 p1' p1'' p13 p12 (p11,p2) p2') I (prod_dec num_dec
  (prod_dec num_dec (prod_dec bool_dec (prod_dec (option_dec
  clos_known_config_dec) (prod_dec bool_dec (prod_dec (prod_dec (spt_dec
  unit_dec) (list_dec (prod_dec num_dec (prod_dec num_dec
  closLang_exp_dec)))) num_dec))))) x)`;;

(* bvl_exp_dec, which the next block uses, is made by ML code of the source;
   this is its definition *)
let bvl_exp_dec_def = new_definition
  `bvl_exp_dec = (bvl_exp_dec' ## I) o num_tree_dec`;;

(* bvi_exp_dec, which the next block uses, is made by ML code of the source;
   this is its definition *)
let bvi_exp_dec_def = new_definition
  `bvi_exp_dec = (bvi_exp_dec' ## I) o num_tree_dec`;;

(* bvl_to_bvi_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let bvl_to_bvi_config_dec_def = new_definition
  `bvl_to_bvi_config_dec (x:num list) = (##)
  (\((p1:num),(p1':num),(p1'':bool),(p16:num),(p15:num),(p14:num),(p13:bool),
  (p12:bool),(p11:(num#bvl_exp) spt),(p2:(num#bvi_exp) spt)). ?_config
  recordtype p1 p1' p1'' p16 p15 p14 p13 p12 p11 p2) I (prod_dec num_dec
  (prod_dec num_dec (prod_dec bool_dec (prod_dec num_dec (prod_dec num_dec
  (prod_dec num_dec (prod_dec bool_dec (prod_dec bool_dec (prod_dec (spt_dec
  (prod_dec num_dec bvl_exp_dec)) (spt_dec (prod_dec num_dec
  bvi_exp_dec)))))))))) x)`;;

(* data_to_word_gc_kind_dec', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let data_to_word_gc_kind_dec'_def = new_specification
  ["data_to_word_gc_kind_dec'"] (prove
 (`?(data_to_word_gc_kind_dec'':num_tree->gc_kind). !(n:num) (xs:num_tree
  list). data_to_word_gc_kind_dec'' (Tree n xs) = (if n = 0 then
  data_to_word_None else (if n = 1 then data_to_word_Simple else
  data_to_word_Generational (num_tree_enc_dec_list_dec' num_dec'
  (num_tree_enc_dec_nth 0 xs))))`,
  CHEAT_TAC));;

(* data_to_word_gc_kind_dec, which the next block uses, is made by ML code
   of the source; this is its definition *)
let data_to_word_gc_kind_dec_def = new_definition
  `data_to_word_gc_kind_dec = (data_to_word_gc_kind_dec' ## I) o
    num_tree_dec`;;

(* data_to_word_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let data_to_word_config_dec_def = new_definition
  `data_to_word_config_dec (x:num list) = (##)
  (\((p1:num),(p1':num),(p1'':num),(p17:num),(p16:bool),(p15:bool),(p14:bool)
  ,(p13:bool),(p12:bool),(p11:bool),(p2:gc_kind)). ?_config recordtype p1 p1'
  p1'' p17 p16 p15 p14 p13 p12 p11 p2) I (prod_dec num_dec (prod_dec num_dec
  (prod_dec num_dec (prod_dec num_dec (prod_dec bool_dec (prod_dec bool_dec
  (prod_dec bool_dec (prod_dec bool_dec (prod_dec bool_dec (prod_dec bool_dec
  data_to_word_gc_kind_dec))))))))) x)`;;

(* word_to_word_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let word_to_word_config_dec_def = new_definition
  `word_to_word_config_dec (x:num list) = (##) (\((p1:num),(p2:((num spt)
  option) list)). ?_config recordtype p1 p2) I (prod_dec num_dec (list_dec
  (option_dec (spt_dec num_dec))) x)`;;

(* word_to_stack_config_dec, which the next block uses, is made by ML code
   of the source; this is its definition *)
let word_to_stack_config_dec_def = new_definition
  `word_to_stack_config_dec (x:num list) = (##) (\((p1:num),(p2:num spt)).
  ?_config recordtype p1 p2) I (prod_dec num_dec (spt_dec num_dec) x)`;;

(* stack_to_lab_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let stack_to_lab_config_dec_def = new_definition
  `stack_to_lab_config_dec (x:num list) = (##) (\((p1:num
  spt),(p1':bool),(p2:bool)). ?_config recordtype p1 p1' p2) I (prod_dec
  (spt_dec num_dec) (prod_dec bool_dec bool_dec) x)`;;

(* ffi_shmem_op_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ffi_shmem_op_dec'_def = new_specification ["ffi_shmem_op_dec'"] (prove
 (`?(ffi_shmem_op_dec'':num_tree->shmem_op). !(n:num) (xs:num_tree list).
  ffi_shmem_op_dec'' (Tree n xs) = (if n = 0 then MappedRead else
  MappedWrite)`,
  CHEAT_TAC));;

(* ffi_ffiname_dec', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ffi_ffiname_dec'_def = new_specification ["ffi_ffiname_dec'"] (prove
 (`?(ffi_ffiname_dec'':num_tree->ffiname). !(n:num) (xs:num_tree list).
  ffi_ffiname_dec'' (Tree n xs) = (if n = 0 then ffi_ExtCall
  (backend_enc_dec_mlstring_dec' (num_tree_enc_dec_nth 0 xs)) else
  ffi_SharedMem (ffi_shmem_op_dec' (num_tree_enc_dec_nth 0 xs)))`,
  CHEAT_TAC));;

(* ffi_ffiname_dec, which the next block uses, is made by ML code of the
   source; this is its definition *)
let ffi_ffiname_dec_def = new_definition
  `ffi_ffiname_dec = (ffi_ffiname_dec' ## I) o num_tree_dec`;;

(* lab_to_target_shmem_info_num_dec, which the next block uses, is made by
   ML code of the source; this is its definition *)
let lab_to_target_shmem_info_num_dec_def = new_definition
  `lab_to_target_shmem_info_num_dec (x:num list) = (##) (\((p1:num),(p1':8
  word),(p1'':num),(p12:num),(p11:num),(p2:num)). ?_shmem_info_num recordtype
  p1 p1' p1'' p12 p11 p2) I (prod_dec num_dec (prod_dec word_dec (prod_dec
  num_dec (prod_dec num_dec (prod_dec num_dec num_dec)))) x)`;;

(* lab_to_target_config_dec, which the next block uses, is made by ML code
   of the source; this is its definition *)
let lab_to_target_config_dec_def = new_definition
  `lab_to_target_config_dec (x:num list) = (##) (\((p1:(num spt)
  spt),(p1':(num#num#num) list),(p1'':num),(p13:num),(p12:(ffiname list)
  option),(p11:shmem_info_num list),(p2:num)). ?_config recordtype p1 p1'
  p1'' p13 p12 p11 p2) I (prod_dec (spt_dec (spt_dec num_dec)) (prod_dec
  (list_dec (prod_dec num_dec (prod_dec num_dec num_dec))) (prod_dec num_dec
  (prod_dec num_dec (prod_dec (option_dec (list_dec ffi_ffiname_dec))
  (prod_dec (list_dec lab_to_target_shmem_info_num_dec) num_dec))))) x)`;;

(* presLang_tap_config_dec', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let presLang_tap_config_dec'_def = new_specification
  ["presLang_tap_config_dec'"] (prove
 (`?(presLang_tap_config_dec'':num_tree->tap_config). !(n:num) (xs:num_tree
  list). presLang_tap_config_dec'' (Tree n xs) = ?_tap_config recordtype
  (bool_dec' (num_tree_enc_dec_nth 0 xs))`,
  CHEAT_TAC));;

(* presLang_tap_config_dec, which the next block uses, is made by ML code of
   the source; this is its definition *)
let presLang_tap_config_dec_def = new_definition
  `presLang_tap_config_dec = (presLang_tap_config_dec' ## I) o num_tree_dec`;;

(* backend_config_dec, which the next block uses, is made by ML code of the
   source; this is its definition *)
let backend_config_dec_def = new_definition
  `backend_config_dec (x:num list) = (##)
  (\((p1:source_to_flat_config),(p1':clos_to_bvl_config),
  (p1'':bvl_to_bvi_config),(p17:data_to_word_config),
  (p16:word_to_word_config),(p15:word_to_stack_config),
  (p14:stack_to_lab_config),(p13:lab_to_target_config),(p12:(mlstring#num
  #num) list),(p11:tap_config),(p2:mlstring list)). ?_config recordtype p1
  p1' p1'' p17 p16 p15 p14 p13 p12 p11 p2) I (prod_dec
  source_to_flat_config_dec (prod_dec clos_to_bvl_config_dec (prod_dec
  bvl_to_bvi_config_dec (prod_dec data_to_word_config_dec (prod_dec
  word_to_word_config_dec (prod_dec word_to_stack_config_dec (prod_dec
  stack_to_lab_config_dec (prod_dec lab_to_target_config_dec (prod_dec
  (list_dec (prod_dec mlstring_dec (prod_dec num_dec num_dec))) (prod_dec
  presLang_tap_config_dec (list_dec mlstring_dec)))))))))) x)`;;

(* source_to_flat_next_indices_enc, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_next_indices_enc_def = new_definition
  `source_to_flat_next_indices_enc (x:next_indices) = misc_Append (num_enc
  (next_indices_vidx x)) (misc_Append (num_enc (next_indices_tidx x))
  (num_enc (next_indices_eidx x)))`;;

(* source_to_flat_var_name_enc', which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let source_to_flat_var_name_enc'_def = new_specification
  ["source_to_flat_var_name_enc'"] (prove
 (`?(source_to_flat_var_name_enc'':var_name->num_tree). (!(v0:tra) (v11:num).
  source_to_flat_var_name_enc'' (source_to_flat_Glob v0 v11) = Tree 0
  [backend_common_tra_enc' v0; num_enc' v11]) /\ (!(v0:tra) (v1:mlstring).
  source_to_flat_var_name_enc'' (source_to_flat_Local v0 v1) = Tree 1
  [backend_common_tra_enc' v0; num_tree_enc_dec_mlstring_enc' v1])`,
  CHEAT_TAC));;

(* source_to_flat_var_name_enc, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_var_name_enc_def = new_definition
  `source_to_flat_var_name_enc = num_tree_enc o source_to_flat_var_name_enc'`;;

(* source_to_flat_environment_enc, which the next block uses, is made by ML
   code of the source; this is its definition *)
let source_to_flat_environment_enc_def = new_definition
  `source_to_flat_environment_enc (x:source_to_flat_environment) =
  misc_Append (namespace_enc (prod_enc num_enc (option_enc (prod_enc num_enc
  (list_enc (prod_enc num_enc num_enc))))) (source_to_flat_environment_c x))
  (namespace_enc source_to_flat_var_name_enc (source_to_flat_environment_v
  x))`;;

(* flat_pattern_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let flat_pattern_config_enc_def = new_definition
  `flat_pattern_config_enc (x:flat_pattern_config) = num_enc
  (flat_pattern_config_pat_heuristic x)`;;

(* source_to_flat_environment_store_enc, which the next block uses, is made
   by ML code of the source; this is its definition *)
let source_to_flat_environment_store_enc_def = new_definition
  `source_to_flat_environment_store_enc (x:environment_store) = misc_Append
  (num_enc (environment_store_next x)) (spt_enc (spt_enc
  source_to_flat_environment_enc) (environment_store_env_gens x))`;;

(* source_to_flat_config_enc, which the next block uses, is made by ML code
   of the source; this is its definition *)
let source_to_flat_config_enc_def = new_definition
  `source_to_flat_config_enc (x:source_to_flat_config) = misc_Append
  (source_to_flat_next_indices_enc (source_to_flat_config_next x))
  (misc_Append (source_to_flat_environment_enc (source_to_flat_config_mod_env
  x)) (misc_Append (flat_pattern_config_enc
  (source_to_flat_config_pattern_cfg x))
  (source_to_flat_environment_store_enc (source_to_flat_config_envs x))))`;;

(* clos_known_val_approx_enc, which the next block uses, is made by ML code
   of the source; this is its definition *)
let clos_known_val_approx_enc_def = new_definition
  `clos_known_val_approx_enc = num_tree_enc o clos_known_val_approx_enc'`;;

(* clos_known_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let clos_known_config_enc_def = new_definition
  `clos_known_config_enc (x:clos_known_config) = misc_Append (num_enc
  (clos_known_config_inline_max_body_size x)) (misc_Append (num_enc
  (clos_known_config_inline_factor x)) (misc_Append (num_enc
  (clos_known_config_initial_inline_factor x)) (spt_enc
  clos_known_val_approx_enc (clos_known_config_val_approx_spt x))))`;;

(* closLang_exp_enc, which the next block uses, is made by ML code of the
   source; this is its definition *)
let closLang_exp_enc_def = new_definition
  `closLang_exp_enc = num_tree_enc o closLang_exp_enc'`;;

(* clos_to_bvl_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let clos_to_bvl_config_enc_def = new_definition
  `clos_to_bvl_config_enc (x:clos_to_bvl_config) = misc_Append (num_enc
  (clos_to_bvl_config_next_loc x)) (misc_Append (num_enc
  (clos_to_bvl_config_start x)) (misc_Append (bool_enc
  (clos_to_bvl_config_do_mti x)) (misc_Append (option_enc
  clos_known_config_enc (clos_to_bvl_config_known_conf x)) (misc_Append
  (bool_enc (clos_to_bvl_config_do_call x)) (misc_Append (prod_enc (spt_enc
  unit_enc) (list_enc (prod_enc num_enc (prod_enc num_enc closLang_exp_enc)))
  (clos_to_bvl_config_call_state x)) (num_enc (clos_to_bvl_config_max_app
  x)))))))`;;

(* bvl_exp_enc, which the next block uses, is made by ML code of the source;
   this is its definition *)
let bvl_exp_enc_def = new_definition
  `bvl_exp_enc = num_tree_enc o bvl_exp_enc'`;;

(* bvi_exp_enc, which the next block uses, is made by ML code of the source;
   this is its definition *)
let bvi_exp_enc_def = new_definition
  `bvi_exp_enc = num_tree_enc o bvi_exp_enc'`;;

(* bvl_to_bvi_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let bvl_to_bvi_config_enc_def = new_definition
  `bvl_to_bvi_config_enc (x:bvl_to_bvi_config) = misc_Append (num_enc
  (bvl_to_bvi_config_inline_size_limit x)) (misc_Append (num_enc
  (bvl_to_bvi_config_exp_cut x)) (misc_Append (bool_enc
  (bvl_to_bvi_config_split_main_at_seq x)) (misc_Append (num_enc
  (bvl_to_bvi_config_next_name1 x)) (misc_Append (num_enc
  (bvl_to_bvi_config_next_name2 x)) (misc_Append (num_enc
  (bvl_to_bvi_config_next_name3 x)) (misc_Append (bool_enc
  (bvl_to_bvi_config_do_tailrec x)) (misc_Append (bool_enc
  (bvl_to_bvi_config_do_tmc x)) (misc_Append (spt_enc (prod_enc num_enc
  bvl_exp_enc) (bvl_to_bvi_config_inlines x)) (spt_enc (prod_enc num_enc
  bvi_exp_enc) (bvl_to_bvi_config_bvi_inlines x))))))))))`;;

(* data_to_word_gc_kind_enc', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let data_to_word_gc_kind_enc'_def = new_specification
  ["data_to_word_gc_kind_enc'"] (prove
 (`?(data_to_word_gc_kind_enc'':gc_kind->num_tree).
  data_to_word_gc_kind_enc'' data_to_word_None = Tree 0 []
  /\ data_to_word_gc_kind_enc'' data_to_word_Simple = Tree 1 [] /\ (!(v0:num
  list). data_to_word_gc_kind_enc'' (data_to_word_Generational v0) = Tree 2
  [list_enc' num_enc' v0])`,
  CHEAT_TAC));;

(* data_to_word_gc_kind_enc, which the next block uses, is made by ML code
   of the source; this is its definition *)
let data_to_word_gc_kind_enc_def = new_definition
  `data_to_word_gc_kind_enc = num_tree_enc o data_to_word_gc_kind_enc'`;;

(* data_to_word_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let data_to_word_config_enc_def = new_definition
  `data_to_word_config_enc (x:data_to_word_config) = misc_Append (num_enc
  (data_to_word_config_tag_bits x)) (misc_Append (num_enc
  (data_to_word_config_len_bits x)) (misc_Append (num_enc
  (data_to_word_config_pad_bits x)) (misc_Append (num_enc
  (data_to_word_config_len_size x)) (misc_Append (bool_enc
  (data_to_word_config_has_div x)) (misc_Append (bool_enc
  (data_to_word_config_has_longdiv x)) (misc_Append (bool_enc
  (data_to_word_config_has_fp_ops x)) (misc_Append (bool_enc
  (data_to_word_config_has_fp_tern x)) (misc_Append (bool_enc
  (data_to_word_config_be x)) (misc_Append (bool_enc
  (data_to_word_config_call_empty_ffi x)) (data_to_word_gc_kind_enc
  (data_to_word_config_gc_kind x)))))))))))`;;

(* word_to_word_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let word_to_word_config_enc_def = new_definition
  `word_to_word_config_enc (x:word_to_word_config) = misc_Append (num_enc
  (word_to_word_config_reg_alg x)) (list_enc (option_enc (spt_enc num_enc))
  (word_to_word_config_col_oracle x))`;;

(* word_to_stack_config_enc, which the next block uses, is made by ML code
   of the source; this is its definition *)
let word_to_stack_config_enc_def = new_definition
  `word_to_stack_config_enc (x:word_to_stack_config) = misc_Append (num_enc
  (word_to_stack_config_bitmaps_length x)) (spt_enc num_enc
  (word_to_stack_config_stack_frame_size x))`;;

(* stack_to_lab_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let stack_to_lab_config_enc_def = new_definition
  `stack_to_lab_config_enc (x:stack_to_lab_config) = misc_Append (spt_enc
  num_enc (stack_to_lab_config_reg_names x)) (misc_Append (bool_enc
  (stack_to_lab_config_jump x)) (bool_enc (stack_to_lab_config_perf_calls
  x)))`;;

(* ffi_shmem_op_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ffi_shmem_op_enc'_def = new_specification ["ffi_shmem_op_enc'"] (prove
 (`?(ffi_shmem_op_enc'':shmem_op->num_tree). ffi_shmem_op_enc'' MappedRead =
  Tree 0 [] /\ ffi_shmem_op_enc'' MappedWrite = Tree 1 []`,
  CHEAT_TAC));;

(* ffi_ffiname_enc', which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let ffi_ffiname_enc'_def = new_specification ["ffi_ffiname_enc'"] (prove
 (`?(ffi_ffiname_enc'':ffiname->num_tree). (!(v01:mlstring).
  ffi_ffiname_enc'' (ffi_ExtCall v01) = Tree 0 [backend_enc_dec_mlstring_enc'
  v01]) /\ (!(v0:shmem_op). ffi_ffiname_enc'' (ffi_SharedMem v0) = Tree 1
  [ffi_shmem_op_enc' v0])`,
  CHEAT_TAC));;

(* ffi_ffiname_enc, which the next block uses, is made by ML code of the
   source; this is its definition *)
let ffi_ffiname_enc_def = new_definition
  `ffi_ffiname_enc = num_tree_enc o ffi_ffiname_enc'`;;

(* lab_to_target_shmem_info_num_enc, which the next block uses, is made by
   ML code of the source; this is its definition *)
let lab_to_target_shmem_info_num_enc_def = new_definition
  `lab_to_target_shmem_info_num_enc (x:shmem_info_num) = misc_Append (num_enc
  (shmem_info_num_entry_pc x)) (misc_Append (word_enc (shmem_info_num_nbytes
  x)) (misc_Append (num_enc (shmem_info_num_addr_reg x)) (misc_Append
  (num_enc (shmem_info_num_addr_off x)) (misc_Append (num_enc
  (shmem_info_num_reg x)) (num_enc (shmem_info_num_exit_pc x))))))`;;

(* lab_to_target_config_enc, which the next block uses, is made by ML code
   of the source; this is its definition *)
let lab_to_target_config_enc_def = new_definition
  `lab_to_target_config_enc (x:lab_to_target_config) = misc_Append (spt_enc
  (spt_enc num_enc) (lab_to_target_config_labels x)) (misc_Append (list_enc
  (prod_enc num_enc (prod_enc num_enc num_enc))
  (lab_to_target_config_sec_pos_len x)) (misc_Append (num_enc
  (lab_to_target_config_pos x)) (misc_Append (num_enc
  (lab_to_target_config_init_clock x)) (misc_Append (option_enc (list_enc
  ffi_ffiname_enc) (lab_to_target_config_ffi_names x)) (misc_Append (list_enc
  lab_to_target_shmem_info_num_enc (lab_to_target_config_shmem_extra x))
  (num_enc (lab_to_target_config_hash_size x)))))))`;;

(* presLang_tap_config_enc', which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let presLang_tap_config_enc'_def = new_specification
  ["presLang_tap_config_enc'"] (prove
 (`?(presLang_tap_config_enc'':tap_config->num_tree). !(v0:bool).
  presLang_tap_config_enc'' (?_tap_config recordtype v0) = Tree 0 [bool_enc'
  v0]`,
  CHEAT_TAC));;

(* presLang_tap_config_enc, which the next block uses, is made by ML code of
   the source; this is its definition *)
let presLang_tap_config_enc_def = new_definition
  `presLang_tap_config_enc = num_tree_enc o presLang_tap_config_enc'`;;

(* backend_config_enc, which the next block uses, is made by ML code of the
   source; this is its definition *)
let backend_config_enc_def = new_definition
  `backend_config_enc (x:backend_config) = misc_Append
  (source_to_flat_config_enc (backend_config_source_conf x)) (misc_Append
  (clos_to_bvl_config_enc (backend_config_clos_conf x)) (misc_Append
  (bvl_to_bvi_config_enc (backend_config_bvl_conf x)) (misc_Append
  (data_to_word_config_enc (backend_config_data_conf x)) (misc_Append
  (word_to_word_config_enc (backend_config_word_to_word_conf x)) (misc_Append
  (word_to_stack_config_enc (backend_config_word_conf x)) (misc_Append
  (stack_to_lab_config_enc (backend_config_stack_conf x)) (misc_Append
  (lab_to_target_config_enc (backend_config_lab_conf x)) (misc_Append
  (list_enc (prod_enc mlstring_enc (prod_enc num_enc num_enc))
  (backend_config_symbols x)) (misc_Append (presLang_tap_config_enc
  (backend_config_tap_conf x)) (list_enc mlstring_enc
  (backend_config_exported x)))))))))))`;;

(* HOL4 backend_enc_decScript.sml:517-520: HOL4 computes this statement *)
let config_dec_thm = prove
 (`!(c:backend_config). backend_config_dec (append (backend_config_enc c)) =
  (c,[])`,
  CHEAT_TAC);;

(* top level *)

let encode_backend_config_def = new_definition
  `encode_backend_config c =
     (rev_nums_to_chars (append_rev (backend_config_enc c) []) "":char
       list)`;;

let decode_backend_config_def = new_definition
  `decode_backend_config s = FST (backend_config_dec (chars_to_nums s))`;;

let encode_backend_config_thm = prove
 (`decode_backend_config (encode_backend_config c) = c`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
