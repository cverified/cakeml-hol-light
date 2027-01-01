(* ======================================================== *)
(*  bviProps: ported from HOL4's
    compiler/backend/semantics/bviPropsScript.sml
    A proof theory about bvi.ml, with 6 definitions and 82 theorems.
    Needed by 6 files of the port.  *)
(* ======================================================== *)

(*
  Properties about BVI and its semantics
*)

needs "basis/pure/mlstring.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvi.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/bviSem.ml";;
needs "compiler/backend/semantics/bvlProps.ml";;
needs "compiler/backend/semantics/bvlSem.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "bviProps"
  ["backendProps"; "bviSem"; "bvlProps"];;

let _ = do_list hide_constant ["error"; "exps"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;

(* initial_state_simp *)
let bviProps_initial_state_simp = prove
 (`bviSem_state_code
      (bviSem_initial_state f c co cc k) = c /\ bviSem_state_ffi
      (bviSem_initial_state f c co cc k) = f /\ bviSem_state_clock
      (bviSem_initial_state f c co cc k) = k /\ bviSem_state_compile
      (bviSem_initial_state f c co cc k) = cc /\ bviSem_state_compile_oracle
      (bviSem_initial_state f c co cc k) = co /\ bviSem_state_refs
      (bviSem_initial_state f c co cc k) = FEMPTY /\ bviSem_state_global
      (bviSem_initial_state f c co cc k) = NONE`,
  CHEAT_TAC);;
add_simp bviProps_initial_state_simp;;

(* initial_state_with_simp *)
let bviProps_initial_state_with_simp = prove
 (`bviSem_state_clock_fupd (K k1)
      (bviSem_initial_state f c co cc k) = bviSem_initial_state f c co cc k1
        /\ bviSem_state_code_fupd (K c1)
      (bviSem_initial_state f c co cc k) = bviSem_initial_state f c1 co cc
        k`,
  CHEAT_TAC);;
add_simp bviProps_initial_state_with_simp;;

let bvl_to_bvi_id = prove
 (`bvl_to_bvi (bvi_to_bvl s) s = s`,
  CHEAT_TAC);;

let bvl_to_bvi_with_refs = prove
 (`bvl_to_bvi (bvlSem_state_refs_fupd (K y) x) z = bviSem_state_refs_fupd (K
  y) (bvl_to_bvi x z)`,
  CHEAT_TAC);;

let bvl_to_bvi_with_clock = prove
 (`bvl_to_bvi (bvlSem_state_clock_fupd (K y) x) z = bviSem_state_clock_fupd
  (K y) (bvl_to_bvi x z)`,
  CHEAT_TAC);;

let bvl_to_bvi_with_ffi = prove
 (`bvl_to_bvi (bvlSem_state_ffi_fupd (K y) x) z = bviSem_state_ffi_fupd (K y)
  (bvl_to_bvi x z)`,
  CHEAT_TAC);;

let bvl_to_bvi_code = prove
 (`bviSem_state_code
      (bvl_to_bvi x y) = bviSem_state_code y`,
  CHEAT_TAC);;
add_simp bvl_to_bvi_code;;

let bvl_to_bvi_clock = prove
 (`bviSem_state_clock
      (bvl_to_bvi x y) = bvlSem_state_clock x`,
  CHEAT_TAC);;
add_simp bvl_to_bvi_clock;;

let bvi_to_bvl_refs = prove
 (`bvlSem_state_refs
      (bvi_to_bvl x) = bviSem_state_refs x`,
  CHEAT_TAC);;
add_simp bvi_to_bvl_refs;;

let bvi_to_bvl_code = prove
 (`bvlSem_state_code
      (bvi_to_bvl x) = sptree_map (K ARB) (bviSem_state_code x)`,
  CHEAT_TAC);;
add_simp bvi_to_bvl_code;;

let bvi_to_bvl_clock = prove
 (`bvlSem_state_clock
      (bvi_to_bvl x) = bviSem_state_clock x`,
  CHEAT_TAC);;
add_simp bvi_to_bvl_clock;;

let bvi_to_bvl_ffi = prove
 (`bvlSem_state_ffi
      (bvi_to_bvl x) = bviSem_state_ffi x`,
  CHEAT_TAC);;
add_simp bvi_to_bvl_ffi;;

let bvi_to_bvl_to_bvi_with_ffi = prove
 (`bvl_to_bvi (bvlSem_state_ffi_fupd (K f) (bvi_to_bvl x)) x =
  bviSem_state_ffi_fupd (K f) x`,
  CHEAT_TAC);;

let domain_bvi_to_bvl_code = prove
 (`sptree_domain (bvlSem_state_code (bvi_to_bvl s)) = sptree_domain
  (bviSem_state_code s)`,
  CHEAT_TAC);;
add_simp domain_bvi_to_bvl_code;;

(* HOL4 bviPropsScript.sml:103-108: ML code, not ported *)

(* [local] *)
let pair_case_elim = prove
 (`pair_CASE p f <=> (?x y. p = (x,y) /\ f x y)`,
  CHEAT_TAC);;

(* HOL4 bviPropsScript.sml:116-119: HOL4 computes this statement *)
let case_elim_thms = prove
 (`((match (p:'a#'b) with (y1,y2) -> (f5:'a->'b->bool) y1 y2) <=> (?(x4:'a)
  (y:'b). p = (x4,y) /\ f5 x4 y)) /\ ((match (x3:'a list) with [] -> (v:bool)
  | (CONS y1 y2) -> (f4:'a->'a list->bool) y1 y2) <=> x3 = [] /\ v \/
  (?(h:'a) (t:'a list). x3 = CONS h t /\ f4 h t)) /\ ((match (x2:'a option)
  with NONE -> v | SOME y1 -> (f3:'a->bool) y1) <=> x2 = NONE /\ v \/
  (?(x':'a). x2 = SOME x' /\ f3 x')) /\ ((match
  (x1:('a,'b)semanticPrimitives_result) with Rval y1 -> f3 y1 | Rerr y1 ->
  (f11:'b error_result->bool) y1) <=> (?(a:'a). x1 = Rval a /\ f3 a) \/
  (?(e:'b error_result). x1 = Rerr e /\ f11 e)) /\ ((match (x:'ffi
  ffi_ffi_result) with FFI_return y1 y2 -> (f:'ffi ffi_state->(8 word)
  list->bool) y1 y2 | FFI_final y1 -> (f1:final_event->bool) y1) <=>
  (?(f2:'ffi ffi_state) (l:(8 word) list). x = FFI_return f2 l /\ f f2 l) \/
  (?(f':final_event). x = FFI_final f' /\ f1 f'))`,
  CHEAT_TAC);;

(* HOL4 bviPropsScript.sml:121-125: HOL4 computes this statement *)
(* case_eq_thms *)
let bviProps_case_eq_thms = prove
 (`((match (x20:bvi_exp) with bvi_Var y1 -> (f20:num->'a) y1 | bvi_If y1 y2
  y3 -> (f117:bvi_exp->bvi_exp->bvi_exp->'a) y1 y2 y3 | bvi_Let y1 y2 ->
  (f216:bvi_exp list->bvi_exp->'a) y1 y2 | bvi_Raise y1 -> (f35:bvi_exp->'a)
  y1 | bvi_Tick y1 -> (f45:bvi_exp->'a) y1 | bvi_Call y1 y2 y3 y4 ->
  (f53:num->num option->bvi_exp list->bvi_exp option->'a) y1 y2 y3 y4 |
  bvi_Force y1 y2 -> (f63:num->num->'a) y1 y2 | bvi_Op y1 y2 ->
  (f73:clos_op->bvi_exp list->'a) y1 y2 | bvi_LetCall y1 y2 y3 y4 y5 ->
  (f81:num->num->num->bvi_exp list->bvi_exp->'a) y1 y2 y3 y4 y5 | bvi_Return
  y1 -> (f91:bvi_exp list->'a) y1) = (v:'a) <=> (?(n:num). x20 = bvi_Var n
  /\ f20 n = v) \/ (?(e2:bvi_exp) (e0:bvi_exp) (e1:bvi_exp). x20 = bvi_If e2
  e0 e1 /\ f117 e2 e0 e1 = v) \/ (?(l5:bvi_exp list) (e2:bvi_exp). x20 =
  bvi_Let l5 e2 /\ f216 l5 e2 = v) \/ (?(e2:bvi_exp). x20 = bvi_Raise e2
  /\ f35 e2 = v) \/ (?(e2:bvi_exp). x20 = bvi_Tick e2 /\ f45 e2 = v) \/
  (?(n:num) (o0:num option) (l5:bvi_exp list) (o3:bvi_exp option). x20 =
  bvi_Call n o0 l5 o3 /\ f53 n o0 l5 o3 = v) \/ (?(n:num) (n0:num). x20 =
  bvi_Force n n0 /\ f63 n n0 = v) \/ (?(o2:clos_op) (l5:bvi_exp list). x20 =
  bvi_Op o2 l5 /\ f73 o2 l5 = v) \/ (?(n1:num) (n0:num) (n:num) (l5:bvi_exp
  list) (e2:bvi_exp). x20 = bvi_LetCall n1 n0 n l5 e2 /\ f81 n1 n0 n l5 e2 =
  v) \/ (?(l5:bvi_exp list). x20 = bvi_Return l5 /\ f91 l5 = v)) /\ ((match
  (x19:exn_or_ret) with bviSem_Exn y1 -> (f30:bvlSem_v->'a) y1 | bviSem_Ret
  y1 -> (f116:bvlSem_v list->'a) y1) = v <=> (?(v21:bvlSem_v). x19 =
  bviSem_Exn v21 /\ f30 v21 = v) \/ (?(l3:bvlSem_v list). x19 = bviSem_Ret l3
  /\ f116 l3 = v)) /\ ((if (x18:bool) then (t1:'a) else (t2:'a)) = v <=> (x18
  <=> T) /\ t1 = v \/ (x18 <=> F) /\ t2 = v) /\ ((match (p:'b#'c) with
  (y1,y2) -> (f29:'b->'c->'a) y1 y2) = v <=> (?(x17:'b) (y1:'c). p = (x17,y1)
  /\ f29 x17 y1 = v)) /\ ((match (x16:eq_result) with Eq_val y1 ->
  (f23:bool->'a) y1 | Eq_type_error -> v) = (v':'a) <=> (?(b:bool). x16 =
  Eq_val b /\ f23 b = v') \/ x16 = Eq_type_error /\ v = v') /\ ((match
  (x15:const_part) with clos_Con y1 y2 -> (f28:num->num list->'a) y1 y2 |
  clos_Int y1 -> (f115:int->'a) y1 | clos_Str y1 -> (f215:mlstring->'a) y1 |
  clos_W64 y1 -> (f34:64 word->'a) y1) = v <=> (?(n:num) (l4:num list). x15 =
  clos_Con n l4 /\ f28 n l4 = v) \/ (?(i:int). x15 = clos_Int i /\ f115 i =
  v) \/ (?(m1:mlstring). x15 = clos_Str m1 /\ f215 m1 = v) \/ (?(c2:64 word).
  x15 = clos_W64 c2 /\ f34 c2 = v)) /\ ((match (x14:word_size) with ast_W8 ->
  (v0:'a) | ast_W64 -> (v1:'a)) = v <=> x14 = ast_W8 /\ v0 = v \/ x14 =
  ast_W64 /\ v1 = v) /\ ((match (x13:('a,'b)semanticPrimitives_result) with
  Rval y1 -> (f24:'a->'c) y1 | Rerr y1 -> (f114:'b error_result->'c) y1) =
  (v18:'c) <=> (?(a:'a). x13 = Rval a /\ f24 a = v18) \/ (?(e:'b
  error_result). x13 = Rerr e /\ f114 e = v18)) /\ ((match (x12:'a
  error_result) with Rraise y1 -> (f26:'a->'b) y1 | Rabort y1 ->
  (f113:semanticPrimitives_abort->'b) y1) = (v19:'b) <=> (?(a:'a). x12 =
  Rraise a /\ f26 a = v19) \/ (?(a1:semanticPrimitives_abort). x12 = Rabort
  a1 /\ f113 a1 = v19)) /\ ((match (x11:bvlSem_v) with bvlSem_Number y1 ->
  (f22:int->'a) y1 | bvlSem_Word64 y1 -> (f112:64 word->'a) y1 | bvlSem_Block
  y1 y2 -> (f214:num->bvlSem_v list->'a) y1 y2 | bvlSem_CodePtr y1 ->
  (f3:num->'a) y1 | bvlSem_RefPtr y1 y2 -> (f44:bool->num->'a) y1 y2) = v <=>
  (?(i:int). x11 = bvlSem_Number i /\ f22 i = v) \/ (?(c2:64 word). x11 =
  bvlSem_Word64 c2 /\ f112 c2 = v) \/ (?(n:num) (l3:bvlSem_v list). x11 =
  bvlSem_Block n l3 /\ f214 n l3 = v) \/ (?(n:num). x11 = bvlSem_CodePtr n
  /\ f3 n = v) \/ (?(b:bool) (n:num). x11 = bvlSem_RefPtr b n /\ f44 b n =
  v)) /\ ((match (x10:'a bvlSem_ref) with bvlSem_ValueArray y1 -> (f27:'a
  list->'b) y1 | bvlSem_ByteArray y1 y2 -> (f111:bool->(8 word) list->'b) y1
  y2 | bvlSem_Thunk y1 y2 -> (f213:thunk_mode->'a->'b) y1 y2 |
  bvlSem_MutBlock y1 y2 y3 y4 y5 -> (f33:num->bool->'a list->'a->'a list->'b)
  y1 y2 y3 y4 y5) = v19 <=> (?(l2:'a list). x10 = bvlSem_ValueArray l2 /\ f27
  l2 = v19) \/ (?(b:bool) (l:(8 word) list). x10 = bvlSem_ByteArray b l
  /\ f111 b l = v19) \/ (?(t4:thunk_mode) (a:'a). x10 = bvlSem_Thunk t4 a
  /\ f213 t4 a = v19) \/ (?(n:num) (b:bool) (l2:'a list) (a:'a) (l0:'a list).
  x10 = bvlSem_MutBlock n b l2 a l0 /\ f33 n b l2 a l0 = v19)) /\ ((match
  (x9:'a option) with NONE -> v19 | SOME y1 -> f26 y1) = (v20:'b) <=> x9 =
  NONE /\ v19 = v20 \/ (?(a:'a). x9 = SOME a /\ f26 a = v20)) /\ ((match
  (x8:'a list) with [] -> v19 | (CONS y1 y2) -> (f25:'a->'a list->'b) y1 y2)
  = v20 <=> x8 = [] /\ v19 = v20 \/ (?(a:'a) (l2:'a list). x8 = CONS a l2
  /\ f25 a l2 = v20)) /\ ((match (x7:'a+'b) with INL y1 -> f24 y1 | INR y1 ->
  (f110:'b->'c) y1) = v18 <=> (?(x':'a). x7 = INL x' /\ f24 x' = v18) \/
  (?(y:'b). x7 = INR y /\ f110 y = v18)) /\ ((match (x6:clos_op) with
  clos_Label y1 -> f20 y1 | clos_FFI y1 -> (f19:mlstring->'a) y1 | clos_IntOp
  y1 -> (f212:clos_int_op->'a) y1 | clos_WordOp y1 -> (f32:clos_word_op->'a)
  y1 | clos_BlockOp y1 -> (f43:block_op->'a) y1 | clos_GlobOp y1 ->
  (f52:glob_op->'a) y1 | clos_MemOp y1 -> (f62:clos_mem_op->'a) y1 |
  clos_Install -> v | clos_ThunkOp y1 -> (f72:ast_thunk_op->'a) y1) = v' <=>
  (?(n:num). x6 = clos_Label n /\ f20 n = v') \/ (?(m1:mlstring). x6 =
  clos_FFI m1 /\ f19 m1 = v') \/ (?(i1:clos_int_op). x6 = clos_IntOp i1
  /\ f212 i1 = v') \/ (?(w1:clos_word_op). x6 = clos_WordOp w1 /\ f32 w1 =
  v') \/ (?(b1:block_op). x6 = clos_BlockOp b1 /\ f43 b1 = v') \/
  (?(g:glob_op). x6 = clos_GlobOp g /\ f52 g = v') \/ (?(m:clos_mem_op). x6 =
  clos_MemOp m /\ f62 m = v') \/ x6 = clos_Install /\ v = v' \/
  (?(t3:ast_thunk_op). x6 = clos_ThunkOp t3 /\ f72 t3 = v')) /\ ((match
  (x5:clos_mem_op) with clos_Ref -> v | clos_Update -> v1 | clos_El ->
  (v2:'a) | clos_Length -> (v3:'a) | clos_LengthByte -> (v4:'a) |
  clos_RefByte y1 -> f23 y1 | clos_RefArray -> (v5:'a) | clos_DerefByte ->
  (v6:'a) | clos_UpdateByte -> (v7:'a) | clos_ConcatByteVec -> (v8:'a) |
  clos_CopyByte y1 -> (f18:bool->'a) y1 | clos_FromListByte -> (v9:'a) |
  clos_ToListByte -> (v10:'a) | clos_LengthByteVec -> (v11:'a) |
  clos_DerefByteVec -> (v12:'a) | clos_StringCmp y1 y2 ->
  (f211:bool->opb->'a) y1 y2 | clos_XorByte -> (v13:'a) |
  clos_BoundsCheckArray -> (v14:'a) | clos_BoundsCheckByte y1 ->
  (f31:bool->'a) y1 | clos_MutCons y1 y2 -> (f42:num->num->'a) y1 y2 |
  clos_UpdateCons -> (v15:'a) | clos_FinaliseCons -> (v16:'a) | clos_ConfigGC
  -> (v17:'a)) = v' <=> x5 = clos_Ref /\ v = v' \/ x5 = clos_Update /\ v1 =
  v' \/ x5 = clos_El /\ v2 = v' \/ x5 = clos_Length /\ v3 = v' \/ x5 =
  clos_LengthByte /\ v4 = v' \/ (?(b:bool). x5 = clos_RefByte b /\ f23 b =
  v') \/ x5 = clos_RefArray /\ v5 = v' \/ x5 = clos_DerefByte /\ v6 = v' \/
  x5 = clos_UpdateByte /\ v7 = v' \/ x5 = clos_ConcatByteVec /\ v8 = v' \/
  (?(b:bool). x5 = clos_CopyByte b /\ f18 b = v') \/ x5 = clos_FromListByte
  /\ v9 = v' \/ x5 = clos_ToListByte /\ v10 = v' \/ x5 = clos_LengthByteVec
  /\ v11 = v' \/ x5 = clos_DerefByteVec /\ v12 = v' \/ (?(b:bool) (o1:opb).
  x5 = clos_StringCmp b o1 /\ f211 b o1 = v') \/ x5 = clos_XorByte /\ v13 =
  v' \/ x5 = clos_BoundsCheckArray /\ v14 = v' \/ (?(b:bool). x5 =
  clos_BoundsCheckByte b /\ f31 b = v') \/ (?(n:num) (n0:num). x5 =
  clos_MutCons n n0 /\ f42 n n0 = v') \/ x5 = clos_UpdateCons /\ v15 = v' \/
  x5 = clos_FinaliseCons /\ v16 = v' \/ x5 = clos_ConfigGC /\ v17 = v')
  /\ ((match (x4:clos_int_op) with clos_Const y1 -> f22 y1 | clos_Add -> v |
  clos_Sub -> v1 | clos_Mult -> v2 | clos_Div -> v3 | clos_Mod -> v4 |
  clos_Less -> v5 | clos_LessEq -> v6 | clos_Greater -> v7 | clos_GreaterEq
  -> v8 | clos_LessConstSmall y1 -> (f16:num->'a) y1) = v' <=> (?(i:int). x4
  = clos_Const i /\ f22 i = v') \/ x4 = clos_Add /\ v = v' \/ x4 = clos_Sub
  /\ v1 = v' \/ x4 = clos_Mult /\ v2 = v' \/ x4 = clos_Div /\ v3 = v' \/ x4 =
  clos_Mod /\ v4 = v' \/ x4 = clos_Less /\ v5 = v' \/ x4 = clos_LessEq /\ v6
  = v' \/ x4 = clos_Greater /\ v7 = v' \/ x4 = clos_GreaterEq /\ v8 = v' \/
  (?(n:num). x4 = clos_LessConstSmall n /\ f16 n = v')) /\ ((match
  (x3:clos_word_op) with WordOpw y1 y2 -> (f21:word_size->opw->'a) y1 y2 |
  WordShift y1 y2 y3 -> (f17:word_size->ast_shift->num->'a) y1 y2 y3 |
  WordTest y1 y2 -> (f210:word_size->ast_test->'a) y1 y2 | WordFromInt -> v |
  WordToInt -> v1 | WordFromWord y1 -> f31 y1 | FP_cmp y1 -> (f41:fp_cmp->'a)
  y1 | FP_uop y1 -> (f51:fp_uop->'a) y1 | FP_bop y1 -> (f61:fp_bop->'a) y1 |
  FP_top y1 -> (f71:fp_top->'a) y1) = v' <=> (?(w:word_size) (o':opw). x3 =
  WordOpw w o' /\ f21 w o' = v') \/ (?(w:word_size) (s:ast_shift) (n:num). x3
  = WordShift w s n /\ f17 w s n = v') \/ (?(w:word_size) (t:ast_test). x3 =
  WordTest w t /\ f210 w t = v') \/ x3 = WordFromInt /\ v = v' \/ x3 =
  WordToInt /\ v1 = v' \/ (?(b:bool). x3 = WordFromWord b /\ f31 b = v') \/
  (?(f15:fp_cmp). x3 = FP_cmp f15 /\ f41 f15 = v') \/ (?(f14:fp_uop). x3 =
  FP_uop f14 /\ f51 f14 = v') \/ (?(f13:fp_bop). x3 = FP_bop f13 /\ f61 f13 =
  v') \/ (?(f12:fp_top). x3 = FP_top f12 /\ f71 f12 = v')) /\ ((match
  (x2:block_op) with clos_Cons y1 -> f20 y1 | clos_ElemAt y1 -> f16 y1 |
  clos_TagLenEq y1 y2 -> (f2:num->num->'a) y1 y2 | clos_LenEq y1 -> f3 y1 |
  clos_TagEq y1 -> (f4:num->'a) y1 | clos_LengthBlock -> v | clos_BoolTest y1
  -> (f5:ast_test->'a) y1 | clos_BoolNot -> v1 | clos_BoundsCheckBlock -> v2
  | clos_ConsExtend y1 -> (f6:num->'a) y1 | clos_FromList y1 -> (f7:num->'a)
  y1 | clos_ListAppend -> v3 | clos_Constant y1 -> (f8:const->'a) y1 |
  clos_Equal -> v4 | clos_EqualConst y1 -> (f9:const_part->'a) y1 |
  clos_Build y1 -> (f10:const_part list->'a) y1) = v' <=> (?(n:num). x2 =
  clos_Cons n /\ f20 n = v') \/ (?(n:num). x2 = clos_ElemAt n /\ f16 n = v')
  \/ (?(n:num) (n0:num). x2 = clos_TagLenEq n n0 /\ f2 n n0 = v') \/
  (?(n:num). x2 = clos_LenEq n /\ f3 n = v') \/ (?(n:num). x2 = clos_TagEq n
  /\ f4 n = v') \/ x2 = clos_LengthBlock /\ v = v' \/ (?(t:ast_test). x2 =
  clos_BoolTest t /\ f5 t = v') \/ x2 = clos_BoolNot /\ v1 = v' \/ x2 =
  clos_BoundsCheckBlock /\ v2 = v' \/ (?(n:num). x2 = clos_ConsExtend n /\ f6
  n = v') \/ (?(n:num). x2 = clos_FromList n /\ f7 n = v') \/ x2 =
  clos_ListAppend /\ v3 = v' \/ (?(c1:const). x2 = clos_Constant c1 /\ f8 c1
  = v') \/ x2 = clos_Equal /\ v4 = v' \/ (?(c:const_part). x2 =
  clos_EqualConst c /\ f9 c = v') \/ (?(l1:const_part list). x2 = clos_Build
  l1 /\ f10 l1 = v')) /\ ((match (x1:glob_op) with clos_Global y1 -> f20 y1 |
  clos_SetGlobal y1 -> f16 y1 | clos_AllocGlobal -> v | clos_GlobalsPtr -> v1
  | clos_SetGlobalsPtr -> v2) = v' <=> (?(n:num). x1 = clos_Global n /\ f20 n
  = v') \/ (?(n:num). x1 = clos_SetGlobal n /\ f16 n = v') \/ x1 =
  clos_AllocGlobal /\ v = v' \/ x1 = clos_GlobalsPtr /\ v1 = v' \/ x1 =
  clos_SetGlobalsPtr /\ v2 = v') /\ ((match (x:'ffi ffi_ffi_result) with
  FFI_return y1 y2 -> (f:'ffi ffi_state->(8 word) list->'a) y1 y2 | FFI_final
  y1 -> (f1:final_event->'a) y1) = v <=> (?(f11:'ffi ffi_state) (l:(8 word)
  list). x = FFI_return f11 l /\ f f11 l = v) \/ (?(f':final_event). x =
  FFI_final f' /\ f1 f' = v))`,
  CHEAT_TAC);;

(* HOL4 bviPropsScript.sml:127-137: a theorem that HOL4 states as the value
   of an ML expression: evaluate_LENGTH *)

(* HOL4 bviPropsScript.sml:139-140: HOL4 computes this statement *)
(* evaluate_LENGTH *)
let bviProps_evaluate_LENGTH = prove
 (`!(xs:bvi_exp list) (s:bvlSem_v list) (env:('a,'b)bviSem_state). (match
  bviSem_evaluate (xs,s,env) with (v2,s1) -> (match v2 with Rval res ->
  LENGTH xs = LENGTH res | Rerr v7 -> T))`,
  CHEAT_TAC);;

(* evaluate_IMP_LENGTH *)
let bviProps_evaluate_IMP_LENGTH = prove
 (`(bviSem_evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res)`,
  CHEAT_TAC);;

let evaluate_SING_IMP = prove
 (`(bviSem_evaluate ([x],env,s1) = (Rval vs,s2)) ==> (?w. vs = [w])`,
  CHEAT_TAC);;

(* evaluate_CONS *)
let bviProps_evaluate_CONS = prove
 (`bviSem_evaluate (CONS x xs,env,s) =
      match bviSem_evaluate ([x],env,s) with (Rval v,s2) ->
         (match bviSem_evaluate (xs,env,s2) with (Rval vs,s1) -> (Rval (CONS
           (HD v) vs),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

(* evaluate_SNOC *)
let bviProps_evaluate_SNOC = prove
 (`!xs env s x.
      bviSem_evaluate (SNOC x xs,env,s) =
      match bviSem_evaluate (xs,env,s) with (Rval vs,s2) ->
         (match bviSem_evaluate ([x],env,s2) with (Rval v,s1) -> (Rval
           (APPEND vs v),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

(* evaluate_APPEND *)
let bviProps_evaluate_APPEND = prove
 (`!xs env s ys.
      bviSem_evaluate (APPEND xs ys,env,s) =
      match bviSem_evaluate (xs,env,s) with
        (Rval vs,s2) ->
          (match bviSem_evaluate (ys,env,s2) with
             (Rval ws,s1) -> (Rval (APPEND vs ws),s1)
           | res -> res)
      | res -> res`,
  CHEAT_TAC);;

let bviProps_inc_clock_def = new_definition
  `bviProps_inc_clock n (s:('c,'ffi)bviSem_state) = bviSem_state_clock_fupd
  (K (bviSem_state_clock s + n)) s`;;

let inc_clock_ZERO = prove
 (`!s. bviProps_inc_clock 0 s = s`,
  CHEAT_TAC);;

let inc_clock_ADD = prove
 (`bviProps_inc_clock n (bviProps_inc_clock m s) = bviProps_inc_clock (n + m)
  s`,
  CHEAT_TAC);;

(* inc_clock_refs *)
let bviProps_inc_clock_refs = prove
 (`bviSem_state_refs
      (bviProps_inc_clock n s) = bviSem_state_refs s`,
  CHEAT_TAC);;
add_simp bviProps_inc_clock_refs;;

(* inc_clock_code *)
let bviProps_inc_clock_code = prove
 (`bviSem_state_code
      (bviProps_inc_clock n s) = bviSem_state_code s`,
  CHEAT_TAC);;
add_simp bviProps_inc_clock_code;;

let inc_clock_global = prove
 (`bviSem_state_global
      (bviProps_inc_clock n s) = bviSem_state_global s`,
  CHEAT_TAC);;
add_simp inc_clock_global;;

(* inc_clock_ffi *)
let bviProps_inc_clock_ffi = prove
 (`bviSem_state_ffi
      (bviProps_inc_clock n s) = bviSem_state_ffi s`,
  CHEAT_TAC);;
add_simp bviProps_inc_clock_ffi;;

(* inc_clock_clock *)
let bviProps_inc_clock_clock = prove
 (`bviSem_state_clock
      (bviProps_inc_clock n s) = bviSem_state_clock s + n`,
  CHEAT_TAC);;
add_simp bviProps_inc_clock_clock;;

let dec_clock_global = prove
 (`bviSem_state_global
      (bviSem_dec_clock n s) = bviSem_state_global s`,
  CHEAT_TAC);;
add_simp dec_clock_global;;

(* dec_clock_ffi *)
let bviProps_dec_clock_ffi = prove
 (`bviSem_state_ffi
      (bviSem_dec_clock n s) = bviSem_state_ffi s`,
  CHEAT_TAC);;
add_simp bviProps_dec_clock_ffi;;

(* dec_clock_refs *)
let bviProps_dec_clock_refs = prove
 (`bviSem_state_refs
      (bviSem_dec_clock n s) = bviSem_state_refs s`,
  CHEAT_TAC);;
add_simp bviProps_dec_clock_refs;;

(* dec_clock_with_code *)
let bviProps_dec_clock_with_code = prove
 (`bviSem_dec_clock n (bviSem_state_code_fupd (K c) s) =
  bviSem_state_code_fupd (K c) (bviSem_dec_clock n s)`,
  CHEAT_TAC);;
add_simp bviProps_dec_clock_with_code;;

(* dec_clock_code *)
let bviProps_dec_clock_code = prove
 (`bviSem_state_code
      (bviSem_dec_clock n s) = bviSem_state_code s`,
  CHEAT_TAC);;
add_simp bviProps_dec_clock_code;;

let dec_clock_inv_clock = prove
 (`~(bviSem_state_clock t1 < ticks + 1) ==>
    (bviSem_dec_clock (ticks + 1) (bviProps_inc_clock c t1) =
      bviProps_inc_clock c (bviSem_dec_clock (ticks + 1) t1))`,
  CHEAT_TAC);;

let dec_clock_inv_clock1 = prove
 (`~(bviSem_state_clock
      t1 = 0) ==>
       (bviSem_dec_clock 1 (bviProps_inc_clock c t1) = bviProps_inc_clock
         c (bviSem_dec_clock 1 t1))`,
  CHEAT_TAC);;

(* dec_clock0 *)
let bviProps_dec_clock0 = prove
 (`!n (s:('c,'ffi)bviSem_state). bviSem_dec_clock 0 s = s`,
  CHEAT_TAC);;
add_simp bviProps_dec_clock0;;

(* [local] *)
let do_app_inv_clock = prove
 (`match bviSem_do_app op (REVERSE a) s with Rerr e -> (bviSem_do_app op
  (REVERSE a) (bviProps_inc_clock n s) = Rerr e)
     | Rval (v,s1) -> (bviSem_do_app op (REVERSE a) (bviProps_inc_clock n
       s) = Rval (v,bviProps_inc_clock n s1))`,
  CHEAT_TAC);;

(* [local] *)
let do_app_inc_clock_IMP = prove
 (`(bviSem_do_app op vs s = Rval (v,s1) ==>
      bviSem_do_app op vs (bviProps_inc_clock n s) = Rval
        (v,bviProps_inc_clock n s1)) /\
   (bviSem_do_app op vs s = Rerr e ==> bviSem_do_app op vs
     (bviProps_inc_clock n s) = Rerr e)`,
  CHEAT_TAC);;

let evaluate_inv_clock = prove
 (`!xs env t1 res t2 n.
      (bviSem_evaluate (xs,env,t1) = (res,t2)) /\ ~(res = Rerr (Rabort
        Rtimeout_error)) ==>
      (bviSem_evaluate (xs,env,bviProps_inc_clock n t1) =
        (res,bviProps_inc_clock n t2))`,
  CHEAT_TAC);;

let do_app_code = prove
 (`!op s1 s2. (bviSem_do_app op a s1 = Rval (x0,s2)) /\ ~(op = clos_Install)
  ==> (bviSem_state_code s2 = bviSem_state_code s1)`,
  CHEAT_TAC);;

let do_app_oracle = prove
 (`!op s1 s2. (bviSem_do_app op a s1 = Rval (x0,s2)) /\ ~(op = clos_Install)
  ==>
    (bviSem_state_compile_oracle s2 = bviSem_state_compile_oracle s1) /\
    (bviSem_state_compile s2 = bviSem_state_compile s1)`,
  CHEAT_TAC);;

(* [local] *)
let GENLIST_add_split = prove
 (`!f a b. APPEND (list_of_seq f a) (list_of_seq (\i. f (a + i)) b) =
  list_of_seq f (a + b)`,
  CHEAT_TAC);;

(* [local] *)
let FOLDL_union_GENLIST_split = prove
 (`FOLDL sptree_union (FOLDL sptree_union c (MAP (fromAList o SND) (list_of_seq
  f a))) (MAP (fromAList o SND) (list_of_seq (\i. f (i + a)) b)) =
   FOLDL sptree_union c (MAP (fromAList o SND) (list_of_seq f (a + b)))`,
  CHEAT_TAC);;

(* evaluate_code *)
let bviProps_evaluate_code = prove
 (`!xs env s1 vs s2.
     (bviSem_evaluate (xs,env,s1) = (vs,s2)) ==>
     (?n. bviSem_state_compile_oracle
       s2 = misc_shift_seq n (bviSem_state_compile_oracle s1)
         /\ bviSem_state_code
       s2 = FOLDL sptree_union (bviSem_state_code s1) (MAP (fromAList o SND)
         (list_of_seq (bviSem_state_compile_oracle s1) n)))`,
  CHEAT_TAC);;

let evaluate_code_mono = prove
 (`!xs env s1 vs s2.
     (bviSem_evaluate (xs,env,s1) = (vs,s2)) ==>
     subspt (bviSem_state_code s1) (bviSem_state_code s2)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_global_mono_lemma = prove
 (`!xs env s. IS_SOME (bviSem_state_global s) ==> IS_SOME
  (bviSem_state_global (SND (bviSem_evaluate (xs,env,s))))`,
  CHEAT_TAC);;

let evaluate_global_mono = prove
 (`!xs env s res t. (bviSem_evaluate (xs,env,s) = (res,t)) ==> IS_SOME
  (bviSem_state_global s) ==> IS_SOME (bviSem_state_global t)`,
  CHEAT_TAC);;

(* do_app_err *)
let bviProps_do_app_err = prove
 (`bviSem_do_app op vs s = Rerr e ==>
                             (e = Rabort Rtype_error) \/
                             (?i x. op = clos_FFI i /\ e = Rabort
                               (Rffi_error x))`,
  CHEAT_TAC);;

let do_app_aux_const = prove
 (`bviSem_do_app_aux op vs s = SOME (SOME (y,z)) ==> bviSem_state_clock
   z = bviSem_state_clock s`,
  CHEAT_TAC);;

(* do_app_with_code *)
let bviProps_do_app_with_code = prove
 (`bviSem_do_app op vs s = Rval (r,s') ==>
   sptree_domain (bviSem_state_code s) SUBSET sptree_domain c /\ ~(op =
     clos_Install) ==>
   bviSem_do_app op vs (bviSem_state_code_fupd (K c) s) = Rval
     (r,bviSem_state_code_fupd (K c) s')`,
  CHEAT_TAC);;

(* do_app_with_code_err *)
let bviProps_do_app_with_code_err = prove
 (`bviSem_do_app op vs s = Rerr e ==>
   (sptree_domain c SUBSET sptree_domain (bviSem_state_code s) \/ ~(e =
     Rabort Rtype_error)) /\ ~(op = clos_Install) ==>
   bviSem_do_app op vs (bviSem_state_code_fupd (K c) s) = Rerr e`,
  CHEAT_TAC);;

let do_app_aux_with_clock = prove
 (`bviSem_do_app_aux op vs (bviSem_state_clock_fupd (K c) s) =
   OPTION_MAP (OPTION_MAP (\(x,y). (x,bviSem_state_clock_fupd (K c) y)))
     (bviSem_do_app_aux op vs s)`,
  CHEAT_TAC);;

(* do_app_change_clock *)
let bviProps_do_app_change_clock = prove
 (`(bviSem_do_app op args s1 = Rval (res,s2)) ==>
   (bviSem_do_app op args (bviSem_state_clock_fupd (K ck) s1) = Rval
     (res,bviSem_state_clock_fupd (K ck) s2))`,
  CHEAT_TAC);;

(* do_app_change_clock_err *)
let bviProps_do_app_change_clock_err = prove
 (`bviSem_do_app op vs s = Rerr e ==>
   bviSem_do_app op vs (bviSem_state_clock_fupd (K c) s) = Rerr e`,
  CHEAT_TAC);;

(* evaluate_add_clock *)
let bviProps_evaluate_add_clock = prove
 (`!exps env s1 res s2.
    bviSem_evaluate (exps,env,s1) = (res,s2) /\ ~(res = Rerr (Rabort
      Rtimeout_error)) ==>
    (!ck. bviSem_evaluate (exps,env,bviProps_inc_clock ck s1) =
      (res,bviProps_inc_clock ck s2))`,
  CHEAT_TAC);;

let do_app_aux_io_events_mono = prove
 (`bviSem_do_app_aux op vs s = SOME (SOME (x,y)) ==> ffi_state_io_events
  (bviSem_state_ffi
   s) <<= ffi_state_io_events (bviSem_state_ffi y)`,
  CHEAT_TAC);;

(* do_app_io_events_mono *)
let bviProps_do_app_io_events_mono = prove
 (`bviSem_do_app op vs s1 = Rval (x,s2) ==> ffi_state_io_events
  (bviSem_state_ffi
   s1) <<= ffi_state_io_events (bviSem_state_ffi s2)`,
  CHEAT_TAC);;

(* evaluate_io_events_mono *)
let bviProps_evaluate_io_events_mono = prove
 (`!exps env s1 res s2.
    bviSem_evaluate (exps,env,s1) = (res,s2) ==> ffi_state_io_events
      (bviSem_state_ffi
    s1) <<= ffi_state_io_events (bviSem_state_ffi s2)`,
  CHEAT_TAC);;

(* do_app_inc_clock[local] *)
let bviProps_do_app_inc_clock = prove
 (`bviSem_do_app op vs (bviProps_inc_clock x y) =
    map_result (\(v,s). (v,bviSem_state_clock_fupd (K (x +
      bviSem_state_clock y)) s)) I (bviSem_do_app op vs y)`,
  CHEAT_TAC);;

(* dec_clock_1_inc_clock[local] *)
let bviProps_dec_clock_1_inc_clock = prove
 (`~(x = 0) ==> bviSem_dec_clock 1 (bviProps_inc_clock x s) =
  bviProps_inc_clock (x - 1) s`,
  CHEAT_TAC);;

(* dec_clock_1_inc_clock2[local] *)
let bviProps_dec_clock_1_inc_clock2 = prove
 (`~(bviSem_state_clock
     s = 0) ==> bviSem_dec_clock 1 (bviProps_inc_clock x s) =
       bviProps_inc_clock x (bviSem_dec_clock 1 s)`,
  CHEAT_TAC);;

(* dec_clock_inc_clock[local] *)
let bviProps_dec_clock_inc_clock = prove
 (`~(bviSem_state_clock s < n) ==> bviSem_dec_clock n (bviProps_inc_clock x
  s) = bviProps_inc_clock x (bviSem_dec_clock n s)`,
  CHEAT_TAC);;

let inc_clock_eq_0 = prove
 (`bviSem_state_clock
      (bviProps_inc_clock extra s) = 0 <=> bviSem_state_clock s = 0
        /\ extra = 0`,
  CHEAT_TAC);;
add_simp inc_clock_eq_0;;

(* evaluate_add_to_clock_io_events_mono *)
let bviProps_evaluate_add_to_clock_io_events_mono = prove
 (`!exps env s extra. ffi_state_io_events (bviSem_state_ffi
    (SND (bviSem_evaluate (exps,env,s)))) <<= ffi_state_io_events
      (bviSem_state_ffi
    (SND (bviSem_evaluate (exps,env,bviProps_inc_clock extra s))))`,
  CHEAT_TAC);;

(* take_drop_lem[local] *)
let bviProps_take_drop_lem = prove
 (`!skip env.
     skip < LENGTH env /\
     skip + SUC n <= LENGTH env /\ ~(DROP skip env = []) ==> CONS (EL skip
       env) (TAKE n (DROP (1 + skip) env)) = TAKE (n + 1) (DROP skip env)`,
  CHEAT_TAC);;

(* evaluate_genlist_vars *)
let bviProps_evaluate_genlist_vars = prove
 (`!skip env n (st:('c,'ffi)bviSem_state).
    n + skip <= LENGTH env ==>
    bviSem_evaluate (list_of_seq (\arg. bvi_Var (arg + skip)) n,env,st) =
    (Rval (TAKE n (DROP skip env)),st)`,
  CHEAT_TAC);;

(* the clauses in two quotations: d is (num option) and num, which one
   quotation cannot typecheck *)
let bviProps_get_code_labels_def,bviProps_get_code_labels_ind =
  assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(bviProps_get_code_labels (bvi_Var _) = {}) /\
    (bviProps_get_code_labels (bvi_If e1 e2 e3) = bviProps_get_code_labels
    e1 UNION bviProps_get_code_labels e2 UNION bviProps_get_code_labels e3) /\
    (bviProps_get_code_labels (bvi_Let es e) = UNIONS (set_of_list (MAP
    bviProps_get_code_labels es)) UNION bviProps_get_code_labels e) /\
    (bviProps_get_code_labels (bvi_Raise e) = bviProps_get_code_labels e) /\
    (bviProps_get_code_labels (bvi_Tick e) = bviProps_get_code_labels e) /\
    (bviProps_get_code_labels (bvi_Force loc v) = {loc}) /\
    (bviProps_get_code_labels (bvi_Call _ d es h) =
        (match d with NONE -> {} | SOME n -> {n}) UNION
        (match h with NONE -> {} | SOME e -> bviProps_get_code_labels e)
            UNION
        UNIONS (set_of_list (MAP bviProps_get_code_labels es))) /\
    (bviProps_get_code_labels (bvi_Op op es) = assign_get_code_label op
    UNION UNIONS (set_of_list (MAP bviProps_get_code_labels es))) /\
    (bviProps_get_code_labels (bvi_Return es) = UNIONS (set_of_list (MAP
    bviProps_get_code_labels es)))`;
   `bviProps_get_code_labels (bvi_LetCall _ _ d es y) =
        {d} UNION bviProps_get_code_labels y UNION UNIONS (set_of_list
            (MAP bviProps_get_code_labels es))`];;

(* HOL4 bviPropsScript.sml:720-721: HOL4 computes this statement *)
(* get_code_labels_def[compute,allow_rebind] *)
let bviProps_get_code_labels_def = prove
 (`bviProps_get_code_labels (bvi_Var (v0:num)) = EMPTY
  /\ bviProps_get_code_labels (bvi_If (e1:bvi_exp) (e2:bvi_exp) (e3:bvi_exp))
  = bviProps_get_code_labels e1 UNION bviProps_get_code_labels e2 UNION
  bviProps_get_code_labels e3 /\ bviProps_get_code_labels (bvi_Let
  (es:bvi_exp list) (e:bvi_exp)) = UNIONS (set_of_list (MAP
  bviProps_get_code_labels es)) UNION bviProps_get_code_labels e
  /\ bviProps_get_code_labels (bvi_Raise e) = bviProps_get_code_labels e
  /\ bviProps_get_code_labels (bvi_Tick e) = bviProps_get_code_labels e
  /\ bviProps_get_code_labels (bvi_Force (loc:num) (v:num)) = loc INSERT
  EMPTY /\ bviProps_get_code_labels (bvi_Call (v1:num) (d1:num option) es
  (h:bvi_exp option)) = (match d1 with NONE -> EMPTY | SOME n -> n INSERT
  EMPTY) UNION (match h with NONE -> EMPTY | SOME y1 ->
  bviProps_get_code_labels y1) UNION UNIONS (set_of_list (MAP
  bviProps_get_code_labels es)) /\ bviProps_get_code_labels (bvi_Op
  (op:clos_op) es) = assign_get_code_label op UNION UNIONS (set_of_list (MAP
  bviProps_get_code_labels es)) /\ bviProps_get_code_labels (bvi_Return es) =
  UNIONS (set_of_list (MAP bviProps_get_code_labels es))
  /\ bviProps_get_code_labels (bvi_LetCall (v2:num) (v3:num) (d:num) es
  (y:bvi_exp)) = (d INSERT EMPTY) UNION bviProps_get_code_labels y UNION
  UNIONS (set_of_list (MAP bviProps_get_code_labels es))`,
  CHEAT_TAC);;
add_simp bviProps_get_code_labels_def;;

let bviProps_good_code_labels_def = new_definition
  `bviProps_good_code_labels p elabs <=>
     UNIONS (set_of_list (MAP (bviProps_get_code_labels o SND o SND) p))
       SUBSET set_of_list (MAP FST p) UNION elabs`;;

(* --- switching a compiler pass off --------------------------------------

   A pass that is configured off compiles with CURRY I, i.e. the identity.
   It still wraps the incremental compiler with state_cc/state_co, which
   moves one configuration component between the oracle's state and its
   config.  adj_orac below performs that move on a state; it is the BVI
   analogue of closProps' adj_orac_rel.                                    *)

let adj_orac_def = new_definition
  `(adj_orac cc f (s:('a,'ffi)bviSem_state):('b,'ffi)bviSem_state) =
     mk_bviSem_state (bviSem_state_refs s) (bviSem_state_clock s)
       (bviSem_state_global s) cc ((f ## I) o bviSem_state_compile_oracle s)
       (bviSem_state_code s) (bviSem_state_ffi s)`;;

let adj_orac_ok_def = new_definition
  `adj_orac_ok cc f (s:('a,'ffi)bviSem_state) <=>
     (!n x y. bviSem_state_compile_oracle s n = (x,y) ==>
       OPTION_MAP (I ## (I ## f)) (bviSem_state_compile s x y) = cc (f x)
         y)`;;

(* [local] *)
let adj_orac_simps = prove
 (`bviSem_state_clock
     (adj_orac cc f s) = bviSem_state_clock s /\ bviSem_state_code
     (adj_orac cc f s) = bviSem_state_code s /\ bviSem_state_refs
     (adj_orac cc f s) = bviSem_state_refs s /\ bviSem_state_global
     (adj_orac cc f s) = bviSem_state_global s /\ bviSem_state_ffi
     (adj_orac cc f s) = bviSem_state_ffi s /\
     bviSem_dec_clock n (adj_orac cc f s) = adj_orac cc f (bviSem_dec_clock
       n s) /\
     (bviSem_state_clock_fupd (K k) (adj_orac cc f s)) = adj_orac cc f
       (bviSem_state_clock_fupd (K k) s) /\
     (adj_orac_ok cc f (bviSem_dec_clock n s) <=> adj_orac_ok cc f s) /\
     (adj_orac_ok cc f (bviSem_state_clock_fupd (K k) s) <=> adj_orac_ok
       cc f s)`,
  CHEAT_TAC);;

let adj_orac_rel_def = new_definition
  `bviProps_adj_orac_rel cc f (s1:('a,'ffi)bviSem_state)
  (s2:('b,'ffi)bviSem_state) <=>
     adj_orac_ok cc f s1 /\ s2 = adj_orac cc f s1`;;

(* [local] *)
let do_app_cfg_swap = prove
 (`~(op = clos_Install) ==>
       ((bviSem_do_app op args s = Rval (value,s1) /\
         sptree_domain (bviSem_state_code s) SUBSET sptree_domain
           (bviSem_state_code t) ==>
         bviSem_do_app op args
           (bviSem_state_ffi_fupd (K (bviSem_state_ffi s))
             (bviSem_state_global_fupd (K (bviSem_state_global s))
             (bviSem_state_clock_fupd (K (bviSem_state_clock s))
             (bviSem_state_refs_fupd (K (bviSem_state_refs s)) t)))) =
         Rval
           (value,bviSem_state_ffi_fupd (K (bviSem_state_ffi s1))
             (bviSem_state_global_fupd (K (bviSem_state_global s1))
             (bviSem_state_clock_fupd (K (bviSem_state_clock s1))
             (bviSem_state_refs_fupd (K (bviSem_state_refs s1))
            t))))) /\
        (bviSem_do_app op args s = Rerr error /\
         (sptree_domain (bviSem_state_code t) SUBSET sptree_domain
           (bviSem_state_code s) \/ ~(error = Rabort Rtype_error)) ==>
         bviSem_do_app op args
           (bviSem_state_ffi_fupd (K (bviSem_state_ffi s))
             (bviSem_state_global_fupd (K (bviSem_state_global s))
             (bviSem_state_clock_fupd (K (bviSem_state_clock s))
             (bviSem_state_refs_fupd (K (bviSem_state_refs s)) t)))) =
         Rerr error))`,
  CHEAT_TAC);;

(* [local] *)
let do_app_cfg_swap_Rval = prove
 (`!op args (s) (s1)
       (t) value. ~(op = clos_Install) /\ sptree_domain (bviSem_state_code
         s) = sptree_domain (bviSem_state_code t) /\
     bviSem_do_app op args s = Rval (value,s1) ==>
     bviSem_do_app op args
       (bviSem_state_ffi_fupd (K (bviSem_state_ffi s))
         (bviSem_state_global_fupd (K (bviSem_state_global s))
         (bviSem_state_clock_fupd (K (bviSem_state_clock s))
         (bviSem_state_refs_fupd (K (bviSem_state_refs s)) t)))) =
     Rval (value,bviSem_state_ffi_fupd (K (bviSem_state_ffi s1))
       (bviSem_state_global_fupd (K (bviSem_state_global s1))
       (bviSem_state_clock_fupd (K (bviSem_state_clock s1))
       (bviSem_state_refs_fupd (K (bviSem_state_refs s1)) t))))`,
  CHEAT_TAC);;

(* [local] *)
let do_app_cfg_swap_Rerr = prove
 (`!op args (s) (t) error. ~(op = clos_Install) /\ sptree_domain
  (bviSem_state_code s) = sptree_domain (bviSem_state_code t) /\
     bviSem_do_app op args s = Rerr error ==>
     bviSem_do_app op args
       (bviSem_state_ffi_fupd (K (bviSem_state_ffi s))
         (bviSem_state_global_fupd (K (bviSem_state_global s))
         (bviSem_state_clock_fupd (K (bviSem_state_clock s))
         (bviSem_state_refs_fupd (K (bviSem_state_refs s)) t)))) = Rerr error`,
  CHEAT_TAC);;

(* [local] *)
let do_install_Rerr_type = prove
 (`bviSem_do_install args s = Rerr e ==> e = Rabort Rtype_error`,
  CHEAT_TAC);;

(* [local] *)
let do_install_adj_orac = prove
 (`!args (s) v t cc (f).
     adj_orac_ok cc f s /\
     (bviSem_do_install args s) =
       Rval (v,t) ==>
     (bviSem_do_install args (adj_orac cc f s)) =
       Rval (v,adj_orac cc f t) /\
     adj_orac_ok cc f t`,
  CHEAT_TAC);;

(* [local] *)
let do_app_adj_orac = prove
 (`adj_orac_ok cc f s ==>
     (!v t. bviSem_do_app op args s = Rval (v,t) ==>
        bviSem_do_app op args (adj_orac cc f s) = Rval (v,adj_orac cc f t)
          /\
        adj_orac_ok cc f t) /\
     (!e. bviSem_do_app op args s = Rerr e /\ ~(e = Rabort Rtype_error) ==>
        bviSem_do_app op args (adj_orac cc f s) = Rerr e)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_adj_orac_rel = prove
 (`!xs env (s).
     !res t1 cc f (s2).
       bviSem_evaluate (xs,env,s) = (res,t1) /\ ~(res = Rerr (Rabort
         Rtype_error)) /\
       bviProps_adj_orac_rel cc f s s2 ==>
       (?t2. bviSem_evaluate (xs,env,s2) = (res,t2)
         /\ bviProps_adj_orac_rel cc f t1 t2)`,
  CHEAT_TAC);;

let evaluate_adj_orac = prove
 (`bviSem_evaluate (xs,env,(s:('a,'ffi)bviSem_state)) = (res,t1) /\ ~(res =
  Rerr (Rabort Rtype_error)) /\
   adj_orac_ok cc (f:'a->'b) s ==>
   bviSem_evaluate (xs,env,adj_orac cc f s) = (res,adj_orac cc f t1) /\
   adj_orac_ok cc f t1`,
  CHEAT_TAC);;

(* [local] *)
let adj_orac_initial_state = prove
 (`adj_orac cc SND (bviSem_initial_state ffi code co (state_cc (CURRY I) cc) k)
  =
   bviSem_initial_state ffi code (state_co (CURRY I) co) cc k`,
  CHEAT_TAC);;

(* [local] *)
let adj_orac_ok_initial_state = prove
 (`adj_orac_ok cc SND (bviSem_initial_state ffi code co (state_cc (CURRY I)
  cc) k)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_CURRY_I = prove
 (`bviSem_evaluate (es,env,bviSem_initial_state ffi code co (state_cc (CURRY I)
  cc) k) = (r,s) /\ ~(r = Rerr (Rabort Rtype_error)) ==>
   (?s2.
     bviSem_evaluate (es,env,bviSem_initial_state ffi code (state_co (CURRY
       I) co) cc k) =
       (r,s2) /\ bviSem_state_ffi s2 = bviSem_state_ffi s)`,
  CHEAT_TAC);;

(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let semantics_CURRY_I = prove
 (cake_as_vars (fun () ->
    `~(bviSem_semantics ffi code co (state_cc (CURRY I) cc) start = ffi_Fail)
  ==>
       bviSem_semantics ffi code co (state_cc (CURRY I) cc) start =
       bviSem_semantics ffi code (state_co (CURRY I) co) cc start`),
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["error";
   "exps"];;

(* and the interface *)
let _ = unhide_overloads ();;
