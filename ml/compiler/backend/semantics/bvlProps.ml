(* ======================================================== *)
(*  bvlProps: ported from HOL4's
    compiler/backend/semantics/bvlPropsScript.sml
    A proof theory about bvl.ml, with 7 definitions and 65 theorems.
    Needed by 7 files of the port.  *)
(* ======================================================== *)

(*
  Properties about BVL and its semantics
*)

needs "basis/pure/mlstring.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvl.ml";;
needs "compiler/backend/bvl_const.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_to_bvl.ml";;
needs "compiler/backend/semantics/bvlSem.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "bvlProps"
  ["backend_common"; "bvl"; "bvlSem"; "bvl_const"];;

let _ = do_list hide_constant ["exps"; "parts"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;

(* HOL4 bvlPropsScript.sml:14: the ML values that the definitions below
   antiquote *)

let with_same_code = prove
 (`bvlSem_state_code_fupd (K (bvlSem_state_code s))
      ((s:('c,'ffi)bvlSem_state)) = s`,
  CHEAT_TAC);;
add_simp with_same_code;;

(* with_same_clock *)
let bvlProps_with_same_clock = prove
 (`bvlSem_state_clock_fupd (K (bvlSem_state_clock st))
      (st:('a,'b)bvlSem_state) = st`,
  CHEAT_TAC);;
add_simp bvlProps_with_same_clock;;

let dec_clock_with_code = prove
 (`bvlSem_dec_clock n (bvlSem_state_code_fupd (K c) s) =
  bvlSem_state_code_fupd (K c) (bvlSem_dec_clock n s)`,
  CHEAT_TAC);;
add_simp dec_clock_with_code;;

(* HOL4 bvlPropsScript.sml:34-42: ML code, not ported *)

(* HOL4 bvlPropsScript.sml:44-45: HOL4 computes this statement *)
(* case_eq_thms *)
let bvlProps_case_eq_thms = prove
 (`((if (x18:bool) then (t1:'a) else (t2:'a)) = (v:'a) <=> (x18 <=> T) /\ t1
  = v \/ (x18 <=> F) /\ t2 = v) /\ ((match (p:'b#'c) with (y1,y2) ->
  (f29:'b->'c->'a) y1 y2) = v <=> (?(x17:'b) (y1:'c). p = (x17,y1) /\ f29 x17
  y1 = v)) /\ ((match (x16:eq_result) with Eq_val y1 -> (f23:bool->'a) y1 |
  Eq_type_error -> v) = (v':'a) <=> (?(b:bool). x16 = Eq_val b /\ f23 b = v')
  \/ x16 = Eq_type_error /\ v = v') /\ ((match (x15:const_part) with clos_Con
  y1 y2 -> (f28:num->num list->'a) y1 y2 | clos_Int y1 -> (f115:int->'a) y1 |
  clos_Str y1 -> (f215:mlstring->'a) y1 | clos_W64 y1 -> (f34:64 word->'a)
  y1) = v <=> (?(n:num) (l4:num list). x15 = clos_Con n l4 /\ f28 n l4 = v)
  \/ (?(i:int). x15 = clos_Int i /\ f115 i = v) \/ (?(m1:mlstring). x15 =
  clos_Str m1 /\ f215 m1 = v) \/ (?(c2:64 word). x15 = clos_W64 c2 /\ f34 c2
  = v)) /\ ((match (x14:word_size) with ast_W8 -> (v0:'a) | ast_W64 ->
  (v1:'a)) = v <=> x14 = ast_W8 /\ v0 = v \/ x14 = ast_W64 /\ v1 = v)
  /\ ((match (x13:('a,'b)semanticPrimitives_result) with Rval y1 ->
  (f24:'a->'c) y1 | Rerr y1 -> (f114:'b error_result->'c) y1) = (v18:'c) <=>
  (?(a:'a). x13 = Rval a /\ f24 a = v18) \/ (?(e:'b error_result). x13 = Rerr
  e /\ f114 e = v18)) /\ ((match (x12:'a error_result) with Rraise y1 ->
  (f26:'a->'b) y1 | Rabort y1 -> (f113:semanticPrimitives_abort->'b) y1) =
  (v19:'b) <=> (?(a:'a). x12 = Rraise a /\ f26 a = v19) \/
  (?(a1:semanticPrimitives_abort). x12 = Rabort a1 /\ f113 a1 = v19))
  /\ ((match (x11:bvlSem_v) with bvlSem_Number y1 -> (f22:int->'a) y1 |
  bvlSem_Word64 y1 -> (f112:64 word->'a) y1 | bvlSem_Block y1 y2 ->
  (f214:num->bvlSem_v list->'a) y1 y2 | bvlSem_CodePtr y1 -> (f3:num->'a) y1
  | bvlSem_RefPtr y1 y2 -> (f44:bool->num->'a) y1 y2) = v <=> (?(i:int). x11
  = bvlSem_Number i /\ f22 i = v) \/ (?(c2:64 word). x11 = bvlSem_Word64 c2
  /\ f112 c2 = v) \/ (?(n:num) (l3:bvlSem_v list). x11 = bvlSem_Block n l3
  /\ f214 n l3 = v) \/ (?(n:num). x11 = bvlSem_CodePtr n /\ f3 n = v) \/
  (?(b:bool) (n:num). x11 = bvlSem_RefPtr b n /\ f44 b n = v)) /\ ((match
  (x10:'a bvlSem_ref) with bvlSem_ValueArray y1 -> (f27:'a list->'b) y1 |
  bvlSem_ByteArray y1 y2 -> (f111:bool->(8 word) list->'b) y1 y2 |
  bvlSem_Thunk y1 y2 -> (f213:thunk_mode->'a->'b) y1 y2 | bvlSem_MutBlock y1
  y2 y3 y4 y5 -> (f33:num->bool->'a list->'a->'a list->'b) y1 y2 y3 y4 y5) =
  v19 <=> (?(l2:'a list). x10 = bvlSem_ValueArray l2 /\ f27 l2 = v19) \/
  (?(b:bool) (l:(8 word) list). x10 = bvlSem_ByteArray b l /\ f111 b l = v19)
  \/ (?(t4:thunk_mode) (a:'a). x10 = bvlSem_Thunk t4 a /\ f213 t4 a = v19) \/
  (?(n:num) (b:bool) (l2:'a list) (a:'a) (l0:'a list). x10 = bvlSem_MutBlock
  n b l2 a l0 /\ f33 n b l2 a l0 = v19)) /\ ((match (x9:'a option) with NONE
  -> v19 | SOME y1 -> f26 y1) = (v20:'b) <=> x9 = NONE /\ v19 = v20 \/
  (?(a:'a). x9 = SOME a /\ f26 a = v20)) /\ ((match (x8:'a list) with [] ->
  v19 | (CONS y1 y2) -> (f25:'a->'a list->'b) y1 y2) = v20 <=> x8 = [] /\ v19
  = v20 \/ (?(a:'a) (l2:'a list). x8 = CONS a l2 /\ f25 a l2 = v20))
  /\ ((match (x7:'a+'b) with INL y1 -> f24 y1 | INR y1 -> (f110:'b->'c) y1) =
  v18 <=> (?(x':'a). x7 = INL x' /\ f24 x' = v18) \/ (?(y:'b). x7 = INR y
  /\ f110 y = v18)) /\ ((match (x6:clos_op) with clos_Label y1 ->
  (f20:num->'a) y1 | clos_FFI y1 -> (f19:mlstring->'a) y1 | clos_IntOp y1 ->
  (f212:clos_int_op->'a) y1 | clos_WordOp y1 -> (f32:clos_word_op->'a) y1 |
  clos_BlockOp y1 -> (f43:block_op->'a) y1 | clos_GlobOp y1 ->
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

(* [local] *)
let do_app_split_list = prove
 (`bvlSem_do_app op vs s = res <=>
   vs = [] /\ bvlSem_do_app op [] s = res \/
   (?v vs1. vs = CONS v vs1 /\ bvlSem_do_app op (CONS v vs1) s = res)`,
  CHEAT_TAC);;

(* [local] *)
let pair_lam_lem = prove
 (`!f v z. (let (x,y) = z in f x y) = v <=> (?x1 x2. z = (x1,x2) /\ (f x1 x2
  = v))`,
  CHEAT_TAC);;

(* HOL4 bvlPropsScript.sml:62-67: HOL4 computes this statement *)
let do_app_cases_val = prove
 (`bvlSem_do_app (op:clos_op) (vs:bvlSem_v list) (s:('a,'b)bvlSem_state) =
  Rval ((v:bvlSem_v),(s':('a,'b)bvlSem_state)) <=> vs = [] /\ ((?(n5:num). op
  = clos_Label n5 /\ n5 IN sptree_domain (bvlSem_state_code s)
  /\ bvlSem_CodePtr n5 = v /\ s = s') \/ (?(intop:clos_int_op). op =
  clos_IntOp intop /\ bvlSem_do_int_app intop [] = SOME v /\ s = s') \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop [] = SOME v /\ s = s') \/ (?(v62:block_op). op = clos_BlockOp v62
  /\ ((?(tag:num). v62 = clos_Cons tag /\ bvlSem_Block tag [] = v /\ s = s')
  \/ (?(parts':const_part list) (rs:(num,bvlSem_v bvlSem_ref)fmap). v62 =
  clos_Build parts' /\ bvlSem_do_build_const parts' (bvlSem_state_refs s) =
  (v,rs) /\ bvlSem_state_refs_fupd (K rs) s = s'))) \/ (?(n:num). op =
  clos_GlobOp (clos_Global n) /\ get_global n (bvlSem_state_globals s) = SOME
  (SOME v) /\ s = s') \/ op = clos_MemOp clos_Ref /\ bvlSem_RefPtr T (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ValueArray []))) s = s' \/ op
  = clos_Install /\ bvlSem_do_install [] s = Rval (v,s')) \/ (?(v':bvlSem_v)
  (vs1:bvlSem_v list). vs = CONS v' vs1 /\ ((v' = bvlSem_Boolv T \/ v' =
  bvlSem_Boolv F) \/ (?(n4:mlstring) (v86:bool) (cptr:num) (v104:bool)
  (ptr6:num) (l:(8 word) list) (l3:(8 word) list) (ffi':'b ffi_state) (ws':(8
  word) list). op = clos_FFI n4 /\ v' = bvlSem_RefPtr v86 cptr /\ vs1 =
  [bvlSem_RefPtr v104 ptr6] /\ FLOOKUP (bvlSem_state_refs s) cptr = SOME
  (bvlSem_ByteArray T l) /\ FLOOKUP (bvlSem_state_refs s) ptr6 = SOME
  (bvlSem_ByteArray F l3) /\ call_FFI (bvlSem_state_ffi s) (ffi_ExtCall n4) l
  l3 = FFI_return ffi' ws' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr6,bvlSem_ByteArray F ws')))
  (bvlSem_state_ffi_fupd (K ffi') s) = s') \/ (?(intop:clos_int_op). op =
  clos_IntOp intop /\ bvlSem_do_int_app intop (CONS v' vs1) = SOME v /\ s =
  s') \/ (?(wordop:clos_word_op). op = clos_WordOp wordop
  /\ bvlSem_do_word_app wordop (CONS v' vs1) = SOME v /\ s = s') \/
  (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(tag:num). v62 = clos_Cons
  tag /\ bvlSem_Block tag (CONS v' vs1) = v /\ s = s') \/ (?(n'':num). v62 =
  clos_ElemAt n'' /\ vs1 = [] /\ ((?(tag5:num) (xs6:bvlSem_v list). v' =
  bvlSem_Block tag5 xs6 /\ n'' < LENGTH xs6 /\ EL n'' xs6 = v /\ s = s') \/
  (?(v154:bool) (ptr':num) (xs1:bvlSem_v list). v' = bvlSem_RefPtr v154 ptr'
  /\ FLOOKUP (bvlSem_state_refs s) ptr' = SOME (bvlSem_ValueArray xs1) /\ n''
  < LENGTH xs1 /\ EL n'' xs1 = v /\ s = s'))) \/ (?(n3:num) (l':num)
  (tag4:num) (xs5:bvlSem_v list). v62 = clos_TagLenEq n3 l' /\ v' =
  bvlSem_Block tag4 xs5 /\ vs1 = [] /\ bvlSem_Boolv (tag4 = n3 /\ LENGTH xs5
  = l') = v /\ s = s') \/ (?(l2:num) (tag3:num) (xs4:bvlSem_v list). v62 =
  clos_LenEq l2 /\ v' = bvlSem_Block tag3 xs4 /\ vs1 = [] /\ bvlSem_Boolv
  (LENGTH xs4 = l2) = v /\ s = s') \/ (?(n2:num) (tag2:num) (xs3:bvlSem_v
  list). v62 = clos_TagEq n2 /\ v' = bvlSem_Block tag2 xs3 /\ vs1 = []
  /\ bvlSem_Boolv (tag2 = n2) = v /\ s = s') \/ (?(tag1:num) (xs2:bvlSem_v
  list). v62 = clos_LengthBlock /\ v' = bvlSem_Block tag1 xs2 /\ vs1 = []
  /\ bvlSem_Number (&(LENGTH xs2)) = v /\ s = s') \/ (?(tag:num) (ys:bvlSem_v
  list) (i:int). v62 = clos_BoundsCheckBlock /\ v' = bvlSem_Block tag ys
  /\ vs1 = [bvlSem_Number i] /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ys)) =
  v /\ s = s') \/ (?(tag':num) (v286:num) (xs':bvlSem_v list) (xs1:bvlSem_v
  list) (len:int) (lower:int). v62 = clos_ConsExtend tag' /\ v' =
  bvlSem_Block v286 xs' /\ vs1 = CONS (bvlSem_Number lower) (CONS
  (bvlSem_Number len) (CONS (bvlSem_Number (&(LENGTH xs1) + len)) xs1))
  /\ ~(lower < &0) /\ ~(len < &0) /\ ~(lower + len > &(LENGTH xs'))
  /\ ~(&(LENGTH xs1) + len = &0) /\ bvlSem_Block tag' (APPEND xs1 (TAKE
  (num_of_int len) (DROP (num_of_int lower) xs'))) = v /\ s = s') \/
  (?(n1:num) (vs:bvlSem_v list). v62 = clos_FromList n1 /\ vs1 = []
  /\ bvlSem_v_to_list v' = SOME vs /\ bvlSem_Block n1 vs = v /\ s = s') \/
  (?(x2:bvlSem_v) (xs1:bvlSem_v list) (ys:bvlSem_v list). v62 =
  clos_ListAppend /\ vs1 = [x2] /\ bvlSem_v_to_list v' = SOME xs1
  /\ bvlSem_v_to_list x2 = SOME ys /\ bvlSem_list_to_v (APPEND xs1 ys) = v
  /\ s = s') \/ (?(x2':bvlSem_v) (b1:bool). v62 = clos_Equal /\ vs1 = [x2']
  /\ bvlSem_do_eq (bvlSem_state_refs s) v' x2' = Eq_val b1 /\ bvlSem_Boolv b1
  = v /\ s = s') \/ (?(v132:const_part). v62 = clos_EqualConst v132 /\ vs1 =
  [] /\ ((?(i:int) (j1:int). v132 = clos_Int i /\ v' = bvlSem_Number j1
  /\ bvlSem_Boolv (i = j1) = v /\ s = s') \/ (?(i5:mlstring) (v221:bool)
  (p:num) (l:(8 word) list). v132 = clos_Str i5 /\ v' = bvlSem_RefPtr v221 p
  /\ FLOOKUP (bvlSem_state_refs s) p = SOME (bvlSem_ByteArray T l)
  /\ bvlSem_Boolv (l = MAP (n2w o ORD) (explode i5)) = v /\ s = s') \/
  (?(i7:64 word) (j:64 word). v132 = clos_W64 i7 /\ v' = bvlSem_Word64 j
  /\ bvlSem_Boolv (i7 = j) = v /\ s = s'))))) \/ (?(v63:glob_op). op =
  clos_GlobOp v63 /\ vs1 = [] /\ ((?(v430:num) (i:int). v63 = clos_Global
  v430 /\ v' = bvlSem_Number i /\ ~(i < &0) /\ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME (SOME v) /\ s = s') \/
  (?(n':num) (v23:bvlSem_v option). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = SOME v23 /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (LUPDATE (SOME v') n' (bvlSem_state_globals
  s))) s = s') \/ (?(i':int). v63 = clos_AllocGlobal /\ v' = bvlSem_Number i'
  /\ ~(i' < &0) /\ bvlSem_Unit = v /\ bvlSem_state_globals_fupd (K (APPEND
  (bvlSem_state_globals s) (REPLICATE (num_of_int i') NONE))) s = s'))) \/
  (?(v64:clos_mem_op). op = clos_MemOp v64 /\ (v64 = clos_Ref
  /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ValueArray (CONS v'
  vs1)))) s = s' \/ (?(v490:bool) (ptr5:num) (x:bvlSem_v) (i6:int)
  (xs1:bvlSem_v list). v64 = clos_Update /\ v' = bvlSem_RefPtr v490 ptr5
  /\ vs1 = [bvlSem_Number i6; x] /\ FLOOKUP (bvlSem_state_refs s) ptr5 = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i6 /\ i6 < &(LENGTH xs1) /\ bvlSem_Unit =
  v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr5,bvlSem_ValueArray (LUPDATE x (num_of_int i6) xs1)))) s = s') \/
  (?(i'':int). v64 = clos_El /\ vs1 = [bvlSem_Number i''] /\ ((?(tag'':num)
  (xs'':bvlSem_v list). v' = bvlSem_Block tag'' xs'' /\ (&0 <= i''
  /\ num_of_int i'' < LENGTH xs'') /\ EL (num_of_int i'') xs'' = v /\ s = s')
  \/ (?(v556:bool) (ptr:num) (xs1:bvlSem_v list). v' = bvlSem_RefPtr v556 ptr
  /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME (bvlSem_ValueArray xs1) /\ &0
  <= i'' /\ i'' < &(LENGTH xs1) /\ EL (num_of_int i'') xs1 = v /\ s = s')))
  \/ (?(v574:bool) (ptr'':num) (xs1:bvlSem_v list). v64 = clos_Length /\ v' =
  bvlSem_RefPtr v574 ptr'' /\ vs1 = [] /\ FLOOKUP (bvlSem_state_refs s) ptr''
  = SOME (bvlSem_ValueArray xs1) /\ bvlSem_Number (&(LENGTH xs1)) = v /\ s =
  s') \/ (?(v596:bool) (ptr4:num) (v131:bool) (xs:(8 word) list). v64 =
  clos_LengthByte /\ v' = bvlSem_RefPtr v596 ptr4 /\ vs1 = [] /\ FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME (bvlSem_ByteArray v131 xs)
  /\ bvlSem_Number (&(LENGTH xs)) = v /\ s = s') \/ (?(i4:int) (w:8 word).
  v64 = clos_RefByte F /\ vs1 = [bvlSem_Number (&(w2n w))] /\ v' =
  bvlSem_Number i4 /\ &0 <= i4 /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr
  IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ByteArray F (REPLICATE (num_of_int i4) w))))
  s = s') \/ (?(v'':bvlSem_v) (i3:int). v64 = clos_RefArray /\ vs1 = [v'']
  /\ v' = bvlSem_Number i3 /\ &0 <= i3 /\ bvlSem_RefPtr T (minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ValueArray (REPLICATE (num_of_int i3)
  v'')))) s = s') \/ (?(v684:bool) (ptr3:num) (i2:int) (v131:bool) (ws:(8
  word) list). v64 = clos_DerefByte /\ v' = bvlSem_RefPtr v684 ptr3 /\ vs1 =
  [bvlSem_Number i2] /\ FLOOKUP (bvlSem_state_refs s) ptr3 = SOME
  (bvlSem_ByteArray v131 ws) /\ &0 <= i2 /\ i2 < &(LENGTH ws)
  /\ bvlSem_Number (&(w2n (EL (num_of_int i2) ws))) = v /\ s = s') \/
  (?(v724:bool) (ptr2:num) (i1:int) (f:bool) (bs:(8 word) list) (w:8 word).
  v64 = clos_UpdateByte /\ v' = bvlSem_RefPtr v724 ptr2 /\ vs1 =
  [bvlSem_Number i1; bvlSem_Number (&(w2n w))] /\ FLOOKUP (bvlSem_state_refs
  s) ptr2 = SOME (bvlSem_ByteArray f bs) /\ &0 <= i1 /\ i1 < &(LENGTH bs)
  /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr2,bvlSem_ByteArray f (LUPDATE w (num_of_int i1) bs)))) s = s') \/
  (?(wss:((8 word) list) list). v64 = clos_ConcatByteVec /\ vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list v' = SOME
  (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP (bvlSem_state_refs s)) ps = MAP
  (SOME o bvlSem_ByteArray T) wss) = SOME wss /\ bvlSem_RefPtr T (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (FLAT wss)))) s =
  s') \/ (?(v468:bool). v64 = clos_CopyByte v468 /\ ((?(v790:bool) (src:num)
  (len'':int) (srcoff':int) (v131:bool) (ws:(8 word) list) (ds:(8 word)
  list). v468 /\ v' = bvlSem_RefPtr v790 src /\ vs1 = [bvlSem_Number srcoff';
  bvlSem_Number len''] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v131 ws) /\ copy_array (ws,srcoff') len'' NONE = SOME ds
  /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T ds))) s
  = s') \/ (?(v790:bool) (src:num) (v844:bool) (dst:num) (dstoff:int)
  (len':int) (srcoff:int) (v171:bool) (ws:(8 word) list) (fl:bool) (ds:(8
  word) list) (ds':(8 word) list). ~v468 /\ v' = bvlSem_RefPtr v790 src
  /\ vs1 = [bvlSem_Number srcoff; bvlSem_Number len'; bvlSem_RefPtr v844 dst;
  bvlSem_Number dstoff] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v171 ws) /\ FLOOKUP (bvlSem_state_refs s) dst = SOME
  (bvlSem_ByteArray fl ds) /\ copy_array (ws,srcoff) len' (SOME (ds,dstoff))
  = SOME ds' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (dst,bvlSem_ByteArray fl ds'))) s = s'))) \/
  (?(ns:num list). v64 = clos_FromListByte /\ vs1 = [] /\ some (\(ns:num
  list). bvlSem_v_to_list v' = SOME (MAP (bvlSem_Number o int_of_num) ns)
  /\ ALL (\(n:num). n < 256) ns) = SOME ns /\ bvlSem_RefPtr T (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (MAP n2w ns)))) s
  = s') \/ (?(v920:bool) (ptr1:num) (f:bool) (bs:(8 word) list). v64 =
  clos_ToListByte /\ v' = bvlSem_RefPtr v920 ptr1 /\ vs1 = [] /\ FLOOKUP
  (bvlSem_state_refs s) ptr1 = SOME (bvlSem_ByteArray f bs)
  /\ bvlSem_list_to_v (MAP (\(b:8 word). bvlSem_Number (&(w2n b))) bs) = v
  /\ s = s') \/ (?(b'':bool) (cmp:opb) (v942:bool) (s1:num) (v960:bool)
  (s2:num) (v171:bool) (ws1:(8 word) list) (v391:bool) (ws2:(8 word) list).
  v64 = clos_StringCmp b'' cmp /\ v' = bvlSem_RefPtr v942 s1 /\ vs1 =
  [bvlSem_RefPtr v960 s2] /\ FLOOKUP (bvlSem_state_refs s) s1 = SOME
  (bvlSem_ByteArray v171 ws1) /\ FLOOKUP (bvlSem_state_refs s) s2 = SOME
  (bvlSem_ByteArray v391 ws2) /\ bvlSem_Boolv (str_cmp b'' cmp (implode (MAP
  (CHR o w2n) ws1)) (implode (MAP (CHR o w2n) ws2))) = v /\ s = s') \/
  (?(v982:bool) (dst':num) (v1000:bool) (src':num) (v171:bool) (ws:(8 word)
  list) (fl:bool) (ds:(8 word) list) (ds1:(8 word) list). v64 = clos_XorByte
  /\ v' = bvlSem_RefPtr v982 dst' /\ vs1 = [bvlSem_RefPtr v1000 src']
  /\ FLOOKUP (bvlSem_state_refs s) src' = SOME (bvlSem_ByteArray v171 ws)
  /\ FLOOKUP (bvlSem_state_refs s) dst' = SOME (bvlSem_ByteArray fl ds)
  /\ xor_bytes ws ds = SOME ds1 /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd
  (K (bvlSem_state_refs s |+ (dst',bvlSem_ByteArray fl ds1))) s = s') \/
  (?(v261:bool) (ptr:num) (i:int) (ws3:bvlSem_v list). v64 =
  clos_BoundsCheckArray /\ v' = bvlSem_RefPtr v261 ptr /\ vs1 =
  [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray ws3) /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ws3)) = v
  /\ s = s') \/ (?(v471:bool) (v261:bool) (ptr:num) (i:int) (v131:bool)
  (ws:(8 word) list). v64 = clos_BoundsCheckByte v471 /\ v' = bvlSem_RefPtr
  v261 ptr /\ vs1 = [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr =
  SOME (bvlSem_ByteArray v131 ws) /\ bvlSem_Boolv (&0 <= i /\ (~v471 \/ i <=
  &(LENGTH ws)) /\ (v471 \/ i < &(LENGTH ws))) = v /\ s = s') \/
  (?(v1021:int) (v1035:int). v64 = clos_ConfigGC /\ vs1 = [bvlSem_Number
  v1021] /\ v' = bvlSem_Number v1035 /\ bvlSem_Unit = v /\ s = s'))) \/ op =
  clos_Install /\ bvlSem_do_install (CONS v' vs1) s = Rval (v,s') \/
  (?(v65:ast_thunk_op). op = clos_ThunkOp v65 /\ (match v65 with AllocThunk m
  -> (if bvlSem_bad_thunk_update m v' (bvlSem_state_refs s) then (match vs1
  with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr (Rabort
  Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_Thunk m v'))) s) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error))) | UpdateThunk m' -> (match vs1 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v'' v31) -> (match v' with bvlSem_Number v39
  -> Rerr (Rabort Rtype_error) | bvlSem_Word64 v40 -> Rerr (Rabort
  Rtype_error) | bvlSem_Block v41 v42 -> Rerr (Rabort Rtype_error) |
  bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error) | bvlSem_RefPtr v44 y1 ->
  COND v44 (\(ptr:num). (match v31 with [] -> Rerr (Rabort Rtype_error) |
  (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if bvlSem_bad_thunk_update
  m' v'' (bvlSem_state_refs s) then \(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)) else
  \(ptr:num). (match v31 with [] -> (match FLOOKUP (bvlSem_state_refs s) ptr
  with NONE -> Rerr (Rabort Rtype_error) | SOME v2 -> (match v2 with
  bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) | bvlSem_ByteArray v14
  v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16 v17 -> (match v16 with
  Evaluated -> Rerr (Rabort Rtype_error) | NotEvaluated -> Rval
  (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr,bvlSem_Thunk m' v''))) s)) | bvlSem_MutBlock v18 v19 v20 v21 v22 ->
  Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)))
  y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) = Rval (v,s'))) /\ (~(v' =
  bvlSem_Boolv T) /\ ~(v' = bvlSem_Boolv F) \/ (~(v' = bvlSem_Boolv F) \/
  (?(n4:mlstring) (v86:bool) (cptr:num) (v104:bool) (ptr6:num) (l:(8 word)
  list) (l3:(8 word) list) (ffi':'b ffi_state) (ws':(8 word) list). op =
  clos_FFI n4 /\ bvlSem_Boolv F = bvlSem_RefPtr v86 cptr /\ vs1 =
  [bvlSem_RefPtr v104 ptr6] /\ FLOOKUP (bvlSem_state_refs s) cptr = SOME
  (bvlSem_ByteArray T l) /\ FLOOKUP (bvlSem_state_refs s) ptr6 = SOME
  (bvlSem_ByteArray F l3) /\ call_FFI (bvlSem_state_ffi s) (ffi_ExtCall n4) l
  l3 = FFI_return ffi' ws' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr6,bvlSem_ByteArray F ws')))
  (bvlSem_state_ffi_fupd (K ffi') s) = s') \/ (?(intop:clos_int_op). op =
  clos_IntOp intop /\ bvlSem_do_int_app intop (CONS (bvlSem_Boolv F) vs1) =
  SOME v /\ s = s') \/ (?(wordop:clos_word_op). op = clos_WordOp wordop
  /\ bvlSem_do_word_app wordop (CONS (bvlSem_Boolv F) vs1) = SOME v /\ s =
  s') \/ (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(tag:num). v62 =
  clos_Cons tag /\ bvlSem_Block tag (CONS (bvlSem_Boolv F) vs1) = v /\ s =
  s') \/ (?(n'':num). v62 = clos_ElemAt n'' /\ vs1 = [] /\ ((?(tag5:num)
  (xs6:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag5 xs6 /\ n'' < LENGTH
  xs6 /\ EL n'' xs6 = v /\ s = s') \/ (?(v154:bool) (ptr':num) (xs1:bvlSem_v
  list). bvlSem_Boolv F = bvlSem_RefPtr v154 ptr' /\ FLOOKUP
  (bvlSem_state_refs s) ptr' = SOME (bvlSem_ValueArray xs1) /\ n'' < LENGTH
  xs1 /\ EL n'' xs1 = v /\ s = s'))) \/ (?(n3:num) (l':num) (tag4:num)
  (xs5:bvlSem_v list). v62 = clos_TagLenEq n3 l' /\ bvlSem_Boolv F =
  bvlSem_Block tag4 xs5 /\ vs1 = [] /\ bvlSem_Boolv (tag4 = n3 /\ LENGTH xs5
  = l') = v /\ s = s') \/ (?(l2:num) (tag3:num) (xs4:bvlSem_v list). v62 =
  clos_LenEq l2 /\ bvlSem_Boolv F = bvlSem_Block tag3 xs4 /\ vs1 = []
  /\ bvlSem_Boolv (LENGTH xs4 = l2) = v /\ s = s') \/ (?(n2:num) (tag2:num)
  (xs3:bvlSem_v list). v62 = clos_TagEq n2 /\ bvlSem_Boolv F = bvlSem_Block
  tag2 xs3 /\ vs1 = [] /\ bvlSem_Boolv (tag2 = n2) = v /\ s = s') \/
  (?(tag1:num) (xs2:bvlSem_v list). v62 = clos_LengthBlock /\ bvlSem_Boolv F
  = bvlSem_Block tag1 xs2 /\ vs1 = [] /\ bvlSem_Number (&(LENGTH xs2)) = v
  /\ s = s') \/ (?(test:ast_test) (v24:bvlSem_v) (l1:bvlSem_v list). v62 =
  clos_BoolTest test /\ vs1 = CONS v24 l1 /\ (v24 = bvlSem_Boolv T \/ v24 =
  bvlSem_Boolv F) /\ (~(v24 = bvlSem_Boolv T) /\ ~(v24 = bvlSem_Boolv F) \/
  l1 = [] /\ bvlSem_Boolv (bvlSem_Boolv F = v24) = v /\ s = s')) \/ v62 =
  clos_BoolNot /\ vs1 = [] /\ bvlSem_Boolv T = v /\ s = s' \/ (?(tag:num)
  (ys:bvlSem_v list) (i:int). v62 = clos_BoundsCheckBlock /\ bvlSem_Boolv F =
  bvlSem_Block tag ys /\ vs1 = [bvlSem_Number i] /\ bvlSem_Boolv (&0 <= i
  /\ i < &(LENGTH ys)) = v /\ s = s') \/ (?(tag':num) (v286:num)
  (xs':bvlSem_v list) (xs1:bvlSem_v list) (len:int) (lower:int). v62 =
  clos_ConsExtend tag' /\ bvlSem_Boolv F = bvlSem_Block v286 xs' /\ vs1 =
  CONS (bvlSem_Number lower) (CONS (bvlSem_Number len) (CONS (bvlSem_Number
  (&(LENGTH xs1) + len)) xs1)) /\ ~(lower < &0) /\ ~(len < &0) /\ ~(lower +
  len > &(LENGTH xs')) /\ ~(&(LENGTH xs1) + len = &0) /\ bvlSem_Block tag'
  (APPEND xs1 (TAKE (num_of_int len) (DROP (num_of_int lower) xs'))) = v /\ s
  = s') \/ (?(n1:num) (vs:bvlSem_v list). v62 = clos_FromList n1 /\ vs1 = []
  /\ bvlSem_v_to_list (bvlSem_Boolv F) = SOME vs /\ bvlSem_Block n1 vs = v
  /\ s = s') \/ (?(x2:bvlSem_v) (xs1:bvlSem_v list) (ys:bvlSem_v list). v62 =
  clos_ListAppend /\ vs1 = [x2] /\ bvlSem_v_to_list (bvlSem_Boolv F) = SOME
  xs1 /\ bvlSem_v_to_list x2 = SOME ys /\ bvlSem_list_to_v (APPEND xs1 ys) =
  v /\ s = s') \/ (?(x2':bvlSem_v) (b1:bool). v62 = clos_Equal /\ vs1 = [x2']
  /\ bvlSem_do_eq (bvlSem_state_refs s) (bvlSem_Boolv F) x2' = Eq_val b1
  /\ bvlSem_Boolv b1 = v /\ s = s') \/ (?(v132:const_part). v62 =
  clos_EqualConst v132 /\ vs1 = [] /\ ((?(i:int) (j1:int). v132 = clos_Int i
  /\ bvlSem_Boolv F = bvlSem_Number j1 /\ bvlSem_Boolv (i = j1) = v /\ s =
  s') \/ (?(i5:mlstring) (v221:bool) (p:num) (l:(8 word) list). v132 =
  clos_Str i5 /\ bvlSem_Boolv F = bvlSem_RefPtr v221 p /\ FLOOKUP
  (bvlSem_state_refs s) p = SOME (bvlSem_ByteArray T l) /\ bvlSem_Boolv (l =
  MAP (n2w o ORD) (explode i5)) = v /\ s = s') \/ (?(i7:64 word) (j:64 word).
  v132 = clos_W64 i7 /\ bvlSem_Boolv F = bvlSem_Word64 j /\ bvlSem_Boolv (i7
  = j) = v /\ s = s'))))) \/ (?(v63:glob_op). op = clos_GlobOp v63 /\ vs1 =
  [] /\ ((?(v430:num) (i:int). v63 = clos_Global v430 /\ bvlSem_Boolv F =
  bvlSem_Number i /\ ~(i < &0) /\ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME (SOME v) /\ s = s') \/
  (?(n':num) (v23:bvlSem_v option). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = SOME v23 /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (LUPDATE (SOME (bvlSem_Boolv F)) n'
  (bvlSem_state_globals s))) s = s') \/ (?(i':int). v63 = clos_AllocGlobal
  /\ bvlSem_Boolv F = bvlSem_Number i' /\ ~(i' < &0) /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (APPEND (bvlSem_state_globals s) (REPLICATE
  (num_of_int i') NONE))) s = s'))) \/ (?(v64:clos_mem_op). op = clos_MemOp
  v64 /\ (v64 = clos_Ref /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs
  s |+ ((minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_ValueArray (CONS (bvlSem_Boolv F) vs1)))) s = s' \/
  (?(v490:bool) (ptr5:num) (x:bvlSem_v) (i6:int) (xs1:bvlSem_v list). v64 =
  clos_Update /\ bvlSem_Boolv F = bvlSem_RefPtr v490 ptr5 /\ vs1 =
  [bvlSem_Number i6; x] /\ FLOOKUP (bvlSem_state_refs s) ptr5 = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i6 /\ i6 < &(LENGTH xs1) /\ bvlSem_Unit =
  v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr5,bvlSem_ValueArray (LUPDATE x (num_of_int i6) xs1)))) s = s') \/
  (?(i'':int). v64 = clos_El /\ vs1 = [bvlSem_Number i''] /\ ((?(tag'':num)
  (xs'':bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag'' xs'' /\ (&0 <=
  i'' /\ num_of_int i'' < LENGTH xs'') /\ EL (num_of_int i'') xs'' = v /\ s =
  s') \/ (?(v556:bool) (ptr:num) (xs1:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_RefPtr v556 ptr /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i'' /\ i'' < &(LENGTH xs1) /\ EL
  (num_of_int i'') xs1 = v /\ s = s'))) \/ (?(v574:bool) (ptr'':num)
  (xs1:bvlSem_v list). v64 = clos_Length /\ bvlSem_Boolv F = bvlSem_RefPtr
  v574 ptr'' /\ vs1 = [] /\ FLOOKUP (bvlSem_state_refs s) ptr'' = SOME
  (bvlSem_ValueArray xs1) /\ bvlSem_Number (&(LENGTH xs1)) = v /\ s = s') \/
  (?(v596:bool) (ptr4:num) (v131:bool) (xs:(8 word) list). v64 =
  clos_LengthByte /\ bvlSem_Boolv F = bvlSem_RefPtr v596 ptr4 /\ vs1 = []
  /\ FLOOKUP (bvlSem_state_refs s) ptr4 = SOME (bvlSem_ByteArray v131 xs)
  /\ bvlSem_Number (&(LENGTH xs)) = v /\ s = s') \/ (?(i4:int) (w:8 word).
  v64 = clos_RefByte F /\ vs1 = [bvlSem_Number (&(w2n w))] /\ bvlSem_Boolv F
  = bvlSem_Number i4 /\ &0 <= i4 /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr
  IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ByteArray F (REPLICATE (num_of_int i4) w))))
  s = s') \/ (?(v'':bvlSem_v) (i3:int). v64 = clos_RefArray /\ vs1 = [v'']
  /\ bvlSem_Boolv F = bvlSem_Number i3 /\ &0 <= i3 /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ValueArray (REPLICATE
  (num_of_int i3) v'')))) s = s') \/ (?(v684:bool) (ptr3:num) (i2:int)
  (v131:bool) (ws:(8 word) list). v64 = clos_DerefByte /\ bvlSem_Boolv F =
  bvlSem_RefPtr v684 ptr3 /\ vs1 = [bvlSem_Number i2] /\ FLOOKUP
  (bvlSem_state_refs s) ptr3 = SOME (bvlSem_ByteArray v131 ws) /\ &0 <= i2
  /\ i2 < &(LENGTH ws) /\ bvlSem_Number (&(w2n (EL (num_of_int i2) ws))) = v
  /\ s = s') \/ (?(v724:bool) (ptr2:num) (i1:int) (f:bool) (bs:(8 word) list)
  (w:8 word). v64 = clos_UpdateByte /\ bvlSem_Boolv F = bvlSem_RefPtr v724
  ptr2 /\ vs1 = [bvlSem_Number i1; bvlSem_Number (&(w2n w))] /\ FLOOKUP
  (bvlSem_state_refs s) ptr2 = SOME (bvlSem_ByteArray f bs) /\ &0 <= i1 /\ i1
  < &(LENGTH bs) /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr2,bvlSem_ByteArray f (LUPDATE w (num_of_int i1)
  bs)))) s = s') \/ (?(wss:((8 word) list) list). v64 = clos_ConcatByteVec
  /\ vs1 = [] /\ some (\(wss:((8 word) list) list). ?(ps:num list).
  bvlSem_v_to_list (bvlSem_Boolv F) = SOME (MAP (bvlSem_RefPtr T) ps) /\ MAP
  (FLOOKUP (bvlSem_state_refs s)) ps = MAP (SOME o bvlSem_ByteArray T) wss) =
  SOME wss /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs
  s |+ ((minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_ByteArray T (FLAT wss)))) s = s') \/ (?(v468:bool). v64 =
  clos_CopyByte v468 /\ ((?(v790:bool) (src:num) (len'':int) (srcoff':int)
  (v131:bool) (ws:(8 word) list) (ds:(8 word) list). v468 /\ bvlSem_Boolv F =
  bvlSem_RefPtr v790 src /\ vs1 = [bvlSem_Number srcoff'; bvlSem_Number
  len''] /\ FLOOKUP (bvlSem_state_refs s) src = SOME (bvlSem_ByteArray v131
  ws) /\ copy_array (ws,srcoff') len'' NONE = SOME ds /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T ds))) s = s') \/
  (?(v790:bool) (src:num) (v844:bool) (dst:num) (dstoff:int) (len':int)
  (srcoff:int) (v171:bool) (ws:(8 word) list) (fl:bool) (ds:(8 word) list)
  (ds':(8 word) list). ~v468 /\ bvlSem_Boolv F = bvlSem_RefPtr v790 src
  /\ vs1 = [bvlSem_Number srcoff; bvlSem_Number len'; bvlSem_RefPtr v844 dst;
  bvlSem_Number dstoff] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v171 ws) /\ FLOOKUP (bvlSem_state_refs s) dst = SOME
  (bvlSem_ByteArray fl ds) /\ copy_array (ws,srcoff) len' (SOME (ds,dstoff))
  = SOME ds' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (dst,bvlSem_ByteArray fl ds'))) s = s'))) \/
  (?(ns:num list). v64 = clos_FromListByte /\ vs1 = [] /\ some (\(ns:num
  list). bvlSem_v_to_list (bvlSem_Boolv F) = SOME (MAP (bvlSem_Number o
  int_of_num) ns) /\ ALL (\(n:num). n < 256) ns) = SOME ns /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (MAP n2w ns)))) s
  = s') \/ (?(v920:bool) (ptr1:num) (f:bool) (bs:(8 word) list). v64 =
  clos_ToListByte /\ bvlSem_Boolv F = bvlSem_RefPtr v920 ptr1 /\ vs1 = []
  /\ FLOOKUP (bvlSem_state_refs s) ptr1 = SOME (bvlSem_ByteArray f bs)
  /\ bvlSem_list_to_v (MAP (\(b:8 word). bvlSem_Number (&(w2n b))) bs) = v
  /\ s = s') \/ (?(b'':bool) (cmp:opb) (v942:bool) (s1:num) (v960:bool)
  (s2:num) (v171:bool) (ws1:(8 word) list) (v391:bool) (ws2:(8 word) list).
  v64 = clos_StringCmp b'' cmp /\ bvlSem_Boolv F = bvlSem_RefPtr v942 s1
  /\ vs1 = [bvlSem_RefPtr v960 s2] /\ FLOOKUP (bvlSem_state_refs s) s1 = SOME
  (bvlSem_ByteArray v171 ws1) /\ FLOOKUP (bvlSem_state_refs s) s2 = SOME
  (bvlSem_ByteArray v391 ws2) /\ bvlSem_Boolv (str_cmp b'' cmp (implode (MAP
  (CHR o w2n) ws1)) (implode (MAP (CHR o w2n) ws2))) = v /\ s = s') \/
  (?(v982:bool) (dst':num) (v1000:bool) (src':num) (v171:bool) (ws:(8 word)
  list) (fl:bool) (ds:(8 word) list) (ds1:(8 word) list). v64 = clos_XorByte
  /\ bvlSem_Boolv F = bvlSem_RefPtr v982 dst' /\ vs1 = [bvlSem_RefPtr v1000
  src'] /\ FLOOKUP (bvlSem_state_refs s) src' = SOME (bvlSem_ByteArray v171
  ws) /\ FLOOKUP (bvlSem_state_refs s) dst' = SOME (bvlSem_ByteArray fl ds)
  /\ xor_bytes ws ds = SOME ds1 /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd
  (K (bvlSem_state_refs s |+ (dst',bvlSem_ByteArray fl ds1))) s = s') \/
  (?(v261:bool) (ptr:num) (i:int) (ws3:bvlSem_v list). v64 =
  clos_BoundsCheckArray /\ bvlSem_Boolv F = bvlSem_RefPtr v261 ptr /\ vs1 =
  [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray ws3) /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ws3)) = v
  /\ s = s') \/ (?(v471:bool) (v261:bool) (ptr:num) (i:int) (v131:bool)
  (ws:(8 word) list). v64 = clos_BoundsCheckByte v471 /\ bvlSem_Boolv F =
  bvlSem_RefPtr v261 ptr /\ vs1 = [bvlSem_Number i] /\ FLOOKUP
  (bvlSem_state_refs s) ptr = SOME (bvlSem_ByteArray v131 ws) /\ bvlSem_Boolv
  (&0 <= i /\ (~v471 \/ i <= &(LENGTH ws)) /\ (v471 \/ i < &(LENGTH ws))) = v
  /\ s = s') \/ (?(v1021:int) (v1035:int). v64 = clos_ConfigGC /\ vs1 =
  [bvlSem_Number v1021] /\ bvlSem_Boolv F = bvlSem_Number v1035
  /\ bvlSem_Unit = v /\ s = s'))) \/ op = clos_Install /\ bvlSem_do_install
  (CONS (bvlSem_Boolv F) vs1) s = Rval (v,s') \/ (?(v65:ast_thunk_op). op =
  clos_ThunkOp v65 /\ (match v65 with AllocThunk m -> (if
  bvlSem_bad_thunk_update m (bvlSem_Boolv F) (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m (bvlSem_Boolv F)))) s)
  | (CONS v26 v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match
  vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v'' v31) -> (match
  bvlSem_Boolv F with bvlSem_Number v39 -> Rerr (Rabort Rtype_error) |
  bvlSem_Word64 v40 -> Rerr (Rabort Rtype_error) | bvlSem_Block v41 v42 ->
  Rerr (Rabort Rtype_error) | bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error)
  | bvlSem_RefPtr v44 y1 -> COND v44 (\(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if
  bvlSem_bad_thunk_update m' v'' (bvlSem_state_refs s) then \(ptr:num).
  (match v31 with [] -> Rerr (Rabort Rtype_error) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error)) else \(ptr:num). (match v31 with [] -> (match FLOOKUP
  (bvlSem_state_refs s) ptr with NONE -> Rerr (Rabort Rtype_error) | SOME v2
  -> (match v2 with bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) |
  bvlSem_ByteArray v14 v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16
  v17 -> (match v16 with Evaluated -> Rerr (Rabort Rtype_error) |
  NotEvaluated -> Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m' v''))) s)) | bvlSem_MutBlock
  v18 v19 v20 v21 v22 -> Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error))) y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) =
  Rval (v,s'))) /\ (v' = bvlSem_Boolv F \/ (~(v' = bvlSem_Boolv T) \/
  (?(n4:mlstring) (v86:bool) (cptr:num) (v104:bool) (ptr6:num) (l:(8 word)
  list) (l3:(8 word) list) (ffi':'b ffi_state) (ws':(8 word) list). op =
  clos_FFI n4 /\ bvlSem_Boolv T = bvlSem_RefPtr v86 cptr /\ vs1 =
  [bvlSem_RefPtr v104 ptr6] /\ FLOOKUP (bvlSem_state_refs s) cptr = SOME
  (bvlSem_ByteArray T l) /\ FLOOKUP (bvlSem_state_refs s) ptr6 = SOME
  (bvlSem_ByteArray F l3) /\ call_FFI (bvlSem_state_ffi s) (ffi_ExtCall n4) l
  l3 = FFI_return ffi' ws' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr6,bvlSem_ByteArray F ws')))
  (bvlSem_state_ffi_fupd (K ffi') s) = s') \/ (?(intop:clos_int_op). op =
  clos_IntOp intop /\ bvlSem_do_int_app intop (CONS (bvlSem_Boolv T) vs1) =
  SOME v /\ s = s') \/ (?(wordop:clos_word_op). op = clos_WordOp wordop
  /\ bvlSem_do_word_app wordop (CONS (bvlSem_Boolv T) vs1) = SOME v /\ s =
  s') \/ (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(tag:num). v62 =
  clos_Cons tag /\ bvlSem_Block tag (CONS (bvlSem_Boolv T) vs1) = v /\ s =
  s') \/ (?(n'':num). v62 = clos_ElemAt n'' /\ vs1 = [] /\ ((?(tag5:num)
  (xs6:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag5 xs6 /\ n'' < LENGTH
  xs6 /\ EL n'' xs6 = v /\ s = s') \/ (?(v154:bool) (ptr':num) (xs1:bvlSem_v
  list). bvlSem_Boolv T = bvlSem_RefPtr v154 ptr' /\ FLOOKUP
  (bvlSem_state_refs s) ptr' = SOME (bvlSem_ValueArray xs1) /\ n'' < LENGTH
  xs1 /\ EL n'' xs1 = v /\ s = s'))) \/ (?(n3:num) (l':num) (tag4:num)
  (xs5:bvlSem_v list). v62 = clos_TagLenEq n3 l' /\ bvlSem_Boolv T =
  bvlSem_Block tag4 xs5 /\ vs1 = [] /\ bvlSem_Boolv (tag4 = n3 /\ LENGTH xs5
  = l') = v /\ s = s') \/ (?(l2:num) (tag3:num) (xs4:bvlSem_v list). v62 =
  clos_LenEq l2 /\ bvlSem_Boolv T = bvlSem_Block tag3 xs4 /\ vs1 = []
  /\ bvlSem_Boolv (LENGTH xs4 = l2) = v /\ s = s') \/ (?(n2:num) (tag2:num)
  (xs3:bvlSem_v list). v62 = clos_TagEq n2 /\ bvlSem_Boolv T = bvlSem_Block
  tag2 xs3 /\ vs1 = [] /\ bvlSem_Boolv (tag2 = n2) = v /\ s = s') \/
  (?(tag1:num) (xs2:bvlSem_v list). v62 = clos_LengthBlock /\ bvlSem_Boolv T
  = bvlSem_Block tag1 xs2 /\ vs1 = [] /\ bvlSem_Number (&(LENGTH xs2)) = v
  /\ s = s') \/ (?(test:ast_test) (v24:bvlSem_v) (l1:bvlSem_v list). v62 =
  clos_BoolTest test /\ vs1 = CONS v24 l1 /\ (v24 = bvlSem_Boolv T \/ v24 =
  bvlSem_Boolv F) /\ (~(v24 = bvlSem_Boolv T) /\ ~(v24 = bvlSem_Boolv F) \/
  l1 = [] /\ bvlSem_Boolv (bvlSem_Boolv T = v24) = v /\ s = s')) \/ v62 =
  clos_BoolNot /\ vs1 = [] /\ bvlSem_Boolv F = v /\ s = s' \/ (?(tag:num)
  (ys:bvlSem_v list) (i:int). v62 = clos_BoundsCheckBlock /\ bvlSem_Boolv T =
  bvlSem_Block tag ys /\ vs1 = [bvlSem_Number i] /\ bvlSem_Boolv (&0 <= i
  /\ i < &(LENGTH ys)) = v /\ s = s') \/ (?(tag':num) (v286:num)
  (xs':bvlSem_v list) (xs1:bvlSem_v list) (len:int) (lower:int). v62 =
  clos_ConsExtend tag' /\ bvlSem_Boolv T = bvlSem_Block v286 xs' /\ vs1 =
  CONS (bvlSem_Number lower) (CONS (bvlSem_Number len) (CONS (bvlSem_Number
  (&(LENGTH xs1) + len)) xs1)) /\ ~(lower < &0) /\ ~(len < &0) /\ ~(lower +
  len > &(LENGTH xs')) /\ ~(&(LENGTH xs1) + len = &0) /\ bvlSem_Block tag'
  (APPEND xs1 (TAKE (num_of_int len) (DROP (num_of_int lower) xs'))) = v /\ s
  = s') \/ (?(n1:num) (vs:bvlSem_v list). v62 = clos_FromList n1 /\ vs1 = []
  /\ bvlSem_v_to_list (bvlSem_Boolv T) = SOME vs /\ bvlSem_Block n1 vs = v
  /\ s = s') \/ (?(x2:bvlSem_v) (xs1:bvlSem_v list) (ys:bvlSem_v list). v62 =
  clos_ListAppend /\ vs1 = [x2] /\ bvlSem_v_to_list (bvlSem_Boolv T) = SOME
  xs1 /\ bvlSem_v_to_list x2 = SOME ys /\ bvlSem_list_to_v (APPEND xs1 ys) =
  v /\ s = s') \/ (?(x2':bvlSem_v) (b1:bool). v62 = clos_Equal /\ vs1 = [x2']
  /\ bvlSem_do_eq (bvlSem_state_refs s) (bvlSem_Boolv T) x2' = Eq_val b1
  /\ bvlSem_Boolv b1 = v /\ s = s') \/ (?(v132:const_part). v62 =
  clos_EqualConst v132 /\ vs1 = [] /\ ((?(i:int) (j1:int). v132 = clos_Int i
  /\ bvlSem_Boolv T = bvlSem_Number j1 /\ bvlSem_Boolv (i = j1) = v /\ s =
  s') \/ (?(i5:mlstring) (v221:bool) (p:num) (l:(8 word) list). v132 =
  clos_Str i5 /\ bvlSem_Boolv T = bvlSem_RefPtr v221 p /\ FLOOKUP
  (bvlSem_state_refs s) p = SOME (bvlSem_ByteArray T l) /\ bvlSem_Boolv (l =
  MAP (n2w o ORD) (explode i5)) = v /\ s = s') \/ (?(i7:64 word) (j:64 word).
  v132 = clos_W64 i7 /\ bvlSem_Boolv T = bvlSem_Word64 j /\ bvlSem_Boolv (i7
  = j) = v /\ s = s'))))) \/ (?(v63:glob_op). op = clos_GlobOp v63 /\ vs1 =
  [] /\ ((?(v430:num) (i:int). v63 = clos_Global v430 /\ bvlSem_Boolv T =
  bvlSem_Number i /\ ~(i < &0) /\ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME (SOME v) /\ s = s') \/
  (?(n':num) (v23:bvlSem_v option). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = SOME v23 /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (LUPDATE (SOME (bvlSem_Boolv T)) n'
  (bvlSem_state_globals s))) s = s') \/ (?(i':int). v63 = clos_AllocGlobal
  /\ bvlSem_Boolv T = bvlSem_Number i' /\ ~(i' < &0) /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (APPEND (bvlSem_state_globals s) (REPLICATE
  (num_of_int i') NONE))) s = s'))) \/ (?(v64:clos_mem_op). op = clos_MemOp
  v64 /\ (v64 = clos_Ref /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs
  s |+ ((minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_ValueArray (CONS (bvlSem_Boolv T) vs1)))) s = s' \/
  (?(v490:bool) (ptr5:num) (x:bvlSem_v) (i6:int) (xs1:bvlSem_v list). v64 =
  clos_Update /\ bvlSem_Boolv T = bvlSem_RefPtr v490 ptr5 /\ vs1 =
  [bvlSem_Number i6; x] /\ FLOOKUP (bvlSem_state_refs s) ptr5 = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i6 /\ i6 < &(LENGTH xs1) /\ bvlSem_Unit =
  v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr5,bvlSem_ValueArray (LUPDATE x (num_of_int i6) xs1)))) s = s') \/
  (?(i'':int). v64 = clos_El /\ vs1 = [bvlSem_Number i''] /\ ((?(tag'':num)
  (xs'':bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag'' xs'' /\ (&0 <=
  i'' /\ num_of_int i'' < LENGTH xs'') /\ EL (num_of_int i'') xs'' = v /\ s =
  s') \/ (?(v556:bool) (ptr:num) (xs1:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_RefPtr v556 ptr /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i'' /\ i'' < &(LENGTH xs1) /\ EL
  (num_of_int i'') xs1 = v /\ s = s'))) \/ (?(v574:bool) (ptr'':num)
  (xs1:bvlSem_v list). v64 = clos_Length /\ bvlSem_Boolv T = bvlSem_RefPtr
  v574 ptr'' /\ vs1 = [] /\ FLOOKUP (bvlSem_state_refs s) ptr'' = SOME
  (bvlSem_ValueArray xs1) /\ bvlSem_Number (&(LENGTH xs1)) = v /\ s = s') \/
  (?(v596:bool) (ptr4:num) (v131:bool) (xs:(8 word) list). v64 =
  clos_LengthByte /\ bvlSem_Boolv T = bvlSem_RefPtr v596 ptr4 /\ vs1 = []
  /\ FLOOKUP (bvlSem_state_refs s) ptr4 = SOME (bvlSem_ByteArray v131 xs)
  /\ bvlSem_Number (&(LENGTH xs)) = v /\ s = s') \/ (?(i4:int) (w:8 word).
  v64 = clos_RefByte F /\ vs1 = [bvlSem_Number (&(w2n w))] /\ bvlSem_Boolv T
  = bvlSem_Number i4 /\ &0 <= i4 /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr
  IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ByteArray F (REPLICATE (num_of_int i4) w))))
  s = s') \/ (?(v'':bvlSem_v) (i3:int). v64 = clos_RefArray /\ vs1 = [v'']
  /\ bvlSem_Boolv T = bvlSem_Number i3 /\ &0 <= i3 /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ValueArray (REPLICATE
  (num_of_int i3) v'')))) s = s') \/ (?(v684:bool) (ptr3:num) (i2:int)
  (v131:bool) (ws:(8 word) list). v64 = clos_DerefByte /\ bvlSem_Boolv T =
  bvlSem_RefPtr v684 ptr3 /\ vs1 = [bvlSem_Number i2] /\ FLOOKUP
  (bvlSem_state_refs s) ptr3 = SOME (bvlSem_ByteArray v131 ws) /\ &0 <= i2
  /\ i2 < &(LENGTH ws) /\ bvlSem_Number (&(w2n (EL (num_of_int i2) ws))) = v
  /\ s = s') \/ (?(v724:bool) (ptr2:num) (i1:int) (f:bool) (bs:(8 word) list)
  (w:8 word). v64 = clos_UpdateByte /\ bvlSem_Boolv T = bvlSem_RefPtr v724
  ptr2 /\ vs1 = [bvlSem_Number i1; bvlSem_Number (&(w2n w))] /\ FLOOKUP
  (bvlSem_state_refs s) ptr2 = SOME (bvlSem_ByteArray f bs) /\ &0 <= i1 /\ i1
  < &(LENGTH bs) /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr2,bvlSem_ByteArray f (LUPDATE w (num_of_int i1)
  bs)))) s = s') \/ (?(wss:((8 word) list) list). v64 = clos_ConcatByteVec
  /\ vs1 = [] /\ some (\(wss:((8 word) list) list). ?(ps:num list).
  bvlSem_v_to_list (bvlSem_Boolv T) = SOME (MAP (bvlSem_RefPtr T) ps) /\ MAP
  (FLOOKUP (bvlSem_state_refs s)) ps = MAP (SOME o bvlSem_ByteArray T) wss) =
  SOME wss /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs
  s |+ ((minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_ByteArray T (FLAT wss)))) s = s') \/ (?(v468:bool). v64 =
  clos_CopyByte v468 /\ ((?(v790:bool) (src:num) (len'':int) (srcoff':int)
  (v131:bool) (ws:(8 word) list) (ds:(8 word) list). v468 /\ bvlSem_Boolv T =
  bvlSem_RefPtr v790 src /\ vs1 = [bvlSem_Number srcoff'; bvlSem_Number
  len''] /\ FLOOKUP (bvlSem_state_refs s) src = SOME (bvlSem_ByteArray v131
  ws) /\ copy_array (ws,srcoff') len'' NONE = SOME ds /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T ds))) s = s') \/
  (?(v790:bool) (src:num) (v844:bool) (dst:num) (dstoff:int) (len':int)
  (srcoff:int) (v171:bool) (ws:(8 word) list) (fl:bool) (ds:(8 word) list)
  (ds':(8 word) list). ~v468 /\ bvlSem_Boolv T = bvlSem_RefPtr v790 src
  /\ vs1 = [bvlSem_Number srcoff; bvlSem_Number len'; bvlSem_RefPtr v844 dst;
  bvlSem_Number dstoff] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v171 ws) /\ FLOOKUP (bvlSem_state_refs s) dst = SOME
  (bvlSem_ByteArray fl ds) /\ copy_array (ws,srcoff) len' (SOME (ds,dstoff))
  = SOME ds' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (dst,bvlSem_ByteArray fl ds'))) s = s'))) \/
  (?(ns:num list). v64 = clos_FromListByte /\ vs1 = [] /\ some (\(ns:num
  list). bvlSem_v_to_list (bvlSem_Boolv T) = SOME (MAP (bvlSem_Number o
  int_of_num) ns) /\ ALL (\(n:num). n < 256) ns) = SOME ns /\ bvlSem_RefPtr T
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (MAP n2w ns)))) s
  = s') \/ (?(v920:bool) (ptr1:num) (f:bool) (bs:(8 word) list). v64 =
  clos_ToListByte /\ bvlSem_Boolv T = bvlSem_RefPtr v920 ptr1 /\ vs1 = []
  /\ FLOOKUP (bvlSem_state_refs s) ptr1 = SOME (bvlSem_ByteArray f bs)
  /\ bvlSem_list_to_v (MAP (\(b:8 word). bvlSem_Number (&(w2n b))) bs) = v
  /\ s = s') \/ (?(b'':bool) (cmp:opb) (v942:bool) (s1:num) (v960:bool)
  (s2:num) (v171:bool) (ws1:(8 word) list) (v391:bool) (ws2:(8 word) list).
  v64 = clos_StringCmp b'' cmp /\ bvlSem_Boolv T = bvlSem_RefPtr v942 s1
  /\ vs1 = [bvlSem_RefPtr v960 s2] /\ FLOOKUP (bvlSem_state_refs s) s1 = SOME
  (bvlSem_ByteArray v171 ws1) /\ FLOOKUP (bvlSem_state_refs s) s2 = SOME
  (bvlSem_ByteArray v391 ws2) /\ bvlSem_Boolv (str_cmp b'' cmp (implode (MAP
  (CHR o w2n) ws1)) (implode (MAP (CHR o w2n) ws2))) = v /\ s = s') \/
  (?(v982:bool) (dst':num) (v1000:bool) (src':num) (v171:bool) (ws:(8 word)
  list) (fl:bool) (ds:(8 word) list) (ds1:(8 word) list). v64 = clos_XorByte
  /\ bvlSem_Boolv T = bvlSem_RefPtr v982 dst' /\ vs1 = [bvlSem_RefPtr v1000
  src'] /\ FLOOKUP (bvlSem_state_refs s) src' = SOME (bvlSem_ByteArray v171
  ws) /\ FLOOKUP (bvlSem_state_refs s) dst' = SOME (bvlSem_ByteArray fl ds)
  /\ xor_bytes ws ds = SOME ds1 /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd
  (K (bvlSem_state_refs s |+ (dst',bvlSem_ByteArray fl ds1))) s = s') \/
  (?(v261:bool) (ptr:num) (i:int) (ws3:bvlSem_v list). v64 =
  clos_BoundsCheckArray /\ bvlSem_Boolv T = bvlSem_RefPtr v261 ptr /\ vs1 =
  [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray ws3) /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ws3)) = v
  /\ s = s') \/ (?(v471:bool) (v261:bool) (ptr:num) (i:int) (v131:bool)
  (ws:(8 word) list). v64 = clos_BoundsCheckByte v471 /\ bvlSem_Boolv T =
  bvlSem_RefPtr v261 ptr /\ vs1 = [bvlSem_Number i] /\ FLOOKUP
  (bvlSem_state_refs s) ptr = SOME (bvlSem_ByteArray v131 ws) /\ bvlSem_Boolv
  (&0 <= i /\ (~v471 \/ i <= &(LENGTH ws)) /\ (v471 \/ i < &(LENGTH ws))) = v
  /\ s = s') \/ (?(v1021:int) (v1035:int). v64 = clos_ConfigGC /\ vs1 =
  [bvlSem_Number v1021] /\ bvlSem_Boolv T = bvlSem_Number v1035
  /\ bvlSem_Unit = v /\ s = s'))) \/ op = clos_Install /\ bvlSem_do_install
  (CONS (bvlSem_Boolv T) vs1) s = Rval (v,s') \/ (?(v65:ast_thunk_op). op =
  clos_ThunkOp v65 /\ (match v65 with AllocThunk m -> (if
  bvlSem_bad_thunk_update m (bvlSem_Boolv T) (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m (bvlSem_Boolv T)))) s)
  | (CONS v26 v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match
  vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v'' v31) -> (match
  bvlSem_Boolv T with bvlSem_Number v39 -> Rerr (Rabort Rtype_error) |
  bvlSem_Word64 v40 -> Rerr (Rabort Rtype_error) | bvlSem_Block v41 v42 ->
  Rerr (Rabort Rtype_error) | bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error)
  | bvlSem_RefPtr v44 y1 -> COND v44 (\(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if
  bvlSem_bad_thunk_update m' v'' (bvlSem_state_refs s) then \(ptr:num).
  (match v31 with [] -> Rerr (Rabort Rtype_error) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error)) else \(ptr:num). (match v31 with [] -> (match FLOOKUP
  (bvlSem_state_refs s) ptr with NONE -> Rerr (Rabort Rtype_error) | SOME v2
  -> (match v2 with bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) |
  bvlSem_ByteArray v14 v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16
  v17 -> (match v16 with Evaluated -> Rerr (Rabort Rtype_error) |
  NotEvaluated -> Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m' v''))) s)) | bvlSem_MutBlock
  v18 v19 v20 v21 v22 -> Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error))) y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) =
  Rval (v,s'))) /\ (v' = bvlSem_Boolv T \/ (?(n4:mlstring) (v86:bool)
  (cptr:num) (v104:bool) (ptr6:num) (l:(8 word) list) (l3:(8 word) list)
  (ffi':'b ffi_state) (ws':(8 word) list). op = clos_FFI n4 /\ v' =
  bvlSem_RefPtr v86 cptr /\ vs1 = [bvlSem_RefPtr v104 ptr6] /\ FLOOKUP
  (bvlSem_state_refs s) cptr = SOME (bvlSem_ByteArray T l) /\ FLOOKUP
  (bvlSem_state_refs s) ptr6 = SOME (bvlSem_ByteArray F l3) /\ call_FFI
  (bvlSem_state_ffi s) (ffi_ExtCall n4) l l3 = FFI_return ffi' ws'
  /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr6,bvlSem_ByteArray F ws'))) (bvlSem_state_ffi_fupd (K ffi') s) = s') \/
  (?(intop:clos_int_op). op = clos_IntOp intop /\ bvlSem_do_int_app intop
  (CONS v' vs1) = SOME v /\ s = s') \/ (?(wordop:clos_word_op). op =
  clos_WordOp wordop /\ bvlSem_do_word_app wordop (CONS v' vs1) = SOME v /\ s
  = s') \/ (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(tag:num). v62 =
  clos_Cons tag /\ bvlSem_Block tag (CONS v' vs1) = v /\ s = s') \/
  (?(n'':num). v62 = clos_ElemAt n'' /\ vs1 = [] /\ ((?(tag5:num)
  (xs6:bvlSem_v list). v' = bvlSem_Block tag5 xs6 /\ n'' < LENGTH xs6 /\ EL
  n'' xs6 = v /\ s = s') \/ (?(v154:bool) (ptr':num) (xs1:bvlSem_v list). v'
  = bvlSem_RefPtr v154 ptr' /\ FLOOKUP (bvlSem_state_refs s) ptr' = SOME
  (bvlSem_ValueArray xs1) /\ n'' < LENGTH xs1 /\ EL n'' xs1 = v /\ s = s')))
  \/ (?(n3:num) (l':num) (tag4:num) (xs5:bvlSem_v list). v62 = clos_TagLenEq
  n3 l' /\ v' = bvlSem_Block tag4 xs5 /\ vs1 = [] /\ bvlSem_Boolv (tag4 = n3
  /\ LENGTH xs5 = l') = v /\ s = s') \/ (?(l2:num) (tag3:num) (xs4:bvlSem_v
  list). v62 = clos_LenEq l2 /\ v' = bvlSem_Block tag3 xs4 /\ vs1 = []
  /\ bvlSem_Boolv (LENGTH xs4 = l2) = v /\ s = s') \/ (?(n2:num) (tag2:num)
  (xs3:bvlSem_v list). v62 = clos_TagEq n2 /\ v' = bvlSem_Block tag2 xs3
  /\ vs1 = [] /\ bvlSem_Boolv (tag2 = n2) = v /\ s = s') \/ (?(tag1:num)
  (xs2:bvlSem_v list). v62 = clos_LengthBlock /\ v' = bvlSem_Block tag1 xs2
  /\ vs1 = [] /\ bvlSem_Number (&(LENGTH xs2)) = v /\ s = s') \/
  (?(test:ast_test) (v24:bvlSem_v) (l1:bvlSem_v list). v62 = clos_BoolTest
  test /\ vs1 = CONS v24 l1 /\ (v24 = bvlSem_Boolv T \/ v24 = bvlSem_Boolv F)
  /\ (~(v24 = bvlSem_Boolv T) /\ ~(v24 = bvlSem_Boolv F) \/ l1 = []
  /\ bvlSem_Boolv (v' = v24) = v /\ s = s')) \/ (?(tag:num) (ys:bvlSem_v
  list) (i:int). v62 = clos_BoundsCheckBlock /\ v' = bvlSem_Block tag ys
  /\ vs1 = [bvlSem_Number i] /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ys)) =
  v /\ s = s') \/ (?(tag':num) (v286:num) (xs':bvlSem_v list) (xs1:bvlSem_v
  list) (len:int) (lower:int). v62 = clos_ConsExtend tag' /\ v' =
  bvlSem_Block v286 xs' /\ vs1 = CONS (bvlSem_Number lower) (CONS
  (bvlSem_Number len) (CONS (bvlSem_Number (&(LENGTH xs1) + len)) xs1))
  /\ ~(lower < &0) /\ ~(len < &0) /\ ~(lower + len > &(LENGTH xs'))
  /\ ~(&(LENGTH xs1) + len = &0) /\ bvlSem_Block tag' (APPEND xs1 (TAKE
  (num_of_int len) (DROP (num_of_int lower) xs'))) = v /\ s = s') \/
  (?(n1:num) (vs:bvlSem_v list). v62 = clos_FromList n1 /\ vs1 = []
  /\ bvlSem_v_to_list v' = SOME vs /\ bvlSem_Block n1 vs = v /\ s = s') \/
  (?(x2:bvlSem_v) (xs1:bvlSem_v list) (ys:bvlSem_v list). v62 =
  clos_ListAppend /\ vs1 = [x2] /\ bvlSem_v_to_list v' = SOME xs1
  /\ bvlSem_v_to_list x2 = SOME ys /\ bvlSem_list_to_v (APPEND xs1 ys) = v
  /\ s = s') \/ (?(x2':bvlSem_v) (b1:bool). v62 = clos_Equal /\ vs1 = [x2']
  /\ bvlSem_do_eq (bvlSem_state_refs s) v' x2' = Eq_val b1 /\ bvlSem_Boolv b1
  = v /\ s = s') \/ (?(v132:const_part). v62 = clos_EqualConst v132 /\ vs1 =
  [] /\ ((?(i:int) (j1:int). v132 = clos_Int i /\ v' = bvlSem_Number j1
  /\ bvlSem_Boolv (i = j1) = v /\ s = s') \/ (?(i5:mlstring) (v221:bool)
  (p:num) (l:(8 word) list). v132 = clos_Str i5 /\ v' = bvlSem_RefPtr v221 p
  /\ FLOOKUP (bvlSem_state_refs s) p = SOME (bvlSem_ByteArray T l)
  /\ bvlSem_Boolv (l = MAP (n2w o ORD) (explode i5)) = v /\ s = s') \/
  (?(i7:64 word) (j:64 word). v132 = clos_W64 i7 /\ v' = bvlSem_Word64 j
  /\ bvlSem_Boolv (i7 = j) = v /\ s = s'))))) \/ (?(v63:glob_op). op =
  clos_GlobOp v63 /\ vs1 = [] /\ ((?(v430:num) (i:int). v63 = clos_Global
  v430 /\ v' = bvlSem_Number i /\ ~(i < &0) /\ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME (SOME v) /\ s = s') \/
  (?(n':num) (v23:bvlSem_v option). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = SOME v23 /\ bvlSem_Unit = v
  /\ bvlSem_state_globals_fupd (K (LUPDATE (SOME v') n' (bvlSem_state_globals
  s))) s = s') \/ (?(i':int). v63 = clos_AllocGlobal /\ v' = bvlSem_Number i'
  /\ ~(i' < &0) /\ bvlSem_Unit = v /\ bvlSem_state_globals_fupd (K (APPEND
  (bvlSem_state_globals s) (REPLICATE (num_of_int i') NONE))) s = s'))) \/
  (?(v64:clos_mem_op). op = clos_MemOp v64 /\ (v64 = clos_Ref
  /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ValueArray (CONS v'
  vs1)))) s = s' \/ (?(v490:bool) (ptr5:num) (x:bvlSem_v) (i6:int)
  (xs1:bvlSem_v list). v64 = clos_Update /\ v' = bvlSem_RefPtr v490 ptr5
  /\ vs1 = [bvlSem_Number i6; x] /\ FLOOKUP (bvlSem_state_refs s) ptr5 = SOME
  (bvlSem_ValueArray xs1) /\ &0 <= i6 /\ i6 < &(LENGTH xs1) /\ bvlSem_Unit =
  v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr5,bvlSem_ValueArray (LUPDATE x (num_of_int i6) xs1)))) s = s') \/
  (?(i'':int). v64 = clos_El /\ vs1 = [bvlSem_Number i''] /\ ((?(tag'':num)
  (xs'':bvlSem_v list). v' = bvlSem_Block tag'' xs'' /\ (&0 <= i''
  /\ num_of_int i'' < LENGTH xs'') /\ EL (num_of_int i'') xs'' = v /\ s = s')
  \/ (?(v556:bool) (ptr:num) (xs1:bvlSem_v list). v' = bvlSem_RefPtr v556 ptr
  /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME (bvlSem_ValueArray xs1) /\ &0
  <= i'' /\ i'' < &(LENGTH xs1) /\ EL (num_of_int i'') xs1 = v /\ s = s')))
  \/ (?(v574:bool) (ptr'':num) (xs1:bvlSem_v list). v64 = clos_Length /\ v' =
  bvlSem_RefPtr v574 ptr'' /\ vs1 = [] /\ FLOOKUP (bvlSem_state_refs s) ptr''
  = SOME (bvlSem_ValueArray xs1) /\ bvlSem_Number (&(LENGTH xs1)) = v /\ s =
  s') \/ (?(v596:bool) (ptr4:num) (v131:bool) (xs:(8 word) list). v64 =
  clos_LengthByte /\ v' = bvlSem_RefPtr v596 ptr4 /\ vs1 = [] /\ FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME (bvlSem_ByteArray v131 xs)
  /\ bvlSem_Number (&(LENGTH xs)) = v /\ s = s') \/ (?(i4:int) (w:8 word).
  v64 = clos_RefByte F /\ vs1 = [bvlSem_Number (&(w2n w))] /\ v' =
  bvlSem_Number i4 /\ &0 <= i4 /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr
  IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ByteArray F (REPLICATE (num_of_int i4) w))))
  s = s') \/ (?(v'':bvlSem_v) (i3:int). v64 = clos_RefArray /\ vs1 = [v'']
  /\ v' = bvlSem_Number i3 /\ &0 <= i3 /\ bvlSem_RefPtr T (minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))) = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_ValueArray (REPLICATE (num_of_int i3)
  v'')))) s = s') \/ (?(v684:bool) (ptr3:num) (i2:int) (v131:bool) (ws:(8
  word) list). v64 = clos_DerefByte /\ v' = bvlSem_RefPtr v684 ptr3 /\ vs1 =
  [bvlSem_Number i2] /\ FLOOKUP (bvlSem_state_refs s) ptr3 = SOME
  (bvlSem_ByteArray v131 ws) /\ &0 <= i2 /\ i2 < &(LENGTH ws)
  /\ bvlSem_Number (&(w2n (EL (num_of_int i2) ws))) = v /\ s = s') \/
  (?(v724:bool) (ptr2:num) (i1:int) (f:bool) (bs:(8 word) list) (w:8 word).
  v64 = clos_UpdateByte /\ v' = bvlSem_RefPtr v724 ptr2 /\ vs1 =
  [bvlSem_Number i1; bvlSem_Number (&(w2n w))] /\ FLOOKUP (bvlSem_state_refs
  s) ptr2 = SOME (bvlSem_ByteArray f bs) /\ &0 <= i1 /\ i1 < &(LENGTH bs)
  /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr2,bvlSem_ByteArray f (LUPDATE w (num_of_int i1) bs)))) s = s') \/
  (?(wss:((8 word) list) list). v64 = clos_ConcatByteVec /\ vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list v' = SOME
  (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP (bvlSem_state_refs s)) ps = MAP
  (SOME o bvlSem_ByteArray T) wss) = SOME wss /\ bvlSem_RefPtr T (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (FLAT wss)))) s =
  s') \/ (?(v468:bool). v64 = clos_CopyByte v468 /\ ((?(v790:bool) (src:num)
  (len'':int) (srcoff':int) (v131:bool) (ws:(8 word) list) (ds:(8 word)
  list). v468 /\ v' = bvlSem_RefPtr v790 src /\ vs1 = [bvlSem_Number srcoff';
  bvlSem_Number len''] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v131 ws) /\ copy_array (ws,srcoff') len'' NONE = SOME ds
  /\ bvlSem_RefPtr T (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))) = v /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T ds))) s
  = s') \/ (?(v790:bool) (src:num) (v844:bool) (dst:num) (dstoff:int)
  (len':int) (srcoff:int) (v171:bool) (ws:(8 word) list) (fl:bool) (ds:(8
  word) list) (ds':(8 word) list). ~v468 /\ v' = bvlSem_RefPtr v790 src
  /\ vs1 = [bvlSem_Number srcoff; bvlSem_Number len'; bvlSem_RefPtr v844 dst;
  bvlSem_Number dstoff] /\ FLOOKUP (bvlSem_state_refs s) src = SOME
  (bvlSem_ByteArray v171 ws) /\ FLOOKUP (bvlSem_state_refs s) dst = SOME
  (bvlSem_ByteArray fl ds) /\ copy_array (ws,srcoff) len' (SOME (ds,dstoff))
  = SOME ds' /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (dst,bvlSem_ByteArray fl ds'))) s = s'))) \/
  (?(ns:num list). v64 = clos_FromListByte /\ vs1 = [] /\ some (\(ns:num
  list). bvlSem_v_to_list v' = SOME (MAP (bvlSem_Number o int_of_num) ns)
  /\ ALL (\(n:num). n < 256) ns) = SOME ns /\ bvlSem_RefPtr T (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))) = v
  /\ bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_ByteArray T (MAP n2w ns)))) s
  = s') \/ (?(v920:bool) (ptr1:num) (f:bool) (bs:(8 word) list). v64 =
  clos_ToListByte /\ v' = bvlSem_RefPtr v920 ptr1 /\ vs1 = [] /\ FLOOKUP
  (bvlSem_state_refs s) ptr1 = SOME (bvlSem_ByteArray f bs)
  /\ bvlSem_list_to_v (MAP (\(b:8 word). bvlSem_Number (&(w2n b))) bs) = v
  /\ s = s') \/ (?(b'':bool) (cmp:opb) (v942:bool) (s1:num) (v960:bool)
  (s2:num) (v171:bool) (ws1:(8 word) list) (v391:bool) (ws2:(8 word) list).
  v64 = clos_StringCmp b'' cmp /\ v' = bvlSem_RefPtr v942 s1 /\ vs1 =
  [bvlSem_RefPtr v960 s2] /\ FLOOKUP (bvlSem_state_refs s) s1 = SOME
  (bvlSem_ByteArray v171 ws1) /\ FLOOKUP (bvlSem_state_refs s) s2 = SOME
  (bvlSem_ByteArray v391 ws2) /\ bvlSem_Boolv (str_cmp b'' cmp (implode (MAP
  (CHR o w2n) ws1)) (implode (MAP (CHR o w2n) ws2))) = v /\ s = s') \/
  (?(v982:bool) (dst':num) (v1000:bool) (src':num) (v171:bool) (ws:(8 word)
  list) (fl:bool) (ds:(8 word) list) (ds1:(8 word) list). v64 = clos_XorByte
  /\ v' = bvlSem_RefPtr v982 dst' /\ vs1 = [bvlSem_RefPtr v1000 src']
  /\ FLOOKUP (bvlSem_state_refs s) src' = SOME (bvlSem_ByteArray v171 ws)
  /\ FLOOKUP (bvlSem_state_refs s) dst' = SOME (bvlSem_ByteArray fl ds)
  /\ xor_bytes ws ds = SOME ds1 /\ bvlSem_Unit = v /\ bvlSem_state_refs_fupd
  (K (bvlSem_state_refs s |+ (dst',bvlSem_ByteArray fl ds1))) s = s') \/
  (?(v261:bool) (ptr:num) (i:int) (ws3:bvlSem_v list). v64 =
  clos_BoundsCheckArray /\ v' = bvlSem_RefPtr v261 ptr /\ vs1 =
  [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr = SOME
  (bvlSem_ValueArray ws3) /\ bvlSem_Boolv (&0 <= i /\ i < &(LENGTH ws3)) = v
  /\ s = s') \/ (?(v471:bool) (v261:bool) (ptr:num) (i:int) (v131:bool)
  (ws:(8 word) list). v64 = clos_BoundsCheckByte v471 /\ v' = bvlSem_RefPtr
  v261 ptr /\ vs1 = [bvlSem_Number i] /\ FLOOKUP (bvlSem_state_refs s) ptr =
  SOME (bvlSem_ByteArray v131 ws) /\ bvlSem_Boolv (&0 <= i /\ (~v471 \/ i <=
  &(LENGTH ws)) /\ (v471 \/ i < &(LENGTH ws))) = v /\ s = s') \/
  (?(v1021:int) (v1035:int). v64 = clos_ConfigGC /\ vs1 = [bvlSem_Number
  v1021] /\ v' = bvlSem_Number v1035 /\ bvlSem_Unit = v /\ s = s'))) \/ op =
  clos_Install /\ bvlSem_do_install (CONS v' vs1) s = Rval (v,s') \/
  (?(v65:ast_thunk_op). op = clos_ThunkOp v65 /\ (match v65 with AllocThunk m
  -> (if bvlSem_bad_thunk_update m v' (bvlSem_state_refs s) then (match vs1
  with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr (Rabort
  Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F (minimal
  (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ ((minimal (ptr:num). ~(ptr IN FDOM
  (bvlSem_state_refs s))),bvlSem_Thunk m v'))) s) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error))) | UpdateThunk m' -> (match vs1 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v'' v31) -> (match v' with bvlSem_Number v39
  -> Rerr (Rabort Rtype_error) | bvlSem_Word64 v40 -> Rerr (Rabort
  Rtype_error) | bvlSem_Block v41 v42 -> Rerr (Rabort Rtype_error) |
  bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error) | bvlSem_RefPtr v44 y1 ->
  COND v44 (\(ptr:num). (match v31 with [] -> Rerr (Rabort Rtype_error) |
  (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if bvlSem_bad_thunk_update
  m' v'' (bvlSem_state_refs s) then \(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)) else
  \(ptr:num). (match v31 with [] -> (match FLOOKUP (bvlSem_state_refs s) ptr
  with NONE -> Rerr (Rabort Rtype_error) | SOME v2 -> (match v2 with
  bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) | bvlSem_ByteArray v14
  v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16 v17 -> (match v16 with
  Evaluated -> Rerr (Rabort Rtype_error) | NotEvaluated -> Rval
  (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr,bvlSem_Thunk m' v''))) s)) | bvlSem_MutBlock v18 v19 v20 v21 v22 ->
  Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)))
  y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) = Rval (v,s'))))))`,
  CHEAT_TAC);;

(* HOL4 bvlPropsScript.sml:69-74: HOL4 computes this statement *)
let do_app_cases_err = prove
 (`bvlSem_do_app (op:clos_op) (vs:bvlSem_v list) (s:('a,'b)bvlSem_state) =
  Rerr (err:bvlSem_v error_result) <=> vs = [] /\ ((?(n5:num). op =
  clos_Label n5 /\ ~(n5 IN sptree_domain (bvlSem_state_code s)) /\ Rabort
  Rtype_error = err) \/ (?(n4:mlstring). op = clos_FFI n4 /\ Rabort
  Rtype_error = err) \/ (?(intop:clos_int_op). op = clos_IntOp intop
  /\ bvlSem_do_int_app intop [] = NONE /\ Rabort Rtype_error = err) \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop [] = NONE /\ Rabort Rtype_error = err) \/ (?(v62:block_op). op =
  clos_BlockOp v62 /\ ((?(n'':num). v62 = clos_ElemAt n'' /\ Rabort
  Rtype_error = err) \/ (?(n3:num) (l':num). v62 = clos_TagLenEq n3 l'
  /\ Rabort Rtype_error = err) \/ (?(l2:num). v62 = clos_LenEq l2 /\ Rabort
  Rtype_error = err) \/ (?(n2:num). v62 = clos_TagEq n2 /\ Rabort Rtype_error
  = err) \/ v62 = clos_LengthBlock /\ Rabort Rtype_error = err \/
  (?(test:ast_test). v62 = clos_BoolTest test /\ Rabort Rtype_error = err) \/
  v62 = clos_BoolNot /\ Rabort Rtype_error = err \/ v62 =
  clos_BoundsCheckBlock /\ Rabort Rtype_error = err \/ (?(tag':num). v62 =
  clos_ConsExtend tag' /\ Rabort Rtype_error = err) \/ (?(n1:num). v62 =
  clos_FromList n1 /\ Rabort Rtype_error = err) \/ v62 = clos_ListAppend
  /\ Rabort Rtype_error = err \/ (?(v131:const). v62 = clos_Constant v131
  /\ Rabort Rtype_error = err) \/ v62 = clos_Equal /\ Rabort Rtype_error =
  err \/ (?(v132:const_part). v62 = clos_EqualConst v132 /\ Rabort
  Rtype_error = err))) \/ (?(v63:glob_op). op = clos_GlobOp v63
  /\ ((?(n:num). v63 = clos_Global n /\ (get_global n (bvlSem_state_globals
  s) = NONE /\ Rabort Rtype_error = err \/ get_global n (bvlSem_state_globals
  s) = SOME NONE /\ Rabort Rtype_error = err)) \/ (?(v423:num). v63 =
  clos_SetGlobal v423 /\ Rabort Rtype_error = err) \/ v63 = clos_AllocGlobal
  /\ Rabort Rtype_error = err \/ v63 = clos_GlobalsPtr /\ Rabort Rtype_error
  = err \/ v63 = clos_SetGlobalsPtr /\ Rabort Rtype_error = err)) \/
  (?(v64:clos_mem_op). op = clos_MemOp v64 /\ (v64 = clos_Update /\ Rabort
  Rtype_error = err \/ v64 = clos_El /\ Rabort Rtype_error = err \/ v64 =
  clos_Length /\ Rabort Rtype_error = err \/ v64 = clos_LengthByte /\ Rabort
  Rtype_error = err \/ (?(v467:bool). v64 = clos_RefByte v467 /\ Rabort
  Rtype_error = err) \/ v64 = clos_RefArray /\ Rabort Rtype_error = err \/
  v64 = clos_DerefByte /\ Rabort Rtype_error = err \/ v64 = clos_UpdateByte
  /\ Rabort Rtype_error = err \/ v64 = clos_ConcatByteVec /\ Rabort
  Rtype_error = err \/ (?(v468:bool). v64 = clos_CopyByte v468 /\ Rabort
  Rtype_error = err) \/ v64 = clos_FromListByte /\ Rabort Rtype_error = err
  \/ v64 = clos_ToListByte /\ Rabort Rtype_error = err \/ v64 =
  clos_LengthByteVec /\ Rabort Rtype_error = err \/ v64 = clos_DerefByteVec
  /\ Rabort Rtype_error = err \/ (?(b'':bool) (cmp:opb). v64 = clos_StringCmp
  b'' cmp /\ Rabort Rtype_error = err) \/ v64 = clos_XorByte /\ Rabort
  Rtype_error = err \/ v64 = clos_BoundsCheckArray /\ Rabort Rtype_error =
  err \/ (?(v471:bool). v64 = clos_BoundsCheckByte v471 /\ Rabort Rtype_error
  = err) \/ (?(v472:num) (v473:num). v64 = clos_MutCons v472 v473 /\ Rabort
  Rtype_error = err) \/ v64 = clos_UpdateCons /\ Rabort Rtype_error = err \/
  v64 = clos_FinaliseCons /\ Rabort Rtype_error = err \/ v64 = clos_ConfigGC
  /\ Rabort Rtype_error = err)) \/ op = clos_Install /\ bvlSem_do_install []
  s = Rerr err \/ (?(v65:ast_thunk_op). op = clos_ThunkOp v65 /\ Rabort
  Rtype_error = err)) \/ (?(v:bvlSem_v) (vs1:bvlSem_v list). vs = CONS v vs1
  /\ ((v = bvlSem_Boolv T \/ v = bvlSem_Boolv F) \/ (?(n5:num). op =
  clos_Label n5 /\ Rabort Rtype_error = err) \/ (?(n4:mlstring). op =
  clos_FFI n4 /\ ((?(v81:int). v = bvlSem_Number v81 /\ Rabort Rtype_error =
  err) \/ (?(v82:64 word). v = bvlSem_Word64 v82 /\ Rabort Rtype_error = err)
  \/ (?(v83:num) (v84:bvlSem_v list). v = bvlSem_Block v83 v84 /\ Rabort
  Rtype_error = err) \/ (?(v85:num). v = bvlSem_CodePtr v85 /\ Rabort
  Rtype_error = err) \/ (?(v86:bool) (cptr:num). v = bvlSem_RefPtr v86 cptr
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v90:bvlSem_v) (v91:bvlSem_v
  list). vs1 = CONS v90 v91 /\ ((?(v99:int). v90 = bvlSem_Number v99
  /\ Rabort Rtype_error = err) \/ (?(v100:64 word). v90 = bvlSem_Word64 v100
  /\ Rabort Rtype_error = err) \/ (?(v101:num) (v102:bvlSem_v list). v90 =
  bvlSem_Block v101 v102 /\ Rabort Rtype_error = err) \/ (?(v103:num). v90 =
  bvlSem_CodePtr v103 /\ Rabort Rtype_error = err) \/ (?(v104:bool)
  (ptr6:num). v90 = bvlSem_RefPtr v104 ptr6 /\ (v91 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) cptr = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) cptr = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (l:(8 word) list). v5 =
  bvlSem_ByteArray v175 l /\ (~v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 =
  NONE /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr6 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v393:bool) (l3:(8
  word) list). v271 = bvlSem_ByteArray v393 l3 /\ (~v393 \/ Rabort
  Rtype_error = err) /\ (v393 \/ (?(outcome:final_event). call_FFI
  (bvlSem_state_ffi s) (ffi_ExtCall n4) l l3 = FFI_final outcome /\ Rabort
  (Rffi_error outcome) = err))) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271
  = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))
  /\ (v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 = NONE /\ Rabort Rtype_error
  = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr6 =
  SOME v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(v393:bool) (ws:(8 word) list). v271 =
  bvlSem_ByteArray v393 ws /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v108:bvlSem_v) (v109:bvlSem_v list).
  v91 = CONS v108 v109 /\ Rabort Rtype_error = err))))))))) \/
  (?(intop:clos_int_op). op = clos_IntOp intop /\ bvlSem_do_int_app intop
  (CONS v vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop (CONS v vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(n'':num). v62 = clos_ElemAt
  n'' /\ (vs1 = [] /\ ((?(v149:int). v = bvlSem_Number v149 /\ Rabort
  Rtype_error = err) \/ (?(v150:64 word). v = bvlSem_Word64 v150 /\ Rabort
  Rtype_error = err) \/ (?(tag5:num) (xs5:bvlSem_v list). v = bvlSem_Block
  tag5 xs5 /\ ~(n'' < LENGTH xs5) /\ Rabort Rtype_error = err) \/
  (?(v153:num). v = bvlSem_CodePtr v153 /\ Rabort Rtype_error = err) \/
  (?(v154:bool) (ptr':num). v = bvlSem_RefPtr v154 ptr' /\ (FLOOKUP
  (bvlSem_state_refs s) ptr' = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr' = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ ~(n'' < LENGTH xs)
  /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v140:bvlSem_v)
  (v141:bvlSem_v list). vs1 = CONS v140 v141 /\ Rabort Rtype_error = err)))
  \/ (?(n3:num) (l':num). v62 = clos_TagLenEq n3 l' /\ ((?(v167:int). v =
  bvlSem_Number v167 /\ Rabort Rtype_error = err) \/ (?(v168:64 word). v =
  bvlSem_Word64 v168 /\ Rabort Rtype_error = err) \/ (?(tag4:num)
  (xs4:bvlSem_v list) (v176:bvlSem_v) (v177:bvlSem_v list). v = bvlSem_Block
  tag4 xs4 /\ vs1 = CONS v176 v177 /\ Rabort Rtype_error = err) \/
  (?(v171:num). v = bvlSem_CodePtr v171 /\ Rabort Rtype_error = err) \/
  (?(v172:bool) (v173:num). v = bvlSem_RefPtr v172 v173 /\ Rabort Rtype_error
  = err))) \/ (?(l2:num). v62 = clos_LenEq l2 /\ ((?(v189:int). v =
  bvlSem_Number v189 /\ Rabort Rtype_error = err) \/ (?(v190:64 word). v =
  bvlSem_Word64 v190 /\ Rabort Rtype_error = err) \/ (?(tag3:num)
  (xs3:bvlSem_v list) (v198:bvlSem_v) (v199:bvlSem_v list). v = bvlSem_Block
  tag3 xs3 /\ vs1 = CONS v198 v199 /\ Rabort Rtype_error = err) \/
  (?(v193:num). v = bvlSem_CodePtr v193 /\ Rabort Rtype_error = err) \/
  (?(v194:bool) (v195:num). v = bvlSem_RefPtr v194 v195 /\ Rabort Rtype_error
  = err))) \/ (?(n2:num). v62 = clos_TagEq n2 /\ ((?(v211:int). v =
  bvlSem_Number v211 /\ Rabort Rtype_error = err) \/ (?(v212:64 word). v =
  bvlSem_Word64 v212 /\ Rabort Rtype_error = err) \/ (?(tag2:num)
  (xs2:bvlSem_v list) (v220:bvlSem_v) (v221:bvlSem_v list). v = bvlSem_Block
  tag2 xs2 /\ vs1 = CONS v220 v221 /\ Rabort Rtype_error = err) \/
  (?(v215:num). v = bvlSem_CodePtr v215 /\ Rabort Rtype_error = err) \/
  (?(v216:bool) (v217:num). v = bvlSem_RefPtr v216 v217 /\ Rabort Rtype_error
  = err))) \/ v62 = clos_LengthBlock /\ ((?(v233:int). v = bvlSem_Number v233
  /\ Rabort Rtype_error = err) \/ (?(v234:64 word). v = bvlSem_Word64 v234
  /\ Rabort Rtype_error = err) \/ (?(tag1:num) (xs1:bvlSem_v list)
  (v242:bvlSem_v) (v243:bvlSem_v list). v = bvlSem_Block tag1 xs1 /\ vs1 =
  CONS v242 v243 /\ Rabort Rtype_error = err) \/ (?(v237:num). v =
  bvlSem_CodePtr v237 /\ Rabort Rtype_error = err) \/ (?(v238:bool)
  (v239:num). v = bvlSem_RefPtr v238 v239 /\ Rabort Rtype_error = err)) \/
  (?(test:ast_test). v62 = clos_BoolTest test /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v28:bvlSem_v) (v251:bvlSem_v list). vs1 = CONS v28
  v251 /\ (v251 = [] /\ Rabort Rtype_error = err \/ (?(v254:bvlSem_v)
  (v255:bvlSem_v list). v251 = CONS v254 v255 /\ Rabort Rtype_error =
  err))))) \/ v62 = clos_BoolNot /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v262:bvlSem_v) (v263:bvlSem_v list). vs1 = CONS v262 v263 /\ Rabort
  Rtype_error = err)) \/ v62 = clos_BoundsCheckBlock /\ ((?(v112:int). v =
  bvlSem_Number v112 /\ Rabort Rtype_error = err) \/ (?(v123:64 word). v =
  bvlSem_Word64 v123 /\ Rabort Rtype_error = err) \/ (?(tag:num) (ys:bvlSem_v
  list). v = bvlSem_Block tag ys /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v201:bvlSem_v) (v213:bvlSem_v list). vs1 = CONS v201 v213 /\ ((?(i:int)
  (v381:bvlSem_v) (v392:bvlSem_v list). v201 = bvlSem_Number i /\ v213 = CONS
  v381 v392 /\ Rabort Rtype_error = err) \/ (?(v303:64 word). v201 =
  bvlSem_Word64 v303 /\ Rabort Rtype_error = err) \/ (?(v311:num)
  (v32:bvlSem_v list). v201 = bvlSem_Block v311 v32 /\ Rabort Rtype_error =
  err) \/ (?(v33:num). v201 = bvlSem_CodePtr v33 /\ Rabort Rtype_error = err)
  \/ (?(v34:bool) (v35:num). v201 = bvlSem_RefPtr v34 v35 /\ Rabort
  Rtype_error = err))))) \/ (?(v152:num). v = bvlSem_CodePtr v152 /\ Rabort
  Rtype_error = err) \/ (?(v163:bool) (v174:num). v = bvlSem_RefPtr v163 v174
  /\ Rabort Rtype_error = err)) \/ (?(tag':num). v62 = clos_ConsExtend tag'
  /\ ((?(v284:int). v = bvlSem_Number v284 /\ Rabort Rtype_error = err) \/
  (?(v285:64 word). v = bvlSem_Word64 v285 /\ Rabort Rtype_error = err) \/
  (?(v286:num) (xs':bvlSem_v list). v = bvlSem_Block v286 xs' /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v295:bvlSem_v) (v296:bvlSem_v list). vs1
  = CONS v295 v296 /\ (v296 = [] /\ Rabort Rtype_error = err \/
  (?(v301:bvlSem_v) (v302:bvlSem_v list). v296 = CONS v301 v302 /\ (v302 = []
  /\ Rabort Rtype_error = err \/ (?(v307:bvlSem_v) (xs:bvlSem_v list). v302 =
  CONS v307 xs /\ ((?(tot:int). v307 = bvlSem_Number tot /\ ((?(len:int).
  v301 = bvlSem_Number len /\ ((?(lower:int). v295 = bvlSem_Number lower
  /\ (lower < &0 \/ len < &0 \/ lower + len > &(LENGTH xs') \/ tot = &0 \/
  ~(tot = &(LENGTH xs) + len)) /\ Rabort Rtype_error = err) \/ (?(v366:64
  word). v295 = bvlSem_Word64 v366 /\ Rabort Rtype_error = err) \/
  (?(v367:num) (v368:bvlSem_v list). v295 = bvlSem_Block v367 v368 /\ Rabort
  Rtype_error = err) \/ (?(v369:num). v295 = bvlSem_CodePtr v369 /\ Rabort
  Rtype_error = err) \/ (?(v370:bool) (v371:num). v295 = bvlSem_RefPtr v370
  v371 /\ Rabort Rtype_error = err))) \/ (?(v345:64 word). v301 =
  bvlSem_Word64 v345 /\ Rabort Rtype_error = err) \/ (?(v346:num)
  (v347:bvlSem_v list). v301 = bvlSem_Block v346 v347 /\ Rabort Rtype_error =
  err) \/ (?(v348:num). v301 = bvlSem_CodePtr v348 /\ Rabort Rtype_error =
  err) \/ (?(v349:bool) (v350:num). v301 = bvlSem_RefPtr v349 v350 /\ Rabort
  Rtype_error = err))) \/ (?(v324:64 word). v307 = bvlSem_Word64 v324
  /\ Rabort Rtype_error = err) \/ (?(v325:num) (v326:bvlSem_v list). v307 =
  bvlSem_Block v325 v326 /\ Rabort Rtype_error = err) \/ (?(v327:num). v307 =
  bvlSem_CodePtr v327 /\ Rabort Rtype_error = err) \/ (?(v328:bool)
  (v329:num). v307 = bvlSem_RefPtr v328 v329 /\ Rabort Rtype_error =
  err))))))))) \/ (?(v288:num). v = bvlSem_CodePtr v288 /\ Rabort Rtype_error
  = err) \/ (?(v289:bool) (v290:num). v = bvlSem_RefPtr v289 v290 /\ Rabort
  Rtype_error = err))) \/ (?(n1:num). v62 = clos_FromList n1 /\ (vs1 = []
  /\ bvlSem_v_to_list v = NONE /\ Rabort Rtype_error = err \/
  (?(v378:bvlSem_v) (v379:bvlSem_v list). vs1 = CONS v378 v379 /\ Rabort
  Rtype_error = err))) \/ v62 = clos_ListAppend /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(x2:bvlSem_v) (v387:bvlSem_v list). vs1 = CONS x2
  v387 /\ (v387 = [] /\ (bvlSem_v_to_list v = NONE /\ Rabort Rtype_error =
  err \/ (?(xs:bvlSem_v list). bvlSem_v_to_list v = SOME xs
  /\ bvlSem_v_to_list x2 = NONE /\ Rabort Rtype_error = err)) \/
  (?(v390:bvlSem_v) (v391:bvlSem_v list). v387 = CONS v390 v391 /\ Rabort
  Rtype_error = err)))) \/ (?(v131:const). v62 = clos_Constant v131 /\ Rabort
  Rtype_error = err) \/ v62 = clos_Equal /\ (vs1 = [] /\ Rabort Rtype_error =
  err \/ (?(x2':bvlSem_v) (v399:bvlSem_v list). vs1 = CONS x2' v399 /\ (v399
  = [] /\ bvlSem_do_eq (bvlSem_state_refs s) v x2' = Eq_type_error /\ Rabort
  Rtype_error = err \/ (?(v402:bvlSem_v) (v403:bvlSem_v list). v399 = CONS
  v402 v403 /\ Rabort Rtype_error = err)))) \/ (?(v132:const_part). v62 =
  clos_EqualConst v132 /\ (vs1 = [] /\ ((?(v6:num) (v232:num list). v132 =
  clos_Con v6 v232 /\ Rabort Rtype_error = err) \/ (?(i:int). v132 = clos_Int
  i /\ ((?(v87:64 word). v = bvlSem_Word64 v87 /\ Rabort Rtype_error = err)
  \/ (?(v9:num) (v10:bvlSem_v list). v = bvlSem_Block v9 v10 /\ Rabort
  Rtype_error = err) \/ (?(v11:num). v = bvlSem_CodePtr v11 /\ Rabort
  Rtype_error = err) \/ (?(v122:bool) (v134:num). v = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err))) \/ (?(i5:mlstring). v132 = clos_Str i5
  /\ ((?(v8:int). v = bvlSem_Number v8 /\ Rabort Rtype_error = err) \/
  (?(v92:64 word). v = bvlSem_Word64 v92 /\ Rabort Rtype_error = err) \/
  (?(v105:num) (v111:bvlSem_v list). v = bvlSem_Block v105 v111 /\ Rabort
  Rtype_error = err) \/ (?(v144:num). v = bvlSem_CodePtr v144 /\ Rabort
  Rtype_error = err) \/ (?(v223:bool) (p:num). v = bvlSem_RefPtr v223 p
  /\ (FLOOKUP (bvlSem_state_refs s) p = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) p = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(l:(8 word) list). v1 = bvlSem_ByteArray F l /\ Rabort
  Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))))))
  \/ (?(i7:64 word). v132 = clos_W64 i7 /\ ((?(v7:int). v = bvlSem_Number v7
  /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v list). v =
  bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/ (?(v11:num). v =
  bvlSem_CodePtr v11 /\ Rabort Rtype_error = err) \/ (?(v122:bool)
  (v134:num). v = bvlSem_RefPtr v122 v134 /\ Rabort Rtype_error = err)))) \/
  (?(v410:bvlSem_v) (v411:bvlSem_v list). vs1 = CONS v410 v411 /\ Rabort
  Rtype_error = err))) \/ (?(parts':const_part list). v62 = clos_Build parts'
  /\ Rabort Rtype_error = err))) \/ (?(v63:glob_op). op = clos_GlobOp v63
  /\ (vs1 = [] /\ ((?(v430:num). v63 = clos_Global v430 /\ ((?(i:int). v =
  bvlSem_Number i /\ (i < &0 /\ Rabort Rtype_error = err \/ ~(i < &0)
  /\ (get_global (num_of_int i + num_added_globals) (bvlSem_state_globals s)
  = NONE /\ Rabort Rtype_error = err \/ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME NONE /\ Rabort
  Rtype_error = err))) \/ (?(v440:64 word). v = bvlSem_Word64 v440 /\ Rabort
  Rtype_error = err) \/ (?(v441:num) (v442:bvlSem_v list). v = bvlSem_Block
  v441 v442 /\ Rabort Rtype_error = err) \/ (?(v443:num). v = bvlSem_CodePtr
  v443 /\ Rabort Rtype_error = err) \/ (?(v444:bool) (v445:num). v =
  bvlSem_RefPtr v444 v445 /\ Rabort Rtype_error = err))) \/ (?(n':num). v63 =
  clos_SetGlobal n' /\ get_global n' (bvlSem_state_globals s) = NONE
  /\ Rabort Rtype_error = err) \/ v63 = clos_AllocGlobal /\ ((?(i':int). v =
  bvlSem_Number i' /\ i' < &0 /\ Rabort Rtype_error = err) \/ (?(v454:64
  word). v = bvlSem_Word64 v454 /\ Rabort Rtype_error = err) \/ (?(v455:num)
  (v456:bvlSem_v list). v = bvlSem_Block v455 v456 /\ Rabort Rtype_error =
  err) \/ (?(v457:num). v = bvlSem_CodePtr v457 /\ Rabort Rtype_error = err)
  \/ (?(v458:bool) (v459:num). v = bvlSem_RefPtr v458 v459 /\ Rabort
  Rtype_error = err)) \/ v63 = clos_GlobalsPtr /\ Rabort Rtype_error = err \/
  v63 = clos_SetGlobalsPtr /\ Rabort Rtype_error = err) \/ (?(v426:bvlSem_v)
  (v427:bvlSem_v list). vs1 = CONS v426 v427 /\ Rabort Rtype_error = err)))
  \/ (?(v64:clos_mem_op). op = clos_MemOp v64 /\ (v64 = clos_Update
  /\ ((?(v485:int). v = bvlSem_Number v485 /\ Rabort Rtype_error = err) \/
  (?(v486:64 word). v = bvlSem_Word64 v486 /\ Rabort Rtype_error = err) \/
  (?(v487:num) (v488:bvlSem_v list). v = bvlSem_Block v487 v488 /\ Rabort
  Rtype_error = err) \/ (?(v489:num). v = bvlSem_CodePtr v489 /\ Rabort
  Rtype_error = err) \/ (?(v490:bool) (ptr5:num). v = bvlSem_RefPtr v490 ptr5
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v494:bvlSem_v)
  (v495:bvlSem_v list). vs1 = CONS v494 v495 /\ (v495 = [] /\ Rabort
  Rtype_error = err \/ (?(x:bvlSem_v) (v499:bvlSem_v list). v495 = CONS x
  v499 /\ ((?(i6:int). v494 = bvlSem_Number i6 /\ (v499 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr5 = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr5 = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ (~(&0 <= i6) \/ ~(i6
  < &(LENGTH xs))) /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8
  word) list). v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v516:bvlSem_v)
  (v517:bvlSem_v list). v499 = CONS v516 v517 /\ Rabort Rtype_error = err)))
  \/ (?(v508:64 word). v494 = bvlSem_Word64 v508 /\ Rabort Rtype_error = err)
  \/ (?(v509:num) (v510:bvlSem_v list). v494 = bvlSem_Block v509 v510
  /\ Rabort Rtype_error = err) \/ (?(v511:num). v494 = bvlSem_CodePtr v511
  /\ Rabort Rtype_error = err) \/ (?(v512:bool) (v513:num). v494 =
  bvlSem_RefPtr v512 v513 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_El /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v524:bvlSem_v)
  (v525:bvlSem_v list). vs1 = CONS v524 v525 /\ ((?(i'':int). v524 =
  bvlSem_Number i'' /\ (v525 = [] /\ ((?(v551:int). v = bvlSem_Number v551
  /\ Rabort Rtype_error = err) \/ (?(v552:64 word). v = bvlSem_Word64 v552
  /\ Rabort Rtype_error = err) \/ (?(tag'':num) (xs'':bvlSem_v list). v =
  bvlSem_Block tag'' xs'' /\ (~(&0 <= i'') \/ ~(num_of_int i'' < LENGTH
  xs'')) /\ Rabort Rtype_error = err) \/ (?(v555:num). v = bvlSem_CodePtr
  v555 /\ Rabort Rtype_error = err) \/ (?(v556:bool) (ptr:num). v =
  bvlSem_RefPtr v556 ptr /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i'') \/ ~(i'' < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v542:bvlSem_v)
  (v543:bvlSem_v list). v525 = CONS v542 v543 /\ Rabort Rtype_error = err)))
  \/ (?(v534:64 word). v524 = bvlSem_Word64 v534 /\ Rabort Rtype_error = err)
  \/ (?(v535:num) (v536:bvlSem_v list). v524 = bvlSem_Block v535 v536
  /\ Rabort Rtype_error = err) \/ (?(v537:num). v524 = bvlSem_CodePtr v537
  /\ Rabort Rtype_error = err) \/ (?(v538:bool) (v539:num). v524 =
  bvlSem_RefPtr v538 v539 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_Length /\ ((?(v569:int). v = bvlSem_Number v569 /\ Rabort Rtype_error
  = err) \/ (?(v570:64 word). v = bvlSem_Word64 v570 /\ Rabort Rtype_error =
  err) \/ (?(v571:num) (v572:bvlSem_v list). v = bvlSem_Block v571 v572
  /\ Rabort Rtype_error = err) \/ (?(v573:num). v = bvlSem_CodePtr v573
  /\ Rabort Rtype_error = err) \/ (?(v574:bool) (ptr'':num). v =
  bvlSem_RefPtr v574 ptr'' /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr'' = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr'' = SOME v1 /\ ((?(v133:bool) (v143:(8
  word) list). v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v578:bvlSem_v)
  (v579:bvlSem_v list). vs1 = CONS v578 v579 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByte /\ ((?(v591:int). v = bvlSem_Number v591 /\ Rabort
  Rtype_error = err) \/ (?(v592:64 word). v = bvlSem_Word64 v592 /\ Rabort
  Rtype_error = err) \/ (?(v593:num) (v594:bvlSem_v list). v = bvlSem_Block
  v593 v594 /\ Rabort Rtype_error = err) \/ (?(v595:num). v = bvlSem_CodePtr
  v595 /\ Rabort Rtype_error = err) \/ (?(v596:bool) (ptr4:num). v =
  bvlSem_RefPtr v596 ptr4 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr4
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v600:bvlSem_v) (v601:bvlSem_v list).
  vs1 = CONS v600 v601 /\ Rabort Rtype_error = err)))) \/ (?(v467:bool). v64
  = clos_RefByte v467 /\ (v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v608:bvlSem_v) (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int).
  v608 = bvlSem_Number b /\ ((?(i4:int). v = bvlSem_Number i4 /\ (v609 = []
  /\ Rabort Rtype_error = err \/ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609
  = CONS v640 v641 /\ Rabort Rtype_error = err))) \/ (?(v632:64 word). v =
  bvlSem_Word64 v632 /\ Rabort Rtype_error = err) \/ (?(v633:num)
  (v634:bvlSem_v list). v = bvlSem_Block v633 v634 /\ Rabort Rtype_error =
  err) \/ (?(v635:num). v = bvlSem_CodePtr v635 /\ Rabort Rtype_error = err)
  \/ (?(v636:bool) (v637:num). v = bvlSem_RefPtr v636 v637 /\ Rabort
  Rtype_error = err))) \/ (?(v618:64 word). v608 = bvlSem_Word64 v618
  /\ Rabort Rtype_error = err) \/ (?(v619:num) (v620:bvlSem_v list). v608 =
  bvlSem_Block v619 v620 /\ Rabort Rtype_error = err) \/ (?(v621:num). v608 =
  bvlSem_CodePtr v621 /\ Rabort Rtype_error = err) \/ (?(v622:bool)
  (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort Rtype_error = err))))
  \/ ~v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v608:bvlSem_v)
  (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int). v608 =
  bvlSem_Number b /\ ((?(i4:int). v = bvlSem_Number i4 /\ ((?(w:8 word). (&0
  <= i4 /\ b = &(w2n w)) /\ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 =
  CONS v640 v641 /\ Rabort Rtype_error = err)) \/ (!(w:8 word). ~(&0 <= i4)
  \/ ~(b = &(w2n w))) /\ (v609 = [] /\ Rabort Rtype_error = err \/
  (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort
  Rtype_error = err)))) \/ (?(v632:64 word). v = bvlSem_Word64 v632 /\ Rabort
  Rtype_error = err) \/ (?(v633:num) (v634:bvlSem_v list). v = bvlSem_Block
  v633 v634 /\ Rabort Rtype_error = err) \/ (?(v635:num). v = bvlSem_CodePtr
  v635 /\ Rabort Rtype_error = err) \/ (?(v636:bool) (v637:num). v =
  bvlSem_RefPtr v636 v637 /\ Rabort Rtype_error = err))) \/ (?(v618:64 word).
  v608 = bvlSem_Word64 v618 /\ Rabort Rtype_error = err) \/ (?(v619:num)
  (v620:bvlSem_v list). v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error =
  err) \/ (?(v621:num). v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error =
  err) \/ (?(v622:bool) (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort
  Rtype_error = err)))))) \/ v64 = clos_RefArray /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v':bvlSem_v) (v649:bvlSem_v list). vs1 = CONS v'
  v649 /\ ((?(i3:int). v = bvlSem_Number i3 /\ (&0 <= i3 /\ (?(v666:bvlSem_v)
  (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort Rtype_error = err) \/
  ~(&0 <= i3) /\ (v649 = [] /\ Rabort Rtype_error = err \/ (?(v666:bvlSem_v)
  (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort Rtype_error = err))))
  \/ (?(v658:64 word). v = bvlSem_Word64 v658 /\ Rabort Rtype_error = err) \/
  (?(v659:num) (v660:bvlSem_v list). v = bvlSem_Block v659 v660 /\ Rabort
  Rtype_error = err) \/ (?(v661:num). v = bvlSem_CodePtr v661 /\ Rabort
  Rtype_error = err) \/ (?(v662:bool) (v663:num). v = bvlSem_RefPtr v662 v663
  /\ Rabort Rtype_error = err)))) \/ v64 = clos_DerefByte /\ ((?(v679:int). v
  = bvlSem_Number v679 /\ Rabort Rtype_error = err) \/ (?(v680:64 word). v =
  bvlSem_Word64 v680 /\ Rabort Rtype_error = err) \/ (?(v681:num)
  (v682:bvlSem_v list). v = bvlSem_Block v681 v682 /\ Rabort Rtype_error =
  err) \/ (?(v683:num). v = bvlSem_CodePtr v683 /\ Rabort Rtype_error = err)
  \/ (?(v684:bool) (ptr3:num). v = bvlSem_RefPtr v684 ptr3 /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v688:bvlSem_v) (v689:bvlSem_v list). vs1
  = CONS v688 v689 /\ ((?(i2:int). v688 = bvlSem_Number i2 /\ (v689 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr3 = NONE /\ Rabort Rtype_error = err
  \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr3 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ (~(&0 <= i2) \/ ~(i2 < &(LENGTH ws))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v706:bvlSem_v)
  (v707:bvlSem_v list). v689 = CONS v706 v707 /\ Rabort Rtype_error = err)))
  \/ (?(v698:64 word). v688 = bvlSem_Word64 v698 /\ Rabort Rtype_error = err)
  \/ (?(v699:num) (v700:bvlSem_v list). v688 = bvlSem_Block v699 v700
  /\ Rabort Rtype_error = err) \/ (?(v701:num). v688 = bvlSem_CodePtr v701
  /\ Rabort Rtype_error = err) \/ (?(v702:bool) (v703:num). v688 =
  bvlSem_RefPtr v702 v703 /\ Rabort Rtype_error = err)))))) \/ v64 =
  clos_UpdateByte /\ ((?(v719:int). v = bvlSem_Number v719 /\ Rabort
  Rtype_error = err) \/ (?(v720:64 word). v = bvlSem_Word64 v720 /\ Rabort
  Rtype_error = err) \/ (?(v721:num) (v722:bvlSem_v list). v = bvlSem_Block
  v721 v722 /\ Rabort Rtype_error = err) \/ (?(v723:num). v = bvlSem_CodePtr
  v723 /\ Rabort Rtype_error = err) \/ (?(v724:bool) (ptr2:num). v =
  bvlSem_RefPtr v724 ptr2 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v728:bvlSem_v) (v729:bvlSem_v list). vs1 = CONS v728 v729 /\ (v729 = []
  /\ Rabort Rtype_error = err \/ (?(v732:bvlSem_v) (v733:bvlSem_v list). v729
  = CONS v732 v733 /\ ((?(b':int). v732 = bvlSem_Number b' /\ ((?(i1:int).
  v728 = bvlSem_Number i1 /\ (v733 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr2 = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr2 = SOME v1 /\ ((?(v12:bvlSem_v list). v1
  = bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(f:bool) (bs:(8
  word) list). v1 = bvlSem_ByteArray f bs /\ (!(w:8 word). ~(&0 <= i1) \/
  ~(i1 < &(LENGTH bs)) \/ ~(b' = &(w2n w))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v764:bvlSem_v)
  (v765:bvlSem_v list). v733 = CONS v764 v765 /\ Rabort Rtype_error = err)))
  \/ (?(v756:64 word). v728 = bvlSem_Word64 v756 /\ Rabort Rtype_error = err)
  \/ (?(v757:num) (v758:bvlSem_v list). v728 = bvlSem_Block v757 v758
  /\ Rabort Rtype_error = err) \/ (?(v759:num). v728 = bvlSem_CodePtr v759
  /\ Rabort Rtype_error = err) \/ (?(v760:bool) (v761:num). v728 =
  bvlSem_RefPtr v760 v761 /\ Rabort Rtype_error = err))) \/ (?(v742:64 word).
  v732 = bvlSem_Word64 v742 /\ Rabort Rtype_error = err) \/ (?(v743:num)
  (v744:bvlSem_v list). v732 = bvlSem_Block v743 v744 /\ Rabort Rtype_error =
  err) \/ (?(v745:num). v732 = bvlSem_CodePtr v745 /\ Rabort Rtype_error =
  err) \/ (?(v746:bool) (v747:num). v732 = bvlSem_RefPtr v746 v747 /\ Rabort
  Rtype_error = err)))))))) \/ v64 = clos_ConcatByteVec /\ (vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list v = SOME
  (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP (bvlSem_state_refs s)) ps = MAP
  (SOME o bvlSem_ByteArray T) wss) = NONE /\ Rabort Rtype_error = err \/
  (?(v772:bvlSem_v) (v773:bvlSem_v list). vs1 = CONS v772 v773 /\ Rabort
  Rtype_error = err)) \/ (?(v468:bool). v64 = clos_CopyByte v468 /\ (v468
  /\ ((?(v785:int). v = bvlSem_Number v785 /\ Rabort Rtype_error = err) \/
  (?(v786:64 word). v = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). v = bvlSem_Block v787 v788 /\ Rabort
  Rtype_error = err) \/ (?(v789:num). v = bvlSem_CodePtr v789 /\ Rabort
  Rtype_error = err) \/ (?(v790:bool) (src:num). v = bvlSem_RefPtr v790 src
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v794:bvlSem_v)
  (v795:bvlSem_v list). vs1 = CONS v794 v795 /\ (v795 = [] /\ Rabort
  Rtype_error = err \/ (?(v798:bvlSem_v) (v799:bvlSem_v list). v795 = CONS
  v798 v799 /\ (v799 = [] /\ ((?(len'':int). v798 = bvlSem_Number len''
  /\ ((?(srcoff':int). v794 = bvlSem_Number srcoff' /\ (FLOOKUP
  (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ copy_array (ws,srcoff') len'' NONE = NONE /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err))))) \/ (?(v826:64 word). v794 =
  bvlSem_Word64 v826 /\ Rabort Rtype_error = err) \/ (?(v827:num)
  (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error =
  err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error =
  err) \/ (?(v830:bool) (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort
  Rtype_error = err))) \/ (?(v812:64 word). v798 = bvlSem_Word64 v812
  /\ Rabort Rtype_error = err) \/ (?(v813:num) (v814:bvlSem_v list). v798 =
  bvlSem_Block v813 v814 /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 =
  bvlSem_CodePtr v815 /\ Rabort Rtype_error = err) \/ (?(v816:bool)
  (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/
  (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS v802 v803
  /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error = err) \/
  (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/
  (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort
  Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort
  Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844
  dst /\ (v803 = [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v)
  (v849:bvlSem_v list). v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 =
  bvlSem_Number dstoff /\ ((?(len':int). v798 = bvlSem_Number len'
  /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849 = [] /\ Rabort
  Rtype_error = err \/ (?(v894:bvlSem_v) (v895:bvlSem_v list). v849 = CONS
  v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word). v794 =
  bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))) \/ ~v468
  /\ ((?(v785:int). v = bvlSem_Number v785 /\ Rabort Rtype_error = err) \/
  (?(v786:64 word). v = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). v = bvlSem_Block v787 v788 /\ Rabort
  Rtype_error = err) \/ (?(v789:num). v = bvlSem_CodePtr v789 /\ Rabort
  Rtype_error = err) \/ (?(v790:bool) (src:num). v = bvlSem_RefPtr v790 src
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v794:bvlSem_v)
  (v795:bvlSem_v list). vs1 = CONS v794 v795 /\ (v795 = [] /\ Rabort
  Rtype_error = err \/ (?(v798:bvlSem_v) (v799:bvlSem_v list). v795 = CONS
  v798 v799 /\ (v799 = [] /\ ((?(len'':int). v798 = bvlSem_Number len''
  /\ ((?(srcoff':int). v794 = bvlSem_Number srcoff' /\ Rabort Rtype_error =
  err) \/ (?(v826:64 word). v794 = bvlSem_Word64 v826 /\ Rabort Rtype_error =
  err) \/ (?(v827:num) (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828
  /\ Rabort Rtype_error = err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829
  /\ Rabort Rtype_error = err) \/ (?(v830:bool) (v831:num). v794 =
  bvlSem_RefPtr v830 v831 /\ Rabort Rtype_error = err))) \/ (?(v812:64 word).
  v798 = bvlSem_Word64 v812 /\ Rabort Rtype_error = err) \/ (?(v813:num)
  (v814:bvlSem_v list). v798 = bvlSem_Block v813 v814 /\ Rabort Rtype_error =
  err) \/ (?(v815:num). v798 = bvlSem_CodePtr v815 /\ Rabort Rtype_error =
  err) \/ (?(v816:bool) (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort
  Rtype_error = err)) \/ (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS
  v802 v803 /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error
  = err) \/ (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error
  = err) \/ (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842
  /\ Rabort Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843
  /\ Rabort Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 =
  bvlSem_RefPtr v844 dst /\ (v803 = [] /\ Rabort Rtype_error = err \/
  (?(v848:bvlSem_v) (v849:bvlSem_v list). v803 = CONS v848 v849
  /\ ((?(dstoff:int). v848 = bvlSem_Number dstoff /\ ((?(len':int). v798 =
  bvlSem_Number len' /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849
  = [] /\ (FLOOKUP (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error =
  err \/ (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME
  v5 /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ copy_array (ws,srcoff) len'
  (SOME (ds,dstoff)) = NONE /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v894:bvlSem_v) (v895:bvlSem_v list).
  v849 = CONS v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word).
  v794 = bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))))) \/ v64
  = clos_FromListByte /\ (vs1 = [] /\ some (\(ns:num list). bvlSem_v_to_list
  v = SOME (MAP (bvlSem_Number o int_of_num) ns) /\ ALL (\(n:num). n < 256)
  ns) = NONE /\ Rabort Rtype_error = err \/ (?(v902:bvlSem_v) (v903:bvlSem_v
  list). vs1 = CONS v902 v903 /\ Rabort Rtype_error = err)) \/ v64 =
  clos_ToListByte /\ ((?(v915:int). v = bvlSem_Number v915 /\ Rabort
  Rtype_error = err) \/ (?(v916:64 word). v = bvlSem_Word64 v916 /\ Rabort
  Rtype_error = err) \/ (?(v917:num) (v918:bvlSem_v list). v = bvlSem_Block
  v917 v918 /\ Rabort Rtype_error = err) \/ (?(v919:num). v = bvlSem_CodePtr
  v919 /\ Rabort Rtype_error = err) \/ (?(v920:bool) (ptr1:num). v =
  bvlSem_RefPtr v920 ptr1 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr1
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr1 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v924:bvlSem_v) (v925:bvlSem_v list).
  vs1 = CONS v924 v925 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_LengthByteVec /\ Rabort Rtype_error = err \/ v64 = clos_DerefByteVec
  /\ Rabort Rtype_error = err \/ (?(b'':bool) (cmp:opb). v64 = clos_StringCmp
  b'' cmp /\ ((?(v937:int). v = bvlSem_Number v937 /\ Rabort Rtype_error =
  err) \/ (?(v938:64 word). v = bvlSem_Word64 v938 /\ Rabort Rtype_error =
  err) \/ (?(v939:num) (v940:bvlSem_v list). v = bvlSem_Block v939 v940
  /\ Rabort Rtype_error = err) \/ (?(v941:num). v = bvlSem_CodePtr v941
  /\ Rabort Rtype_error = err) \/ (?(v942:bool) (s1:num). v = bvlSem_RefPtr
  v942 s1 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v946:bvlSem_v)
  (v947:bvlSem_v list). vs1 = CONS v946 v947 /\ ((?(v955:int). v946 =
  bvlSem_Number v955 /\ Rabort Rtype_error = err) \/ (?(v956:64 word). v946 =
  bvlSem_Word64 v956 /\ Rabort Rtype_error = err) \/ (?(v957:num)
  (v958:bvlSem_v list). v946 = bvlSem_Block v957 v958 /\ Rabort Rtype_error =
  err) \/ (?(v959:num). v946 = bvlSem_CodePtr v959 /\ Rabort Rtype_error =
  err) \/ (?(v960:bool) (s2:num). v946 = bvlSem_RefPtr v960 s2 /\ (v947 = []
  /\ (FLOOKUP (bvlSem_state_refs s) s1 = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) s1 = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws1:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws1 /\ (FLOOKUP (bvlSem_state_refs s) s2 = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) s2 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode)
  (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err)
  \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v
  list). v271 = bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error =
  err))))) \/ (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192
  v201 /\ Rabort Rtype_error = err) \/ (?(v214:num) (v223:bool)
  (v231:bvlSem_v list) (v241:bvlSem_v) (v252:bvlSem_v list). v5 =
  bvlSem_MutBlock v214 v223 v231 v241 v252 /\ Rabort Rtype_error = err)))) \/
  (?(v964:bvlSem_v) (v965:bvlSem_v list). v947 = CONS v964 v965 /\ Rabort
  Rtype_error = err))))))))) \/ v64 = clos_XorByte /\ ((?(v977:int). v =
  bvlSem_Number v977 /\ Rabort Rtype_error = err) \/ (?(v978:64 word). v =
  bvlSem_Word64 v978 /\ Rabort Rtype_error = err) \/ (?(v979:num)
  (v980:bvlSem_v list). v = bvlSem_Block v979 v980 /\ Rabort Rtype_error =
  err) \/ (?(v981:num). v = bvlSem_CodePtr v981 /\ Rabort Rtype_error = err)
  \/ (?(v982:bool) (dst':num). v = bvlSem_RefPtr v982 dst' /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v986:bvlSem_v) (v987:bvlSem_v list). vs1
  = CONS v986 v987 /\ ((?(v995:int). v986 = bvlSem_Number v995 /\ Rabort
  Rtype_error = err) \/ (?(v996:64 word). v986 = bvlSem_Word64 v996 /\ Rabort
  Rtype_error = err) \/ (?(v997:num) (v998:bvlSem_v list). v986 =
  bvlSem_Block v997 v998 /\ Rabort Rtype_error = err) \/ (?(v999:num). v986 =
  bvlSem_CodePtr v999 /\ Rabort Rtype_error = err) \/ (?(v1000:bool)
  (src':num). v986 = bvlSem_RefPtr v1000 src' /\ (v987 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) src' = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src' = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst' = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst' = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ xor_bytes ws ds = NONE
  /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271 =
  bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))) \/
  (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort
  Rtype_error = err) \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list)
  (v241:bvlSem_v) (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231
  v241 v252 /\ Rabort Rtype_error = err)))) \/ (?(v1004:bvlSem_v)
  (v1005:bvlSem_v list). v987 = CONS v1004 v1005 /\ Rabort Rtype_error =
  err)))))))) \/ v64 = clos_BoundsCheckArray /\ ((?(v121:int). v =
  bvlSem_Number v121 /\ Rabort Rtype_error = err) \/ (?(v222:64 word). v =
  bvlSem_Word64 v222 /\ Rabort Rtype_error = err) \/ (?(v23:num)
  (v24:bvlSem_v list). v = bvlSem_Block v23 v24 /\ Rabort Rtype_error = err)
  \/ (?(v25:num). v = bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/
  (?(v261:bool) (ptr:num). v = bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30
  v31 /\ ((?(i:int). v30 = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr = SOME v1
  /\ ((?(v133:bool) (v143:(8 word) list). v1 = bvlSem_ByteArray v133 v143
  /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))) \/
  (?(v48:bvlSem_v) (v49:bvlSem_v list). v31 = CONS v48 v49 /\ Rabort
  Rtype_error = err))) \/ (?(v40:64 word). v30 = bvlSem_Word64 v40 /\ Rabort
  Rtype_error = err) \/ (?(v41:num) (v42:bvlSem_v list). v30 = bvlSem_Block
  v41 v42 /\ Rabort Rtype_error = err) \/ (?(v43:num). v30 = bvlSem_CodePtr
  v43 /\ Rabort Rtype_error = err) \/ (?(v44:bool) (v45:num). v30 =
  bvlSem_RefPtr v44 v45 /\ Rabort Rtype_error = err)))))) \/ (?(v471:bool).
  v64 = clos_BoundsCheckByte v471 /\ ((?(v142:int). v = bvlSem_Number v142
  /\ Rabort Rtype_error = err) \/ (?(v222:64 word). v = bvlSem_Word64 v222
  /\ Rabort Rtype_error = err) \/ (?(v23:num) (v24:bvlSem_v list). v =
  bvlSem_Block v23 v24 /\ Rabort Rtype_error = err) \/ (?(v25:num). v =
  bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/ (?(v261:bool) (ptr:num).
  v = bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30 v31 /\ ((?(i:int). v30
  = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v) (v49:bvlSem_v list).
  v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/ (?(v40:64 word). v30 =
  bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/ (?(v41:num) (v42:bvlSem_v
  list). v30 = bvlSem_Block v41 v42 /\ Rabort Rtype_error = err) \/
  (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort Rtype_error = err) \/
  (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45 /\ Rabort Rtype_error =
  err))))))) \/ (?(v472:num) (v473:num). v64 = clos_MutCons v472 v473
  /\ Rabort Rtype_error = err) \/ v64 = clos_UpdateCons /\ Rabort Rtype_error
  = err \/ v64 = clos_FinaliseCons /\ Rabort Rtype_error = err \/ v64 =
  clos_ConfigGC /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v1012:bvlSem_v) (v1013:bvlSem_v list). vs1 = CONS v1012 v1013
  /\ ((?(v1021:int). v1012 = bvlSem_Number v1021 /\ ((?(v1035:int)
  (v1044:bvlSem_v) (v1045:bvlSem_v list). v = bvlSem_Number v1035 /\ v1013 =
  CONS v1044 v1045 /\ Rabort Rtype_error = err) \/ (?(v1036:64 word). v =
  bvlSem_Word64 v1036 /\ Rabort Rtype_error = err) \/ (?(v1037:num)
  (v1038:bvlSem_v list). v = bvlSem_Block v1037 v1038 /\ Rabort Rtype_error =
  err) \/ (?(v1039:num). v = bvlSem_CodePtr v1039 /\ Rabort Rtype_error =
  err) \/ (?(v1040:bool) (v1041:num). v = bvlSem_RefPtr v1040 v1041 /\ Rabort
  Rtype_error = err))) \/ (?(v1022:64 word). v1012 = bvlSem_Word64 v1022
  /\ Rabort Rtype_error = err) \/ (?(v1023:num) (v1024:bvlSem_v list). v1012
  = bvlSem_Block v1023 v1024 /\ Rabort Rtype_error = err) \/ (?(v1025:num).
  v1012 = bvlSem_CodePtr v1025 /\ Rabort Rtype_error = err) \/ (?(v1026:bool)
  (v1027:num). v1012 = bvlSem_RefPtr v1026 v1027 /\ Rabort Rtype_error =
  err)))))) \/ op = clos_Install /\ bvlSem_do_install (CONS v vs1) s = Rerr
  err \/ (?(v65:ast_thunk_op). op = clos_ThunkOp v65 /\ (match v65 with
  AllocThunk m -> (if bvlSem_bad_thunk_update m v (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m v))) s) | (CONS v26
  v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match vs1 with []
  -> Rerr (Rabort Rtype_error) | (CONS v' v31) -> (match v with bvlSem_Number
  v39 -> Rerr (Rabort Rtype_error) | bvlSem_Word64 v40 -> Rerr (Rabort
  Rtype_error) | bvlSem_Block v41 v42 -> Rerr (Rabort Rtype_error) |
  bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error) | bvlSem_RefPtr v44 y1 ->
  COND v44 (\(ptr:num). (match v31 with [] -> Rerr (Rabort Rtype_error) |
  (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if bvlSem_bad_thunk_update
  m' v' (bvlSem_state_refs s) then \(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)) else
  \(ptr:num). (match v31 with [] -> (match FLOOKUP (bvlSem_state_refs s) ptr
  with NONE -> Rerr (Rabort Rtype_error) | SOME v2 -> (match v2 with
  bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) | bvlSem_ByteArray v14
  v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16 v17 -> (match v16 with
  Evaluated -> Rerr (Rabort Rtype_error) | NotEvaluated -> Rval
  (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr,bvlSem_Thunk m' v'))) s)) | bvlSem_MutBlock v18 v19 v20 v21 v22 ->
  Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)))
  y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) = Rerr err)) /\ (~(v =
  bvlSem_Boolv T) /\ ~(v = bvlSem_Boolv F) \/ (~(v = bvlSem_Boolv F) \/
  (?(n5:num). op = clos_Label n5 /\ Rabort Rtype_error = err) \/
  (?(n4:mlstring). op = clos_FFI n4 /\ ((?(v81:int). bvlSem_Boolv F =
  bvlSem_Number v81 /\ Rabort Rtype_error = err) \/ (?(v82:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v82 /\ Rabort Rtype_error = err) \/
  (?(v83:num) (v84:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v83 v84
  /\ Rabort Rtype_error = err) \/ (?(v85:num). bvlSem_Boolv F =
  bvlSem_CodePtr v85 /\ Rabort Rtype_error = err) \/ (?(v86:bool) (cptr:num).
  bvlSem_Boolv F = bvlSem_RefPtr v86 cptr /\ (vs1 = [] /\ Rabort Rtype_error
  = err \/ (?(v90:bvlSem_v) (v91:bvlSem_v list). vs1 = CONS v90 v91
  /\ ((?(v99:int). v90 = bvlSem_Number v99 /\ Rabort Rtype_error = err) \/
  (?(v100:64 word). v90 = bvlSem_Word64 v100 /\ Rabort Rtype_error = err) \/
  (?(v101:num) (v102:bvlSem_v list). v90 = bvlSem_Block v101 v102 /\ Rabort
  Rtype_error = err) \/ (?(v103:num). v90 = bvlSem_CodePtr v103 /\ Rabort
  Rtype_error = err) \/ (?(v104:bool) (ptr6:num). v90 = bvlSem_RefPtr v104
  ptr6 /\ (v91 = [] /\ (FLOOKUP (bvlSem_state_refs s) cptr = NONE /\ Rabort
  Rtype_error = err \/ (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs
  s) cptr = SOME v5 /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162
  /\ Rabort Rtype_error = err) \/ (?(v175:bool) (l:(8 word) list). v5 =
  bvlSem_ByteArray v175 l /\ (~v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 =
  NONE /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr6 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v393:bool) (l3:(8
  word) list). v271 = bvlSem_ByteArray v393 l3 /\ (~v393 \/ Rabort
  Rtype_error = err) /\ (v393 \/ (?(outcome:final_event). call_FFI
  (bvlSem_state_ffi s) (ffi_ExtCall n4) l l3 = FFI_final outcome /\ Rabort
  (Rffi_error outcome) = err))) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271
  = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))
  /\ (v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 = NONE /\ Rabort Rtype_error
  = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr6 =
  SOME v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(v393:bool) (ws:(8 word) list). v271 =
  bvlSem_ByteArray v393 ws /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v108:bvlSem_v) (v109:bvlSem_v list).
  v91 = CONS v108 v109 /\ Rabort Rtype_error = err))))))))) \/
  (?(intop:clos_int_op). op = clos_IntOp intop /\ bvlSem_do_int_app intop
  (CONS (bvlSem_Boolv F) vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop (CONS (bvlSem_Boolv F) vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(n'':num). v62 = clos_ElemAt
  n'' /\ (vs1 = [] /\ ((?(v149:int). bvlSem_Boolv F = bvlSem_Number v149
  /\ Rabort Rtype_error = err) \/ (?(v150:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v150 /\ Rabort Rtype_error = err) \/ (?(tag5:num)
  (xs5:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag5 xs5 /\ ~(n'' <
  LENGTH xs5) /\ Rabort Rtype_error = err) \/ (?(v153:num). bvlSem_Boolv F =
  bvlSem_CodePtr v153 /\ Rabort Rtype_error = err) \/ (?(v154:bool)
  (ptr':num). bvlSem_Boolv F = bvlSem_RefPtr v154 ptr' /\ (FLOOKUP
  (bvlSem_state_refs s) ptr' = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr' = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ ~(n'' < LENGTH xs)
  /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v140:bvlSem_v)
  (v141:bvlSem_v list). vs1 = CONS v140 v141 /\ Rabort Rtype_error = err)))
  \/ (?(n3:num) (l':num). v62 = clos_TagLenEq n3 l' /\ ((?(v167:int).
  bvlSem_Boolv F = bvlSem_Number v167 /\ Rabort Rtype_error = err) \/
  (?(v168:64 word). bvlSem_Boolv F = bvlSem_Word64 v168 /\ Rabort Rtype_error
  = err) \/ (?(tag4:num) (xs4:bvlSem_v list) (v176:bvlSem_v) (v177:bvlSem_v
  list). bvlSem_Boolv F = bvlSem_Block tag4 xs4 /\ vs1 = CONS v176 v177
  /\ Rabort Rtype_error = err) \/ (?(v171:num). bvlSem_Boolv F =
  bvlSem_CodePtr v171 /\ Rabort Rtype_error = err) \/ (?(v172:bool)
  (v173:num). bvlSem_Boolv F = bvlSem_RefPtr v172 v173 /\ Rabort Rtype_error
  = err))) \/ (?(l2:num). v62 = clos_LenEq l2 /\ ((?(v189:int). bvlSem_Boolv
  F = bvlSem_Number v189 /\ Rabort Rtype_error = err) \/ (?(v190:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v190 /\ Rabort Rtype_error = err) \/
  (?(tag3:num) (xs3:bvlSem_v list) (v198:bvlSem_v) (v199:bvlSem_v list).
  bvlSem_Boolv F = bvlSem_Block tag3 xs3 /\ vs1 = CONS v198 v199 /\ Rabort
  Rtype_error = err) \/ (?(v193:num). bvlSem_Boolv F = bvlSem_CodePtr v193
  /\ Rabort Rtype_error = err) \/ (?(v194:bool) (v195:num). bvlSem_Boolv F =
  bvlSem_RefPtr v194 v195 /\ Rabort Rtype_error = err))) \/ (?(n2:num). v62 =
  clos_TagEq n2 /\ ((?(v211:int). bvlSem_Boolv F = bvlSem_Number v211
  /\ Rabort Rtype_error = err) \/ (?(v212:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v212 /\ Rabort Rtype_error = err) \/ (?(tag2:num)
  (xs2:bvlSem_v list) (v220:bvlSem_v) (v221:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block tag2 xs2 /\ vs1 = CONS v220 v221 /\ Rabort Rtype_error = err)
  \/ (?(v215:num). bvlSem_Boolv F = bvlSem_CodePtr v215 /\ Rabort Rtype_error
  = err) \/ (?(v216:bool) (v217:num). bvlSem_Boolv F = bvlSem_RefPtr v216
  v217 /\ Rabort Rtype_error = err))) \/ v62 = clos_LengthBlock
  /\ ((?(v233:int). bvlSem_Boolv F = bvlSem_Number v233 /\ Rabort Rtype_error
  = err) \/ (?(v234:64 word). bvlSem_Boolv F = bvlSem_Word64 v234 /\ Rabort
  Rtype_error = err) \/ (?(tag1:num) (xs1:bvlSem_v list) (v242:bvlSem_v)
  (v243:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag1 xs1 /\ vs1 = CONS
  v242 v243 /\ Rabort Rtype_error = err) \/ (?(v237:num). bvlSem_Boolv F =
  bvlSem_CodePtr v237 /\ Rabort Rtype_error = err) \/ (?(v238:bool)
  (v239:num). bvlSem_Boolv F = bvlSem_RefPtr v238 v239 /\ Rabort Rtype_error
  = err)) \/ (?(test:ast_test). v62 = clos_BoolTest test /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v28:bvlSem_v) (l1:bvlSem_v list). vs1 =
  CONS v28 l1 /\ ((v28 = bvlSem_Boolv T \/ v28 = bvlSem_Boolv F) \/ l1 = []
  /\ Rabort Rtype_error = err \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 =
  CONS v254 v255 /\ Rabort Rtype_error = err)) /\ (~(v28 = bvlSem_Boolv T)
  /\ ~(v28 = bvlSem_Boolv F) \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 =
  CONS v254 v255 /\ Rabort Rtype_error = err))))) \/ (?(v262:bvlSem_v)
  (v263:bvlSem_v list). v62 = clos_BoolNot /\ vs1 = CONS v262 v263 /\ Rabort
  Rtype_error = err) \/ v62 = clos_BoundsCheckBlock /\ ((?(v112:int).
  bvlSem_Boolv F = bvlSem_Number v112 /\ Rabort Rtype_error = err) \/
  (?(v123:64 word). bvlSem_Boolv F = bvlSem_Word64 v123 /\ Rabort Rtype_error
  = err) \/ (?(tag:num) (ys:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag
  ys /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v201:bvlSem_v)
  (v213:bvlSem_v list). vs1 = CONS v201 v213 /\ ((?(i:int) (v381:bvlSem_v)
  (v392:bvlSem_v list). v201 = bvlSem_Number i /\ v213 = CONS v381 v392
  /\ Rabort Rtype_error = err) \/ (?(v303:64 word). v201 = bvlSem_Word64 v303
  /\ Rabort Rtype_error = err) \/ (?(v311:num) (v32:bvlSem_v list). v201 =
  bvlSem_Block v311 v32 /\ Rabort Rtype_error = err) \/ (?(v33:num). v201 =
  bvlSem_CodePtr v33 /\ Rabort Rtype_error = err) \/ (?(v34:bool) (v35:num).
  v201 = bvlSem_RefPtr v34 v35 /\ Rabort Rtype_error = err))))) \/
  (?(v152:num). bvlSem_Boolv F = bvlSem_CodePtr v152 /\ Rabort Rtype_error =
  err) \/ (?(v163:bool) (v174:num). bvlSem_Boolv F = bvlSem_RefPtr v163 v174
  /\ Rabort Rtype_error = err)) \/ (?(tag':num). v62 = clos_ConsExtend tag'
  /\ ((?(v284:int). bvlSem_Boolv F = bvlSem_Number v284 /\ Rabort Rtype_error
  = err) \/ (?(v285:64 word). bvlSem_Boolv F = bvlSem_Word64 v285 /\ Rabort
  Rtype_error = err) \/ (?(v286:num) (xs':bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block v286 xs' /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v295:bvlSem_v) (v296:bvlSem_v list). vs1 = CONS v295 v296 /\ (v296 = []
  /\ Rabort Rtype_error = err \/ (?(v301:bvlSem_v) (v302:bvlSem_v list). v296
  = CONS v301 v302 /\ (v302 = [] /\ Rabort Rtype_error = err \/
  (?(v307:bvlSem_v) (xs:bvlSem_v list). v302 = CONS v307 xs /\ ((?(tot:int).
  v307 = bvlSem_Number tot /\ ((?(len:int). v301 = bvlSem_Number len
  /\ ((?(lower:int). v295 = bvlSem_Number lower /\ (lower < &0 \/ len < &0 \/
  lower + len > &(LENGTH xs') \/ tot = &0 \/ ~(tot = &(LENGTH xs) + len))
  /\ Rabort Rtype_error = err) \/ (?(v366:64 word). v295 = bvlSem_Word64 v366
  /\ Rabort Rtype_error = err) \/ (?(v367:num) (v368:bvlSem_v list). v295 =
  bvlSem_Block v367 v368 /\ Rabort Rtype_error = err) \/ (?(v369:num). v295 =
  bvlSem_CodePtr v369 /\ Rabort Rtype_error = err) \/ (?(v370:bool)
  (v371:num). v295 = bvlSem_RefPtr v370 v371 /\ Rabort Rtype_error = err)))
  \/ (?(v345:64 word). v301 = bvlSem_Word64 v345 /\ Rabort Rtype_error = err)
  \/ (?(v346:num) (v347:bvlSem_v list). v301 = bvlSem_Block v346 v347
  /\ Rabort Rtype_error = err) \/ (?(v348:num). v301 = bvlSem_CodePtr v348
  /\ Rabort Rtype_error = err) \/ (?(v349:bool) (v350:num). v301 =
  bvlSem_RefPtr v349 v350 /\ Rabort Rtype_error = err))) \/ (?(v324:64 word).
  v307 = bvlSem_Word64 v324 /\ Rabort Rtype_error = err) \/ (?(v325:num)
  (v326:bvlSem_v list). v307 = bvlSem_Block v325 v326 /\ Rabort Rtype_error =
  err) \/ (?(v327:num). v307 = bvlSem_CodePtr v327 /\ Rabort Rtype_error =
  err) \/ (?(v328:bool) (v329:num). v307 = bvlSem_RefPtr v328 v329 /\ Rabort
  Rtype_error = err))))))))) \/ (?(v288:num). bvlSem_Boolv F = bvlSem_CodePtr
  v288 /\ Rabort Rtype_error = err) \/ (?(v289:bool) (v290:num). bvlSem_Boolv
  F = bvlSem_RefPtr v289 v290 /\ Rabort Rtype_error = err))) \/ (?(n1:num).
  v62 = clos_FromList n1 /\ (vs1 = [] /\ bvlSem_v_to_list (bvlSem_Boolv F) =
  NONE /\ Rabort Rtype_error = err \/ (?(v378:bvlSem_v) (v379:bvlSem_v list).
  vs1 = CONS v378 v379 /\ Rabort Rtype_error = err))) \/ v62 =
  clos_ListAppend /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(x2:bvlSem_v)
  (v387:bvlSem_v list). vs1 = CONS x2 v387 /\ (v387 = [] /\ (bvlSem_v_to_list
  (bvlSem_Boolv F) = NONE /\ Rabort Rtype_error = err \/ (?(xs:bvlSem_v
  list). bvlSem_v_to_list (bvlSem_Boolv F) = SOME xs /\ bvlSem_v_to_list x2 =
  NONE /\ Rabort Rtype_error = err)) \/ (?(v390:bvlSem_v) (v391:bvlSem_v
  list). v387 = CONS v390 v391 /\ Rabort Rtype_error = err)))) \/
  (?(v131:const). v62 = clos_Constant v131 /\ Rabort Rtype_error = err) \/
  v62 = clos_Equal /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(x2':bvlSem_v) (v399:bvlSem_v list). vs1 = CONS x2' v399 /\ (v399 = []
  /\ bvlSem_do_eq (bvlSem_state_refs s) (bvlSem_Boolv F) x2' = Eq_type_error
  /\ Rabort Rtype_error = err \/ (?(v402:bvlSem_v) (v403:bvlSem_v list). v399
  = CONS v402 v403 /\ Rabort Rtype_error = err)))) \/ (?(v132:const_part).
  v62 = clos_EqualConst v132 /\ (vs1 = [] /\ ((?(v6:num) (v232:num list).
  v132 = clos_Con v6 v232 /\ Rabort Rtype_error = err) \/ (?(i:int). v132 =
  clos_Int i /\ ((?(v87:64 word). bvlSem_Boolv F = bvlSem_Word64 v87
  /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v list).
  bvlSem_Boolv F = bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/
  (?(v11:num). bvlSem_Boolv F = bvlSem_CodePtr v11 /\ Rabort Rtype_error =
  err) \/ (?(v122:bool) (v134:num). bvlSem_Boolv F = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err))) \/ (?(i5:mlstring). v132 = clos_Str i5
  /\ ((?(v8:int). bvlSem_Boolv F = bvlSem_Number v8 /\ Rabort Rtype_error =
  err) \/ (?(v92:64 word). bvlSem_Boolv F = bvlSem_Word64 v92 /\ Rabort
  Rtype_error = err) \/ (?(v105:num) (v111:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block v105 v111 /\ Rabort Rtype_error = err) \/ (?(v144:num).
  bvlSem_Boolv F = bvlSem_CodePtr v144 /\ Rabort Rtype_error = err) \/
  (?(v223:bool) (p:num). bvlSem_Boolv F = bvlSem_RefPtr v223 p /\ (FLOOKUP
  (bvlSem_state_refs s) p = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) p = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(l:(8 word) list). v1 = bvlSem_ByteArray F l /\ Rabort
  Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))))))
  \/ (?(i7:64 word). v132 = clos_W64 i7 /\ ((?(v7:int). bvlSem_Boolv F =
  bvlSem_Number v7 /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v
  list). bvlSem_Boolv F = bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/
  (?(v11:num). bvlSem_Boolv F = bvlSem_CodePtr v11 /\ Rabort Rtype_error =
  err) \/ (?(v122:bool) (v134:num). bvlSem_Boolv F = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err)))) \/ (?(v410:bvlSem_v) (v411:bvlSem_v list).
  vs1 = CONS v410 v411 /\ Rabort Rtype_error = err))) \/ (?(parts':const_part
  list). v62 = clos_Build parts' /\ Rabort Rtype_error = err))) \/
  (?(v63:glob_op). op = clos_GlobOp v63 /\ (vs1 = [] /\ ((?(v430:num). v63 =
  clos_Global v430 /\ ((?(i:int). bvlSem_Boolv F = bvlSem_Number i /\ (i < &0
  /\ Rabort Rtype_error = err \/ ~(i < &0) /\ (get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = NONE /\ Rabort Rtype_error =
  err \/ get_global (num_of_int i + num_added_globals) (bvlSem_state_globals
  s) = SOME NONE /\ Rabort Rtype_error = err))) \/ (?(v440:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v440 /\ Rabort Rtype_error = err) \/
  (?(v441:num) (v442:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v441 v442
  /\ Rabort Rtype_error = err) \/ (?(v443:num). bvlSem_Boolv F =
  bvlSem_CodePtr v443 /\ Rabort Rtype_error = err) \/ (?(v444:bool)
  (v445:num). bvlSem_Boolv F = bvlSem_RefPtr v444 v445 /\ Rabort Rtype_error
  = err))) \/ (?(n':num). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = NONE /\ Rabort Rtype_error = err) \/ v63 =
  clos_AllocGlobal /\ ((?(i':int). bvlSem_Boolv F = bvlSem_Number i' /\ i' <
  &0 /\ Rabort Rtype_error = err) \/ (?(v454:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v454 /\ Rabort Rtype_error = err) \/ (?(v455:num)
  (v456:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v455 v456 /\ Rabort
  Rtype_error = err) \/ (?(v457:num). bvlSem_Boolv F = bvlSem_CodePtr v457
  /\ Rabort Rtype_error = err) \/ (?(v458:bool) (v459:num). bvlSem_Boolv F =
  bvlSem_RefPtr v458 v459 /\ Rabort Rtype_error = err)) \/ v63 =
  clos_GlobalsPtr /\ Rabort Rtype_error = err \/ v63 = clos_SetGlobalsPtr
  /\ Rabort Rtype_error = err) \/ (?(v426:bvlSem_v) (v427:bvlSem_v list). vs1
  = CONS v426 v427 /\ Rabort Rtype_error = err))) \/ (?(v64:clos_mem_op). op
  = clos_MemOp v64 /\ (v64 = clos_Update /\ ((?(v485:int). bvlSem_Boolv F =
  bvlSem_Number v485 /\ Rabort Rtype_error = err) \/ (?(v486:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v486 /\ Rabort Rtype_error = err) \/
  (?(v487:num) (v488:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v487 v488
  /\ Rabort Rtype_error = err) \/ (?(v489:num). bvlSem_Boolv F =
  bvlSem_CodePtr v489 /\ Rabort Rtype_error = err) \/ (?(v490:bool)
  (ptr5:num). bvlSem_Boolv F = bvlSem_RefPtr v490 ptr5 /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v494:bvlSem_v) (v495:bvlSem_v list). vs1 = CONS
  v494 v495 /\ (v495 = [] /\ Rabort Rtype_error = err \/ (?(x:bvlSem_v)
  (v499:bvlSem_v list). v495 = CONS x v499 /\ ((?(i6:int). v494 =
  bvlSem_Number i6 /\ (v499 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr5 =
  NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr5 = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i6) \/ ~(i6 < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v516:bvlSem_v)
  (v517:bvlSem_v list). v499 = CONS v516 v517 /\ Rabort Rtype_error = err)))
  \/ (?(v508:64 word). v494 = bvlSem_Word64 v508 /\ Rabort Rtype_error = err)
  \/ (?(v509:num) (v510:bvlSem_v list). v494 = bvlSem_Block v509 v510
  /\ Rabort Rtype_error = err) \/ (?(v511:num). v494 = bvlSem_CodePtr v511
  /\ Rabort Rtype_error = err) \/ (?(v512:bool) (v513:num). v494 =
  bvlSem_RefPtr v512 v513 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_El /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v524:bvlSem_v)
  (v525:bvlSem_v list). vs1 = CONS v524 v525 /\ ((?(i'':int). v524 =
  bvlSem_Number i'' /\ (v525 = [] /\ ((?(v551:int). bvlSem_Boolv F =
  bvlSem_Number v551 /\ Rabort Rtype_error = err) \/ (?(v552:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v552 /\ Rabort Rtype_error = err) \/
  (?(tag'':num) (xs'':bvlSem_v list). bvlSem_Boolv F = bvlSem_Block tag''
  xs'' /\ (~(&0 <= i'') \/ ~(num_of_int i'' < LENGTH xs'')) /\ Rabort
  Rtype_error = err) \/ (?(v555:num). bvlSem_Boolv F = bvlSem_CodePtr v555
  /\ Rabort Rtype_error = err) \/ (?(v556:bool) (ptr:num). bvlSem_Boolv F =
  bvlSem_RefPtr v556 ptr /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i'') \/ ~(i'' < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v542:bvlSem_v)
  (v543:bvlSem_v list). v525 = CONS v542 v543 /\ Rabort Rtype_error = err)))
  \/ (?(v534:64 word). v524 = bvlSem_Word64 v534 /\ Rabort Rtype_error = err)
  \/ (?(v535:num) (v536:bvlSem_v list). v524 = bvlSem_Block v535 v536
  /\ Rabort Rtype_error = err) \/ (?(v537:num). v524 = bvlSem_CodePtr v537
  /\ Rabort Rtype_error = err) \/ (?(v538:bool) (v539:num). v524 =
  bvlSem_RefPtr v538 v539 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_Length /\ ((?(v569:int). bvlSem_Boolv F = bvlSem_Number v569 /\ Rabort
  Rtype_error = err) \/ (?(v570:64 word). bvlSem_Boolv F = bvlSem_Word64 v570
  /\ Rabort Rtype_error = err) \/ (?(v571:num) (v572:bvlSem_v list).
  bvlSem_Boolv F = bvlSem_Block v571 v572 /\ Rabort Rtype_error = err) \/
  (?(v573:num). bvlSem_Boolv F = bvlSem_CodePtr v573 /\ Rabort Rtype_error =
  err) \/ (?(v574:bool) (ptr'':num). bvlSem_Boolv F = bvlSem_RefPtr v574
  ptr'' /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr'' = NONE /\ Rabort
  Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs
  s) ptr'' = SOME v1 /\ ((?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v578:bvlSem_v)
  (v579:bvlSem_v list). vs1 = CONS v578 v579 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByte /\ ((?(v591:int). bvlSem_Boolv F = bvlSem_Number
  v591 /\ Rabort Rtype_error = err) \/ (?(v592:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v592 /\ Rabort Rtype_error = err) \/ (?(v593:num)
  (v594:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v593 v594 /\ Rabort
  Rtype_error = err) \/ (?(v595:num). bvlSem_Boolv F = bvlSem_CodePtr v595
  /\ Rabort Rtype_error = err) \/ (?(v596:bool) (ptr4:num). bvlSem_Boolv F =
  bvlSem_RefPtr v596 ptr4 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr4
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v600:bvlSem_v) (v601:bvlSem_v list).
  vs1 = CONS v600 v601 /\ Rabort Rtype_error = err)))) \/ (?(v467:bool). v64
  = clos_RefByte v467 /\ (v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v608:bvlSem_v) (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int).
  v608 = bvlSem_Number b /\ ((?(i4:int). bvlSem_Boolv F = bvlSem_Number i4
  /\ (v609 = [] /\ Rabort Rtype_error = err \/ (?(v640:bvlSem_v)
  (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort Rtype_error = err)))
  \/ (?(v632:64 word). bvlSem_Boolv F = bvlSem_Word64 v632 /\ Rabort
  Rtype_error = err) \/ (?(v633:num) (v634:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block v633 v634 /\ Rabort Rtype_error = err) \/ (?(v635:num).
  bvlSem_Boolv F = bvlSem_CodePtr v635 /\ Rabort Rtype_error = err) \/
  (?(v636:bool) (v637:num). bvlSem_Boolv F = bvlSem_RefPtr v636 v637
  /\ Rabort Rtype_error = err))) \/ (?(v618:64 word). v608 = bvlSem_Word64
  v618 /\ Rabort Rtype_error = err) \/ (?(v619:num) (v620:bvlSem_v list).
  v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error = err) \/ (?(v621:num).
  v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error = err) \/ (?(v622:bool)
  (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort Rtype_error = err))))
  \/ ~v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v608:bvlSem_v)
  (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int). v608 =
  bvlSem_Number b /\ ((?(i4:int). bvlSem_Boolv F = bvlSem_Number i4
  /\ ((?(w:8 word). (&0 <= i4 /\ b = &(w2n w)) /\ (?(v640:bvlSem_v)
  (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort Rtype_error = err))
  \/ (!(w:8 word). ~(&0 <= i4) \/ ~(b = &(w2n w))) /\ (v609 = [] /\ Rabort
  Rtype_error = err \/ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 = CONS
  v640 v641 /\ Rabort Rtype_error = err)))) \/ (?(v632:64 word). bvlSem_Boolv
  F = bvlSem_Word64 v632 /\ Rabort Rtype_error = err) \/ (?(v633:num)
  (v634:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v633 v634 /\ Rabort
  Rtype_error = err) \/ (?(v635:num). bvlSem_Boolv F = bvlSem_CodePtr v635
  /\ Rabort Rtype_error = err) \/ (?(v636:bool) (v637:num). bvlSem_Boolv F =
  bvlSem_RefPtr v636 v637 /\ Rabort Rtype_error = err))) \/ (?(v618:64 word).
  v608 = bvlSem_Word64 v618 /\ Rabort Rtype_error = err) \/ (?(v619:num)
  (v620:bvlSem_v list). v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error =
  err) \/ (?(v621:num). v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error =
  err) \/ (?(v622:bool) (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort
  Rtype_error = err)))))) \/ v64 = clos_RefArray /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v':bvlSem_v) (v649:bvlSem_v list). vs1 = CONS v'
  v649 /\ ((?(i3:int). bvlSem_Boolv F = bvlSem_Number i3 /\ (&0 <= i3
  /\ (?(v666:bvlSem_v) (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort
  Rtype_error = err) \/ ~(&0 <= i3) /\ (v649 = [] /\ Rabort Rtype_error = err
  \/ (?(v666:bvlSem_v) (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort
  Rtype_error = err)))) \/ (?(v658:64 word). bvlSem_Boolv F = bvlSem_Word64
  v658 /\ Rabort Rtype_error = err) \/ (?(v659:num) (v660:bvlSem_v list).
  bvlSem_Boolv F = bvlSem_Block v659 v660 /\ Rabort Rtype_error = err) \/
  (?(v661:num). bvlSem_Boolv F = bvlSem_CodePtr v661 /\ Rabort Rtype_error =
  err) \/ (?(v662:bool) (v663:num). bvlSem_Boolv F = bvlSem_RefPtr v662 v663
  /\ Rabort Rtype_error = err)))) \/ v64 = clos_DerefByte /\ ((?(v679:int).
  bvlSem_Boolv F = bvlSem_Number v679 /\ Rabort Rtype_error = err) \/
  (?(v680:64 word). bvlSem_Boolv F = bvlSem_Word64 v680 /\ Rabort Rtype_error
  = err) \/ (?(v681:num) (v682:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block
  v681 v682 /\ Rabort Rtype_error = err) \/ (?(v683:num). bvlSem_Boolv F =
  bvlSem_CodePtr v683 /\ Rabort Rtype_error = err) \/ (?(v684:bool)
  (ptr3:num). bvlSem_Boolv F = bvlSem_RefPtr v684 ptr3 /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v688:bvlSem_v) (v689:bvlSem_v list). vs1 = CONS
  v688 v689 /\ ((?(i2:int). v688 = bvlSem_Number i2 /\ (v689 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr3 = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr3 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ (~(&0 <= i2) \/ ~(i2 < &(LENGTH ws))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v706:bvlSem_v)
  (v707:bvlSem_v list). v689 = CONS v706 v707 /\ Rabort Rtype_error = err)))
  \/ (?(v698:64 word). v688 = bvlSem_Word64 v698 /\ Rabort Rtype_error = err)
  \/ (?(v699:num) (v700:bvlSem_v list). v688 = bvlSem_Block v699 v700
  /\ Rabort Rtype_error = err) \/ (?(v701:num). v688 = bvlSem_CodePtr v701
  /\ Rabort Rtype_error = err) \/ (?(v702:bool) (v703:num). v688 =
  bvlSem_RefPtr v702 v703 /\ Rabort Rtype_error = err)))))) \/ v64 =
  clos_UpdateByte /\ ((?(v719:int). bvlSem_Boolv F = bvlSem_Number v719
  /\ Rabort Rtype_error = err) \/ (?(v720:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v720 /\ Rabort Rtype_error = err) \/ (?(v721:num)
  (v722:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v721 v722 /\ Rabort
  Rtype_error = err) \/ (?(v723:num). bvlSem_Boolv F = bvlSem_CodePtr v723
  /\ Rabort Rtype_error = err) \/ (?(v724:bool) (ptr2:num). bvlSem_Boolv F =
  bvlSem_RefPtr v724 ptr2 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v728:bvlSem_v) (v729:bvlSem_v list). vs1 = CONS v728 v729 /\ (v729 = []
  /\ Rabort Rtype_error = err \/ (?(v732:bvlSem_v) (v733:bvlSem_v list). v729
  = CONS v732 v733 /\ ((?(b':int). v732 = bvlSem_Number b' /\ ((?(i1:int).
  v728 = bvlSem_Number i1 /\ (v733 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr2 = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr2 = SOME v1 /\ ((?(v12:bvlSem_v list). v1
  = bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(f:bool) (bs:(8
  word) list). v1 = bvlSem_ByteArray f bs /\ (!(w:8 word). ~(&0 <= i1) \/
  ~(i1 < &(LENGTH bs)) \/ ~(b' = &(w2n w))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v764:bvlSem_v)
  (v765:bvlSem_v list). v733 = CONS v764 v765 /\ Rabort Rtype_error = err)))
  \/ (?(v756:64 word). v728 = bvlSem_Word64 v756 /\ Rabort Rtype_error = err)
  \/ (?(v757:num) (v758:bvlSem_v list). v728 = bvlSem_Block v757 v758
  /\ Rabort Rtype_error = err) \/ (?(v759:num). v728 = bvlSem_CodePtr v759
  /\ Rabort Rtype_error = err) \/ (?(v760:bool) (v761:num). v728 =
  bvlSem_RefPtr v760 v761 /\ Rabort Rtype_error = err))) \/ (?(v742:64 word).
  v732 = bvlSem_Word64 v742 /\ Rabort Rtype_error = err) \/ (?(v743:num)
  (v744:bvlSem_v list). v732 = bvlSem_Block v743 v744 /\ Rabort Rtype_error =
  err) \/ (?(v745:num). v732 = bvlSem_CodePtr v745 /\ Rabort Rtype_error =
  err) \/ (?(v746:bool) (v747:num). v732 = bvlSem_RefPtr v746 v747 /\ Rabort
  Rtype_error = err)))))))) \/ v64 = clos_ConcatByteVec /\ (vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list
  (bvlSem_Boolv F) = SOME (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP
  (bvlSem_state_refs s)) ps = MAP (SOME o bvlSem_ByteArray T) wss) = NONE
  /\ Rabort Rtype_error = err \/ (?(v772:bvlSem_v) (v773:bvlSem_v list). vs1
  = CONS v772 v773 /\ Rabort Rtype_error = err)) \/ (?(v468:bool). v64 =
  clos_CopyByte v468 /\ (v468 /\ ((?(v785:int). bvlSem_Boolv F =
  bvlSem_Number v785 /\ Rabort Rtype_error = err) \/ (?(v786:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v787 v788
  /\ Rabort Rtype_error = err) \/ (?(v789:num). bvlSem_Boolv F =
  bvlSem_CodePtr v789 /\ Rabort Rtype_error = err) \/ (?(v790:bool)
  (src:num). bvlSem_Boolv F = bvlSem_RefPtr v790 src /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v794:bvlSem_v) (v795:bvlSem_v list). vs1 = CONS
  v794 v795 /\ (v795 = [] /\ Rabort Rtype_error = err \/ (?(v798:bvlSem_v)
  (v799:bvlSem_v list). v795 = CONS v798 v799 /\ (v799 = []
  /\ ((?(len'':int). v798 = bvlSem_Number len'' /\ ((?(srcoff':int). v794 =
  bvlSem_Number srcoff' /\ (FLOOKUP (bvlSem_state_refs s) src = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) src = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v133:bool) (ws:(8
  word) list). v1 = bvlSem_ByteArray v133 ws /\ copy_array (ws,srcoff') len''
  NONE = NONE /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err))))) \/ (?(v826:64 word). v794 = bvlSem_Word64
  v826 /\ Rabort Rtype_error = err) \/ (?(v827:num) (v828:bvlSem_v list).
  v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error = err) \/ (?(v829:num).
  v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error = err) \/ (?(v830:bool)
  (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort Rtype_error = err)))
  \/ (?(v812:64 word). v798 = bvlSem_Word64 v812 /\ Rabort Rtype_error = err)
  \/ (?(v813:num) (v814:bvlSem_v list). v798 = bvlSem_Block v813 v814
  /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 = bvlSem_CodePtr v815
  /\ Rabort Rtype_error = err) \/ (?(v816:bool) (v817:num). v798 =
  bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/ (?(v802:bvlSem_v)
  (v803:bvlSem_v list). v799 = CONS v802 v803 /\ ((?(v839:int). v802 =
  bvlSem_Number v839 /\ Rabort Rtype_error = err) \/ (?(v840:64 word). v802 =
  bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/ (?(v841:num)
  (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort Rtype_error =
  err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort Rtype_error =
  err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844 dst /\ (v803 =
  [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v) (v849:bvlSem_v list).
  v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 = bvlSem_Number dstoff
  /\ ((?(len':int). v798 = bvlSem_Number len' /\ ((?(srcoff:int). v794 =
  bvlSem_Number srcoff /\ (v849 = [] /\ Rabort Rtype_error = err \/
  (?(v894:bvlSem_v) (v895:bvlSem_v list). v849 = CONS v894 v895 /\ Rabort
  Rtype_error = err))) \/ (?(v886:64 word). v794 = bvlSem_Word64 v886
  /\ Rabort Rtype_error = err) \/ (?(v887:num) (v888:bvlSem_v list). v794 =
  bvlSem_Block v887 v888 /\ Rabort Rtype_error = err) \/ (?(v889:num). v794 =
  bvlSem_CodePtr v889 /\ Rabort Rtype_error = err) \/ (?(v890:bool)
  (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort Rtype_error = err)))
  \/ (?(v872:64 word). v798 = bvlSem_Word64 v872 /\ Rabort Rtype_error = err)
  \/ (?(v873:num) (v874:bvlSem_v list). v798 = bvlSem_Block v873 v874
  /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 = bvlSem_CodePtr v875
  /\ Rabort Rtype_error = err) \/ (?(v876:bool) (v877:num). v798 =
  bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err))) \/ (?(v858:64 word).
  v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err) \/ (?(v859:num)
  (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860 /\ Rabort Rtype_error =
  err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861 /\ Rabort Rtype_error =
  err) \/ (?(v862:bool) (v863:num). v848 = bvlSem_RefPtr v862 v863 /\ Rabort
  Rtype_error = err)))))))))))))) \/ ~v468 /\ ((?(v785:int). bvlSem_Boolv F =
  bvlSem_Number v785 /\ Rabort Rtype_error = err) \/ (?(v786:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v787 v788
  /\ Rabort Rtype_error = err) \/ (?(v789:num). bvlSem_Boolv F =
  bvlSem_CodePtr v789 /\ Rabort Rtype_error = err) \/ (?(v790:bool)
  (src:num). bvlSem_Boolv F = bvlSem_RefPtr v790 src /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v794:bvlSem_v) (v795:bvlSem_v list). vs1 = CONS
  v794 v795 /\ (v795 = [] /\ Rabort Rtype_error = err \/ (?(v798:bvlSem_v)
  (v799:bvlSem_v list). v795 = CONS v798 v799 /\ (v799 = []
  /\ ((?(len'':int). v798 = bvlSem_Number len'' /\ ((?(srcoff':int). v794 =
  bvlSem_Number srcoff' /\ Rabort Rtype_error = err) \/ (?(v826:64 word).
  v794 = bvlSem_Word64 v826 /\ Rabort Rtype_error = err) \/ (?(v827:num)
  (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error =
  err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error =
  err) \/ (?(v830:bool) (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort
  Rtype_error = err))) \/ (?(v812:64 word). v798 = bvlSem_Word64 v812
  /\ Rabort Rtype_error = err) \/ (?(v813:num) (v814:bvlSem_v list). v798 =
  bvlSem_Block v813 v814 /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 =
  bvlSem_CodePtr v815 /\ Rabort Rtype_error = err) \/ (?(v816:bool)
  (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/
  (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS v802 v803
  /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error = err) \/
  (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/
  (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort
  Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort
  Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844
  dst /\ (v803 = [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v)
  (v849:bvlSem_v list). v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 =
  bvlSem_Number dstoff /\ ((?(len':int). v798 = bvlSem_Number len'
  /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ copy_array (ws,srcoff) len'
  (SOME (ds,dstoff)) = NONE /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v894:bvlSem_v) (v895:bvlSem_v list).
  v849 = CONS v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word).
  v794 = bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))))) \/ v64
  = clos_FromListByte /\ (vs1 = [] /\ some (\(ns:num list). bvlSem_v_to_list
  (bvlSem_Boolv F) = SOME (MAP (bvlSem_Number o int_of_num) ns) /\ ALL
  (\(n:num). n < 256) ns) = NONE /\ Rabort Rtype_error = err \/
  (?(v902:bvlSem_v) (v903:bvlSem_v list). vs1 = CONS v902 v903 /\ Rabort
  Rtype_error = err)) \/ v64 = clos_ToListByte /\ ((?(v915:int). bvlSem_Boolv
  F = bvlSem_Number v915 /\ Rabort Rtype_error = err) \/ (?(v916:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v916 /\ Rabort Rtype_error = err) \/
  (?(v917:num) (v918:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v917 v918
  /\ Rabort Rtype_error = err) \/ (?(v919:num). bvlSem_Boolv F =
  bvlSem_CodePtr v919 /\ Rabort Rtype_error = err) \/ (?(v920:bool)
  (ptr1:num). bvlSem_Boolv F = bvlSem_RefPtr v920 ptr1 /\ (vs1 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr1 = NONE /\ Rabort Rtype_error = err
  \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr1 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v924:bvlSem_v)
  (v925:bvlSem_v list). vs1 = CONS v924 v925 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByteVec /\ Rabort Rtype_error = err \/ v64 =
  clos_DerefByteVec /\ Rabort Rtype_error = err \/ (?(b'':bool) (cmp:opb).
  v64 = clos_StringCmp b'' cmp /\ ((?(v937:int). bvlSem_Boolv F =
  bvlSem_Number v937 /\ Rabort Rtype_error = err) \/ (?(v938:64 word).
  bvlSem_Boolv F = bvlSem_Word64 v938 /\ Rabort Rtype_error = err) \/
  (?(v939:num) (v940:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v939 v940
  /\ Rabort Rtype_error = err) \/ (?(v941:num). bvlSem_Boolv F =
  bvlSem_CodePtr v941 /\ Rabort Rtype_error = err) \/ (?(v942:bool) (s1:num).
  bvlSem_Boolv F = bvlSem_RefPtr v942 s1 /\ (vs1 = [] /\ Rabort Rtype_error =
  err \/ (?(v946:bvlSem_v) (v947:bvlSem_v list). vs1 = CONS v946 v947
  /\ ((?(v955:int). v946 = bvlSem_Number v955 /\ Rabort Rtype_error = err) \/
  (?(v956:64 word). v946 = bvlSem_Word64 v956 /\ Rabort Rtype_error = err) \/
  (?(v957:num) (v958:bvlSem_v list). v946 = bvlSem_Block v957 v958 /\ Rabort
  Rtype_error = err) \/ (?(v959:num). v946 = bvlSem_CodePtr v959 /\ Rabort
  Rtype_error = err) \/ (?(v960:bool) (s2:num). v946 = bvlSem_RefPtr v960 s2
  /\ (v947 = [] /\ (FLOOKUP (bvlSem_state_refs s) s1 = NONE /\ Rabort
  Rtype_error = err \/ (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs
  s) s1 = SOME v5 /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162
  /\ Rabort Rtype_error = err) \/ (?(v175:bool) (ws1:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws1 /\ (FLOOKUP (bvlSem_state_refs s) s2 = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) s2 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode)
  (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err)
  \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v
  list). v271 = bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error =
  err))))) \/ (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192
  v201 /\ Rabort Rtype_error = err) \/ (?(v214:num) (v223:bool)
  (v231:bvlSem_v list) (v241:bvlSem_v) (v252:bvlSem_v list). v5 =
  bvlSem_MutBlock v214 v223 v231 v241 v252 /\ Rabort Rtype_error = err)))) \/
  (?(v964:bvlSem_v) (v965:bvlSem_v list). v947 = CONS v964 v965 /\ Rabort
  Rtype_error = err))))))))) \/ v64 = clos_XorByte /\ ((?(v977:int).
  bvlSem_Boolv F = bvlSem_Number v977 /\ Rabort Rtype_error = err) \/
  (?(v978:64 word). bvlSem_Boolv F = bvlSem_Word64 v978 /\ Rabort Rtype_error
  = err) \/ (?(v979:num) (v980:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block
  v979 v980 /\ Rabort Rtype_error = err) \/ (?(v981:num). bvlSem_Boolv F =
  bvlSem_CodePtr v981 /\ Rabort Rtype_error = err) \/ (?(v982:bool)
  (dst':num). bvlSem_Boolv F = bvlSem_RefPtr v982 dst' /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v986:bvlSem_v) (v987:bvlSem_v list). vs1 = CONS
  v986 v987 /\ ((?(v995:int). v986 = bvlSem_Number v995 /\ Rabort Rtype_error
  = err) \/ (?(v996:64 word). v986 = bvlSem_Word64 v996 /\ Rabort Rtype_error
  = err) \/ (?(v997:num) (v998:bvlSem_v list). v986 = bvlSem_Block v997 v998
  /\ Rabort Rtype_error = err) \/ (?(v999:num). v986 = bvlSem_CodePtr v999
  /\ Rabort Rtype_error = err) \/ (?(v1000:bool) (src':num). v986 =
  bvlSem_RefPtr v1000 src' /\ (v987 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  src' = NONE /\ Rabort Rtype_error = err \/ (?(v5:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) src' = SOME v5 /\ ((?(v162:bvlSem_v list). v5
  = bvlSem_ValueArray v162 /\ Rabort Rtype_error = err) \/ (?(v175:bool)
  (ws:(8 word) list). v5 = bvlSem_ByteArray v175 ws /\ (FLOOKUP
  (bvlSem_state_refs s) dst' = NONE /\ Rabort Rtype_error = err \/
  (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) dst' = SOME
  v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(fl:bool) (ds:(8 word) list). v271 =
  bvlSem_ByteArray fl ds /\ xor_bytes ws ds = NONE /\ Rabort Rtype_error =
  err) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v1004:bvlSem_v) (v1005:bvlSem_v
  list). v987 = CONS v1004 v1005 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_BoundsCheckArray /\ ((?(v121:int). bvlSem_Boolv F = bvlSem_Number v121
  /\ Rabort Rtype_error = err) \/ (?(v222:64 word). bvlSem_Boolv F =
  bvlSem_Word64 v222 /\ Rabort Rtype_error = err) \/ (?(v23:num)
  (v24:bvlSem_v list). bvlSem_Boolv F = bvlSem_Block v23 v24 /\ Rabort
  Rtype_error = err) \/ (?(v25:num). bvlSem_Boolv F = bvlSem_CodePtr v25
  /\ Rabort Rtype_error = err) \/ (?(v261:bool) (ptr:num). bvlSem_Boolv F =
  bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30 v31 /\ ((?(i:int). v30
  = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(v133:bool) (v143:(8 word) list).
  v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v) (v49:bvlSem_v
  list). v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/ (?(v40:64
  word). v30 = bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/ (?(v41:num)
  (v42:bvlSem_v list). v30 = bvlSem_Block v41 v42 /\ Rabort Rtype_error =
  err) \/ (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort Rtype_error = err)
  \/ (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45 /\ Rabort
  Rtype_error = err)))))) \/ (?(v471:bool). v64 = clos_BoundsCheckByte v471
  /\ ((?(v142:int). bvlSem_Boolv F = bvlSem_Number v142 /\ Rabort Rtype_error
  = err) \/ (?(v222:64 word). bvlSem_Boolv F = bvlSem_Word64 v222 /\ Rabort
  Rtype_error = err) \/ (?(v23:num) (v24:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block v23 v24 /\ Rabort Rtype_error = err) \/ (?(v25:num).
  bvlSem_Boolv F = bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/
  (?(v261:bool) (ptr:num). bvlSem_Boolv F = bvlSem_RefPtr v261 ptr /\ (vs1 =
  [] /\ Rabort Rtype_error = err \/ (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1
  = CONS v30 v31 /\ ((?(i:int). v30 = bvlSem_Number i /\ (v31 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v)
  (v49:bvlSem_v list). v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/
  (?(v40:64 word). v30 = bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/
  (?(v41:num) (v42:bvlSem_v list). v30 = bvlSem_Block v41 v42 /\ Rabort
  Rtype_error = err) \/ (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort
  Rtype_error = err) \/ (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45
  /\ Rabort Rtype_error = err))))))) \/ (?(v472:num) (v473:num). v64 =
  clos_MutCons v472 v473 /\ Rabort Rtype_error = err) \/ v64 =
  clos_UpdateCons /\ Rabort Rtype_error = err \/ v64 = clos_FinaliseCons
  /\ Rabort Rtype_error = err \/ v64 = clos_ConfigGC /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v1012:bvlSem_v) (v1013:bvlSem_v list). vs1 = CONS
  v1012 v1013 /\ ((?(v1021:int). v1012 = bvlSem_Number v1021
  /\ ((?(v1035:int) (v1044:bvlSem_v) (v1045:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Number v1035 /\ v1013 = CONS v1044 v1045 /\ Rabort Rtype_error =
  err) \/ (?(v1036:64 word). bvlSem_Boolv F = bvlSem_Word64 v1036 /\ Rabort
  Rtype_error = err) \/ (?(v1037:num) (v1038:bvlSem_v list). bvlSem_Boolv F =
  bvlSem_Block v1037 v1038 /\ Rabort Rtype_error = err) \/ (?(v1039:num).
  bvlSem_Boolv F = bvlSem_CodePtr v1039 /\ Rabort Rtype_error = err) \/
  (?(v1040:bool) (v1041:num). bvlSem_Boolv F = bvlSem_RefPtr v1040 v1041
  /\ Rabort Rtype_error = err))) \/ (?(v1022:64 word). v1012 = bvlSem_Word64
  v1022 /\ Rabort Rtype_error = err) \/ (?(v1023:num) (v1024:bvlSem_v list).
  v1012 = bvlSem_Block v1023 v1024 /\ Rabort Rtype_error = err) \/
  (?(v1025:num). v1012 = bvlSem_CodePtr v1025 /\ Rabort Rtype_error = err) \/
  (?(v1026:bool) (v1027:num). v1012 = bvlSem_RefPtr v1026 v1027 /\ Rabort
  Rtype_error = err)))))) \/ op = clos_Install /\ bvlSem_do_install (CONS
  (bvlSem_Boolv F) vs1) s = Rerr err \/ (?(v65:ast_thunk_op). op =
  clos_ThunkOp v65 /\ (match v65 with AllocThunk m -> (if
  bvlSem_bad_thunk_update m (bvlSem_Boolv F) (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m (bvlSem_Boolv F)))) s)
  | (CONS v26 v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match
  vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v' v31) -> (match
  bvlSem_Boolv F with bvlSem_Number v39 -> Rerr (Rabort Rtype_error) |
  bvlSem_Word64 v40 -> Rerr (Rabort Rtype_error) | bvlSem_Block v41 v42 ->
  Rerr (Rabort Rtype_error) | bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error)
  | bvlSem_RefPtr v44 y1 -> COND v44 (\(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if
  bvlSem_bad_thunk_update m' v' (bvlSem_state_refs s) then \(ptr:num). (match
  v31 with [] -> Rerr (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort
  Rtype_error)) else \(ptr:num). (match v31 with [] -> (match FLOOKUP
  (bvlSem_state_refs s) ptr with NONE -> Rerr (Rabort Rtype_error) | SOME v2
  -> (match v2 with bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) |
  bvlSem_ByteArray v14 v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16
  v17 -> (match v16 with Evaluated -> Rerr (Rabort Rtype_error) |
  NotEvaluated -> Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m' v'))) s)) | bvlSem_MutBlock
  v18 v19 v20 v21 v22 -> Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error))) y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) =
  Rerr err)) /\ (v = bvlSem_Boolv F \/ (~(v = bvlSem_Boolv T) \/ (?(n5:num).
  op = clos_Label n5 /\ Rabort Rtype_error = err) \/ (?(n4:mlstring). op =
  clos_FFI n4 /\ ((?(v81:int). bvlSem_Boolv T = bvlSem_Number v81 /\ Rabort
  Rtype_error = err) \/ (?(v82:64 word). bvlSem_Boolv T = bvlSem_Word64 v82
  /\ Rabort Rtype_error = err) \/ (?(v83:num) (v84:bvlSem_v list).
  bvlSem_Boolv T = bvlSem_Block v83 v84 /\ Rabort Rtype_error = err) \/
  (?(v85:num). bvlSem_Boolv T = bvlSem_CodePtr v85 /\ Rabort Rtype_error =
  err) \/ (?(v86:bool) (cptr:num). bvlSem_Boolv T = bvlSem_RefPtr v86 cptr
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v90:bvlSem_v) (v91:bvlSem_v
  list). vs1 = CONS v90 v91 /\ ((?(v99:int). v90 = bvlSem_Number v99
  /\ Rabort Rtype_error = err) \/ (?(v100:64 word). v90 = bvlSem_Word64 v100
  /\ Rabort Rtype_error = err) \/ (?(v101:num) (v102:bvlSem_v list). v90 =
  bvlSem_Block v101 v102 /\ Rabort Rtype_error = err) \/ (?(v103:num). v90 =
  bvlSem_CodePtr v103 /\ Rabort Rtype_error = err) \/ (?(v104:bool)
  (ptr6:num). v90 = bvlSem_RefPtr v104 ptr6 /\ (v91 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) cptr = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) cptr = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (l:(8 word) list). v5 =
  bvlSem_ByteArray v175 l /\ (~v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 =
  NONE /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr6 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v393:bool) (l3:(8
  word) list). v271 = bvlSem_ByteArray v393 l3 /\ (~v393 \/ Rabort
  Rtype_error = err) /\ (v393 \/ (?(outcome:final_event). call_FFI
  (bvlSem_state_ffi s) (ffi_ExtCall n4) l l3 = FFI_final outcome /\ Rabort
  (Rffi_error outcome) = err))) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271
  = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))
  /\ (v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 = NONE /\ Rabort Rtype_error
  = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr6 =
  SOME v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(v393:bool) (ws:(8 word) list). v271 =
  bvlSem_ByteArray v393 ws /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v108:bvlSem_v) (v109:bvlSem_v list).
  v91 = CONS v108 v109 /\ Rabort Rtype_error = err))))))))) \/
  (?(intop:clos_int_op). op = clos_IntOp intop /\ bvlSem_do_int_app intop
  (CONS (bvlSem_Boolv T) vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop (CONS (bvlSem_Boolv T) vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(n'':num). v62 = clos_ElemAt
  n'' /\ (vs1 = [] /\ ((?(v149:int). bvlSem_Boolv T = bvlSem_Number v149
  /\ Rabort Rtype_error = err) \/ (?(v150:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v150 /\ Rabort Rtype_error = err) \/ (?(tag5:num)
  (xs5:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag5 xs5 /\ ~(n'' <
  LENGTH xs5) /\ Rabort Rtype_error = err) \/ (?(v153:num). bvlSem_Boolv T =
  bvlSem_CodePtr v153 /\ Rabort Rtype_error = err) \/ (?(v154:bool)
  (ptr':num). bvlSem_Boolv T = bvlSem_RefPtr v154 ptr' /\ (FLOOKUP
  (bvlSem_state_refs s) ptr' = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr' = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ ~(n'' < LENGTH xs)
  /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v140:bvlSem_v)
  (v141:bvlSem_v list). vs1 = CONS v140 v141 /\ Rabort Rtype_error = err)))
  \/ (?(n3:num) (l':num). v62 = clos_TagLenEq n3 l' /\ ((?(v167:int).
  bvlSem_Boolv T = bvlSem_Number v167 /\ Rabort Rtype_error = err) \/
  (?(v168:64 word). bvlSem_Boolv T = bvlSem_Word64 v168 /\ Rabort Rtype_error
  = err) \/ (?(tag4:num) (xs4:bvlSem_v list) (v176:bvlSem_v) (v177:bvlSem_v
  list). bvlSem_Boolv T = bvlSem_Block tag4 xs4 /\ vs1 = CONS v176 v177
  /\ Rabort Rtype_error = err) \/ (?(v171:num). bvlSem_Boolv T =
  bvlSem_CodePtr v171 /\ Rabort Rtype_error = err) \/ (?(v172:bool)
  (v173:num). bvlSem_Boolv T = bvlSem_RefPtr v172 v173 /\ Rabort Rtype_error
  = err))) \/ (?(l2:num). v62 = clos_LenEq l2 /\ ((?(v189:int). bvlSem_Boolv
  T = bvlSem_Number v189 /\ Rabort Rtype_error = err) \/ (?(v190:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v190 /\ Rabort Rtype_error = err) \/
  (?(tag3:num) (xs3:bvlSem_v list) (v198:bvlSem_v) (v199:bvlSem_v list).
  bvlSem_Boolv T = bvlSem_Block tag3 xs3 /\ vs1 = CONS v198 v199 /\ Rabort
  Rtype_error = err) \/ (?(v193:num). bvlSem_Boolv T = bvlSem_CodePtr v193
  /\ Rabort Rtype_error = err) \/ (?(v194:bool) (v195:num). bvlSem_Boolv T =
  bvlSem_RefPtr v194 v195 /\ Rabort Rtype_error = err))) \/ (?(n2:num). v62 =
  clos_TagEq n2 /\ ((?(v211:int). bvlSem_Boolv T = bvlSem_Number v211
  /\ Rabort Rtype_error = err) \/ (?(v212:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v212 /\ Rabort Rtype_error = err) \/ (?(tag2:num)
  (xs2:bvlSem_v list) (v220:bvlSem_v) (v221:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block tag2 xs2 /\ vs1 = CONS v220 v221 /\ Rabort Rtype_error = err)
  \/ (?(v215:num). bvlSem_Boolv T = bvlSem_CodePtr v215 /\ Rabort Rtype_error
  = err) \/ (?(v216:bool) (v217:num). bvlSem_Boolv T = bvlSem_RefPtr v216
  v217 /\ Rabort Rtype_error = err))) \/ v62 = clos_LengthBlock
  /\ ((?(v233:int). bvlSem_Boolv T = bvlSem_Number v233 /\ Rabort Rtype_error
  = err) \/ (?(v234:64 word). bvlSem_Boolv T = bvlSem_Word64 v234 /\ Rabort
  Rtype_error = err) \/ (?(tag1:num) (xs1:bvlSem_v list) (v242:bvlSem_v)
  (v243:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag1 xs1 /\ vs1 = CONS
  v242 v243 /\ Rabort Rtype_error = err) \/ (?(v237:num). bvlSem_Boolv T =
  bvlSem_CodePtr v237 /\ Rabort Rtype_error = err) \/ (?(v238:bool)
  (v239:num). bvlSem_Boolv T = bvlSem_RefPtr v238 v239 /\ Rabort Rtype_error
  = err)) \/ (?(test:ast_test). v62 = clos_BoolTest test /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v28:bvlSem_v) (l1:bvlSem_v list). vs1 =
  CONS v28 l1 /\ ((v28 = bvlSem_Boolv T \/ v28 = bvlSem_Boolv F) \/ l1 = []
  /\ Rabort Rtype_error = err \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 =
  CONS v254 v255 /\ Rabort Rtype_error = err)) /\ (~(v28 = bvlSem_Boolv T)
  /\ ~(v28 = bvlSem_Boolv F) \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 =
  CONS v254 v255 /\ Rabort Rtype_error = err))))) \/ (?(v262:bvlSem_v)
  (v263:bvlSem_v list). v62 = clos_BoolNot /\ vs1 = CONS v262 v263 /\ Rabort
  Rtype_error = err) \/ v62 = clos_BoundsCheckBlock /\ ((?(v112:int).
  bvlSem_Boolv T = bvlSem_Number v112 /\ Rabort Rtype_error = err) \/
  (?(v123:64 word). bvlSem_Boolv T = bvlSem_Word64 v123 /\ Rabort Rtype_error
  = err) \/ (?(tag:num) (ys:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag
  ys /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v201:bvlSem_v)
  (v213:bvlSem_v list). vs1 = CONS v201 v213 /\ ((?(i:int) (v381:bvlSem_v)
  (v392:bvlSem_v list). v201 = bvlSem_Number i /\ v213 = CONS v381 v392
  /\ Rabort Rtype_error = err) \/ (?(v303:64 word). v201 = bvlSem_Word64 v303
  /\ Rabort Rtype_error = err) \/ (?(v311:num) (v32:bvlSem_v list). v201 =
  bvlSem_Block v311 v32 /\ Rabort Rtype_error = err) \/ (?(v33:num). v201 =
  bvlSem_CodePtr v33 /\ Rabort Rtype_error = err) \/ (?(v34:bool) (v35:num).
  v201 = bvlSem_RefPtr v34 v35 /\ Rabort Rtype_error = err))))) \/
  (?(v152:num). bvlSem_Boolv T = bvlSem_CodePtr v152 /\ Rabort Rtype_error =
  err) \/ (?(v163:bool) (v174:num). bvlSem_Boolv T = bvlSem_RefPtr v163 v174
  /\ Rabort Rtype_error = err)) \/ (?(tag':num). v62 = clos_ConsExtend tag'
  /\ ((?(v284:int). bvlSem_Boolv T = bvlSem_Number v284 /\ Rabort Rtype_error
  = err) \/ (?(v285:64 word). bvlSem_Boolv T = bvlSem_Word64 v285 /\ Rabort
  Rtype_error = err) \/ (?(v286:num) (xs':bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block v286 xs' /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v295:bvlSem_v) (v296:bvlSem_v list). vs1 = CONS v295 v296 /\ (v296 = []
  /\ Rabort Rtype_error = err \/ (?(v301:bvlSem_v) (v302:bvlSem_v list). v296
  = CONS v301 v302 /\ (v302 = [] /\ Rabort Rtype_error = err \/
  (?(v307:bvlSem_v) (xs:bvlSem_v list). v302 = CONS v307 xs /\ ((?(tot:int).
  v307 = bvlSem_Number tot /\ ((?(len:int). v301 = bvlSem_Number len
  /\ ((?(lower:int). v295 = bvlSem_Number lower /\ (lower < &0 \/ len < &0 \/
  lower + len > &(LENGTH xs') \/ tot = &0 \/ ~(tot = &(LENGTH xs) + len))
  /\ Rabort Rtype_error = err) \/ (?(v366:64 word). v295 = bvlSem_Word64 v366
  /\ Rabort Rtype_error = err) \/ (?(v367:num) (v368:bvlSem_v list). v295 =
  bvlSem_Block v367 v368 /\ Rabort Rtype_error = err) \/ (?(v369:num). v295 =
  bvlSem_CodePtr v369 /\ Rabort Rtype_error = err) \/ (?(v370:bool)
  (v371:num). v295 = bvlSem_RefPtr v370 v371 /\ Rabort Rtype_error = err)))
  \/ (?(v345:64 word). v301 = bvlSem_Word64 v345 /\ Rabort Rtype_error = err)
  \/ (?(v346:num) (v347:bvlSem_v list). v301 = bvlSem_Block v346 v347
  /\ Rabort Rtype_error = err) \/ (?(v348:num). v301 = bvlSem_CodePtr v348
  /\ Rabort Rtype_error = err) \/ (?(v349:bool) (v350:num). v301 =
  bvlSem_RefPtr v349 v350 /\ Rabort Rtype_error = err))) \/ (?(v324:64 word).
  v307 = bvlSem_Word64 v324 /\ Rabort Rtype_error = err) \/ (?(v325:num)
  (v326:bvlSem_v list). v307 = bvlSem_Block v325 v326 /\ Rabort Rtype_error =
  err) \/ (?(v327:num). v307 = bvlSem_CodePtr v327 /\ Rabort Rtype_error =
  err) \/ (?(v328:bool) (v329:num). v307 = bvlSem_RefPtr v328 v329 /\ Rabort
  Rtype_error = err))))))))) \/ (?(v288:num). bvlSem_Boolv T = bvlSem_CodePtr
  v288 /\ Rabort Rtype_error = err) \/ (?(v289:bool) (v290:num). bvlSem_Boolv
  T = bvlSem_RefPtr v289 v290 /\ Rabort Rtype_error = err))) \/ (?(n1:num).
  v62 = clos_FromList n1 /\ (vs1 = [] /\ bvlSem_v_to_list (bvlSem_Boolv T) =
  NONE /\ Rabort Rtype_error = err \/ (?(v378:bvlSem_v) (v379:bvlSem_v list).
  vs1 = CONS v378 v379 /\ Rabort Rtype_error = err))) \/ v62 =
  clos_ListAppend /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(x2:bvlSem_v)
  (v387:bvlSem_v list). vs1 = CONS x2 v387 /\ (v387 = [] /\ (bvlSem_v_to_list
  (bvlSem_Boolv T) = NONE /\ Rabort Rtype_error = err \/ (?(xs:bvlSem_v
  list). bvlSem_v_to_list (bvlSem_Boolv T) = SOME xs /\ bvlSem_v_to_list x2 =
  NONE /\ Rabort Rtype_error = err)) \/ (?(v390:bvlSem_v) (v391:bvlSem_v
  list). v387 = CONS v390 v391 /\ Rabort Rtype_error = err)))) \/
  (?(v131:const). v62 = clos_Constant v131 /\ Rabort Rtype_error = err) \/
  v62 = clos_Equal /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(x2':bvlSem_v) (v399:bvlSem_v list). vs1 = CONS x2' v399 /\ (v399 = []
  /\ bvlSem_do_eq (bvlSem_state_refs s) (bvlSem_Boolv T) x2' = Eq_type_error
  /\ Rabort Rtype_error = err \/ (?(v402:bvlSem_v) (v403:bvlSem_v list). v399
  = CONS v402 v403 /\ Rabort Rtype_error = err)))) \/ (?(v132:const_part).
  v62 = clos_EqualConst v132 /\ (vs1 = [] /\ ((?(v6:num) (v232:num list).
  v132 = clos_Con v6 v232 /\ Rabort Rtype_error = err) \/ (?(i:int). v132 =
  clos_Int i /\ ((?(v87:64 word). bvlSem_Boolv T = bvlSem_Word64 v87
  /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v list).
  bvlSem_Boolv T = bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/
  (?(v11:num). bvlSem_Boolv T = bvlSem_CodePtr v11 /\ Rabort Rtype_error =
  err) \/ (?(v122:bool) (v134:num). bvlSem_Boolv T = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err))) \/ (?(i5:mlstring). v132 = clos_Str i5
  /\ ((?(v8:int). bvlSem_Boolv T = bvlSem_Number v8 /\ Rabort Rtype_error =
  err) \/ (?(v92:64 word). bvlSem_Boolv T = bvlSem_Word64 v92 /\ Rabort
  Rtype_error = err) \/ (?(v105:num) (v111:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block v105 v111 /\ Rabort Rtype_error = err) \/ (?(v144:num).
  bvlSem_Boolv T = bvlSem_CodePtr v144 /\ Rabort Rtype_error = err) \/
  (?(v223:bool) (p:num). bvlSem_Boolv T = bvlSem_RefPtr v223 p /\ (FLOOKUP
  (bvlSem_state_refs s) p = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) p = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(l:(8 word) list). v1 = bvlSem_ByteArray F l /\ Rabort
  Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))))))
  \/ (?(i7:64 word). v132 = clos_W64 i7 /\ ((?(v7:int). bvlSem_Boolv T =
  bvlSem_Number v7 /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v
  list). bvlSem_Boolv T = bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/
  (?(v11:num). bvlSem_Boolv T = bvlSem_CodePtr v11 /\ Rabort Rtype_error =
  err) \/ (?(v122:bool) (v134:num). bvlSem_Boolv T = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err)))) \/ (?(v410:bvlSem_v) (v411:bvlSem_v list).
  vs1 = CONS v410 v411 /\ Rabort Rtype_error = err))) \/ (?(parts':const_part
  list). v62 = clos_Build parts' /\ Rabort Rtype_error = err))) \/
  (?(v63:glob_op). op = clos_GlobOp v63 /\ (vs1 = [] /\ ((?(v430:num). v63 =
  clos_Global v430 /\ ((?(i:int). bvlSem_Boolv T = bvlSem_Number i /\ (i < &0
  /\ Rabort Rtype_error = err \/ ~(i < &0) /\ (get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = NONE /\ Rabort Rtype_error =
  err \/ get_global (num_of_int i + num_added_globals) (bvlSem_state_globals
  s) = SOME NONE /\ Rabort Rtype_error = err))) \/ (?(v440:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v440 /\ Rabort Rtype_error = err) \/
  (?(v441:num) (v442:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v441 v442
  /\ Rabort Rtype_error = err) \/ (?(v443:num). bvlSem_Boolv T =
  bvlSem_CodePtr v443 /\ Rabort Rtype_error = err) \/ (?(v444:bool)
  (v445:num). bvlSem_Boolv T = bvlSem_RefPtr v444 v445 /\ Rabort Rtype_error
  = err))) \/ (?(n':num). v63 = clos_SetGlobal n' /\ get_global n'
  (bvlSem_state_globals s) = NONE /\ Rabort Rtype_error = err) \/ v63 =
  clos_AllocGlobal /\ ((?(i':int). bvlSem_Boolv T = bvlSem_Number i' /\ i' <
  &0 /\ Rabort Rtype_error = err) \/ (?(v454:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v454 /\ Rabort Rtype_error = err) \/ (?(v455:num)
  (v456:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v455 v456 /\ Rabort
  Rtype_error = err) \/ (?(v457:num). bvlSem_Boolv T = bvlSem_CodePtr v457
  /\ Rabort Rtype_error = err) \/ (?(v458:bool) (v459:num). bvlSem_Boolv T =
  bvlSem_RefPtr v458 v459 /\ Rabort Rtype_error = err)) \/ v63 =
  clos_GlobalsPtr /\ Rabort Rtype_error = err \/ v63 = clos_SetGlobalsPtr
  /\ Rabort Rtype_error = err) \/ (?(v426:bvlSem_v) (v427:bvlSem_v list). vs1
  = CONS v426 v427 /\ Rabort Rtype_error = err))) \/ (?(v64:clos_mem_op). op
  = clos_MemOp v64 /\ (v64 = clos_Update /\ ((?(v485:int). bvlSem_Boolv T =
  bvlSem_Number v485 /\ Rabort Rtype_error = err) \/ (?(v486:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v486 /\ Rabort Rtype_error = err) \/
  (?(v487:num) (v488:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v487 v488
  /\ Rabort Rtype_error = err) \/ (?(v489:num). bvlSem_Boolv T =
  bvlSem_CodePtr v489 /\ Rabort Rtype_error = err) \/ (?(v490:bool)
  (ptr5:num). bvlSem_Boolv T = bvlSem_RefPtr v490 ptr5 /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v494:bvlSem_v) (v495:bvlSem_v list). vs1 = CONS
  v494 v495 /\ (v495 = [] /\ Rabort Rtype_error = err \/ (?(x:bvlSem_v)
  (v499:bvlSem_v list). v495 = CONS x v499 /\ ((?(i6:int). v494 =
  bvlSem_Number i6 /\ (v499 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr5 =
  NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr5 = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i6) \/ ~(i6 < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v516:bvlSem_v)
  (v517:bvlSem_v list). v499 = CONS v516 v517 /\ Rabort Rtype_error = err)))
  \/ (?(v508:64 word). v494 = bvlSem_Word64 v508 /\ Rabort Rtype_error = err)
  \/ (?(v509:num) (v510:bvlSem_v list). v494 = bvlSem_Block v509 v510
  /\ Rabort Rtype_error = err) \/ (?(v511:num). v494 = bvlSem_CodePtr v511
  /\ Rabort Rtype_error = err) \/ (?(v512:bool) (v513:num). v494 =
  bvlSem_RefPtr v512 v513 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_El /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v524:bvlSem_v)
  (v525:bvlSem_v list). vs1 = CONS v524 v525 /\ ((?(i'':int). v524 =
  bvlSem_Number i'' /\ (v525 = [] /\ ((?(v551:int). bvlSem_Boolv T =
  bvlSem_Number v551 /\ Rabort Rtype_error = err) \/ (?(v552:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v552 /\ Rabort Rtype_error = err) \/
  (?(tag'':num) (xs'':bvlSem_v list). bvlSem_Boolv T = bvlSem_Block tag''
  xs'' /\ (~(&0 <= i'') \/ ~(num_of_int i'' < LENGTH xs'')) /\ Rabort
  Rtype_error = err) \/ (?(v555:num). bvlSem_Boolv T = bvlSem_CodePtr v555
  /\ Rabort Rtype_error = err) \/ (?(v556:bool) (ptr:num). bvlSem_Boolv T =
  bvlSem_RefPtr v556 ptr /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i'') \/ ~(i'' < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v542:bvlSem_v)
  (v543:bvlSem_v list). v525 = CONS v542 v543 /\ Rabort Rtype_error = err)))
  \/ (?(v534:64 word). v524 = bvlSem_Word64 v534 /\ Rabort Rtype_error = err)
  \/ (?(v535:num) (v536:bvlSem_v list). v524 = bvlSem_Block v535 v536
  /\ Rabort Rtype_error = err) \/ (?(v537:num). v524 = bvlSem_CodePtr v537
  /\ Rabort Rtype_error = err) \/ (?(v538:bool) (v539:num). v524 =
  bvlSem_RefPtr v538 v539 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_Length /\ ((?(v569:int). bvlSem_Boolv T = bvlSem_Number v569 /\ Rabort
  Rtype_error = err) \/ (?(v570:64 word). bvlSem_Boolv T = bvlSem_Word64 v570
  /\ Rabort Rtype_error = err) \/ (?(v571:num) (v572:bvlSem_v list).
  bvlSem_Boolv T = bvlSem_Block v571 v572 /\ Rabort Rtype_error = err) \/
  (?(v573:num). bvlSem_Boolv T = bvlSem_CodePtr v573 /\ Rabort Rtype_error =
  err) \/ (?(v574:bool) (ptr'':num). bvlSem_Boolv T = bvlSem_RefPtr v574
  ptr'' /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr'' = NONE /\ Rabort
  Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs
  s) ptr'' = SOME v1 /\ ((?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v578:bvlSem_v)
  (v579:bvlSem_v list). vs1 = CONS v578 v579 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByte /\ ((?(v591:int). bvlSem_Boolv T = bvlSem_Number
  v591 /\ Rabort Rtype_error = err) \/ (?(v592:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v592 /\ Rabort Rtype_error = err) \/ (?(v593:num)
  (v594:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v593 v594 /\ Rabort
  Rtype_error = err) \/ (?(v595:num). bvlSem_Boolv T = bvlSem_CodePtr v595
  /\ Rabort Rtype_error = err) \/ (?(v596:bool) (ptr4:num). bvlSem_Boolv T =
  bvlSem_RefPtr v596 ptr4 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr4
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v600:bvlSem_v) (v601:bvlSem_v list).
  vs1 = CONS v600 v601 /\ Rabort Rtype_error = err)))) \/ (?(v467:bool). v64
  = clos_RefByte v467 /\ (v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v608:bvlSem_v) (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int).
  v608 = bvlSem_Number b /\ ((?(i4:int). bvlSem_Boolv T = bvlSem_Number i4
  /\ (v609 = [] /\ Rabort Rtype_error = err \/ (?(v640:bvlSem_v)
  (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort Rtype_error = err)))
  \/ (?(v632:64 word). bvlSem_Boolv T = bvlSem_Word64 v632 /\ Rabort
  Rtype_error = err) \/ (?(v633:num) (v634:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block v633 v634 /\ Rabort Rtype_error = err) \/ (?(v635:num).
  bvlSem_Boolv T = bvlSem_CodePtr v635 /\ Rabort Rtype_error = err) \/
  (?(v636:bool) (v637:num). bvlSem_Boolv T = bvlSem_RefPtr v636 v637
  /\ Rabort Rtype_error = err))) \/ (?(v618:64 word). v608 = bvlSem_Word64
  v618 /\ Rabort Rtype_error = err) \/ (?(v619:num) (v620:bvlSem_v list).
  v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error = err) \/ (?(v621:num).
  v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error = err) \/ (?(v622:bool)
  (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort Rtype_error = err))))
  \/ ~v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v608:bvlSem_v)
  (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int). v608 =
  bvlSem_Number b /\ ((?(i4:int). bvlSem_Boolv T = bvlSem_Number i4
  /\ ((?(w:8 word). (&0 <= i4 /\ b = &(w2n w)) /\ (?(v640:bvlSem_v)
  (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort Rtype_error = err))
  \/ (!(w:8 word). ~(&0 <= i4) \/ ~(b = &(w2n w))) /\ (v609 = [] /\ Rabort
  Rtype_error = err \/ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 = CONS
  v640 v641 /\ Rabort Rtype_error = err)))) \/ (?(v632:64 word). bvlSem_Boolv
  T = bvlSem_Word64 v632 /\ Rabort Rtype_error = err) \/ (?(v633:num)
  (v634:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v633 v634 /\ Rabort
  Rtype_error = err) \/ (?(v635:num). bvlSem_Boolv T = bvlSem_CodePtr v635
  /\ Rabort Rtype_error = err) \/ (?(v636:bool) (v637:num). bvlSem_Boolv T =
  bvlSem_RefPtr v636 v637 /\ Rabort Rtype_error = err))) \/ (?(v618:64 word).
  v608 = bvlSem_Word64 v618 /\ Rabort Rtype_error = err) \/ (?(v619:num)
  (v620:bvlSem_v list). v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error =
  err) \/ (?(v621:num). v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error =
  err) \/ (?(v622:bool) (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort
  Rtype_error = err)))))) \/ v64 = clos_RefArray /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v':bvlSem_v) (v649:bvlSem_v list). vs1 = CONS v'
  v649 /\ ((?(i3:int). bvlSem_Boolv T = bvlSem_Number i3 /\ (&0 <= i3
  /\ (?(v666:bvlSem_v) (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort
  Rtype_error = err) \/ ~(&0 <= i3) /\ (v649 = [] /\ Rabort Rtype_error = err
  \/ (?(v666:bvlSem_v) (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort
  Rtype_error = err)))) \/ (?(v658:64 word). bvlSem_Boolv T = bvlSem_Word64
  v658 /\ Rabort Rtype_error = err) \/ (?(v659:num) (v660:bvlSem_v list).
  bvlSem_Boolv T = bvlSem_Block v659 v660 /\ Rabort Rtype_error = err) \/
  (?(v661:num). bvlSem_Boolv T = bvlSem_CodePtr v661 /\ Rabort Rtype_error =
  err) \/ (?(v662:bool) (v663:num). bvlSem_Boolv T = bvlSem_RefPtr v662 v663
  /\ Rabort Rtype_error = err)))) \/ v64 = clos_DerefByte /\ ((?(v679:int).
  bvlSem_Boolv T = bvlSem_Number v679 /\ Rabort Rtype_error = err) \/
  (?(v680:64 word). bvlSem_Boolv T = bvlSem_Word64 v680 /\ Rabort Rtype_error
  = err) \/ (?(v681:num) (v682:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block
  v681 v682 /\ Rabort Rtype_error = err) \/ (?(v683:num). bvlSem_Boolv T =
  bvlSem_CodePtr v683 /\ Rabort Rtype_error = err) \/ (?(v684:bool)
  (ptr3:num). bvlSem_Boolv T = bvlSem_RefPtr v684 ptr3 /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v688:bvlSem_v) (v689:bvlSem_v list). vs1 = CONS
  v688 v689 /\ ((?(i2:int). v688 = bvlSem_Number i2 /\ (v689 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr3 = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr3 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ (~(&0 <= i2) \/ ~(i2 < &(LENGTH ws))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v706:bvlSem_v)
  (v707:bvlSem_v list). v689 = CONS v706 v707 /\ Rabort Rtype_error = err)))
  \/ (?(v698:64 word). v688 = bvlSem_Word64 v698 /\ Rabort Rtype_error = err)
  \/ (?(v699:num) (v700:bvlSem_v list). v688 = bvlSem_Block v699 v700
  /\ Rabort Rtype_error = err) \/ (?(v701:num). v688 = bvlSem_CodePtr v701
  /\ Rabort Rtype_error = err) \/ (?(v702:bool) (v703:num). v688 =
  bvlSem_RefPtr v702 v703 /\ Rabort Rtype_error = err)))))) \/ v64 =
  clos_UpdateByte /\ ((?(v719:int). bvlSem_Boolv T = bvlSem_Number v719
  /\ Rabort Rtype_error = err) \/ (?(v720:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v720 /\ Rabort Rtype_error = err) \/ (?(v721:num)
  (v722:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v721 v722 /\ Rabort
  Rtype_error = err) \/ (?(v723:num). bvlSem_Boolv T = bvlSem_CodePtr v723
  /\ Rabort Rtype_error = err) \/ (?(v724:bool) (ptr2:num). bvlSem_Boolv T =
  bvlSem_RefPtr v724 ptr2 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v728:bvlSem_v) (v729:bvlSem_v list). vs1 = CONS v728 v729 /\ (v729 = []
  /\ Rabort Rtype_error = err \/ (?(v732:bvlSem_v) (v733:bvlSem_v list). v729
  = CONS v732 v733 /\ ((?(b':int). v732 = bvlSem_Number b' /\ ((?(i1:int).
  v728 = bvlSem_Number i1 /\ (v733 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr2 = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr2 = SOME v1 /\ ((?(v12:bvlSem_v list). v1
  = bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(f:bool) (bs:(8
  word) list). v1 = bvlSem_ByteArray f bs /\ (!(w:8 word). ~(&0 <= i1) \/
  ~(i1 < &(LENGTH bs)) \/ ~(b' = &(w2n w))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v764:bvlSem_v)
  (v765:bvlSem_v list). v733 = CONS v764 v765 /\ Rabort Rtype_error = err)))
  \/ (?(v756:64 word). v728 = bvlSem_Word64 v756 /\ Rabort Rtype_error = err)
  \/ (?(v757:num) (v758:bvlSem_v list). v728 = bvlSem_Block v757 v758
  /\ Rabort Rtype_error = err) \/ (?(v759:num). v728 = bvlSem_CodePtr v759
  /\ Rabort Rtype_error = err) \/ (?(v760:bool) (v761:num). v728 =
  bvlSem_RefPtr v760 v761 /\ Rabort Rtype_error = err))) \/ (?(v742:64 word).
  v732 = bvlSem_Word64 v742 /\ Rabort Rtype_error = err) \/ (?(v743:num)
  (v744:bvlSem_v list). v732 = bvlSem_Block v743 v744 /\ Rabort Rtype_error =
  err) \/ (?(v745:num). v732 = bvlSem_CodePtr v745 /\ Rabort Rtype_error =
  err) \/ (?(v746:bool) (v747:num). v732 = bvlSem_RefPtr v746 v747 /\ Rabort
  Rtype_error = err)))))))) \/ v64 = clos_ConcatByteVec /\ (vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list
  (bvlSem_Boolv T) = SOME (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP
  (bvlSem_state_refs s)) ps = MAP (SOME o bvlSem_ByteArray T) wss) = NONE
  /\ Rabort Rtype_error = err \/ (?(v772:bvlSem_v) (v773:bvlSem_v list). vs1
  = CONS v772 v773 /\ Rabort Rtype_error = err)) \/ (?(v468:bool). v64 =
  clos_CopyByte v468 /\ (v468 /\ ((?(v785:int). bvlSem_Boolv T =
  bvlSem_Number v785 /\ Rabort Rtype_error = err) \/ (?(v786:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v787 v788
  /\ Rabort Rtype_error = err) \/ (?(v789:num). bvlSem_Boolv T =
  bvlSem_CodePtr v789 /\ Rabort Rtype_error = err) \/ (?(v790:bool)
  (src:num). bvlSem_Boolv T = bvlSem_RefPtr v790 src /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v794:bvlSem_v) (v795:bvlSem_v list). vs1 = CONS
  v794 v795 /\ (v795 = [] /\ Rabort Rtype_error = err \/ (?(v798:bvlSem_v)
  (v799:bvlSem_v list). v795 = CONS v798 v799 /\ (v799 = []
  /\ ((?(len'':int). v798 = bvlSem_Number len'' /\ ((?(srcoff':int). v794 =
  bvlSem_Number srcoff' /\ (FLOOKUP (bvlSem_state_refs s) src = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) src = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v133:bool) (ws:(8
  word) list). v1 = bvlSem_ByteArray v133 ws /\ copy_array (ws,srcoff') len''
  NONE = NONE /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err))))) \/ (?(v826:64 word). v794 = bvlSem_Word64
  v826 /\ Rabort Rtype_error = err) \/ (?(v827:num) (v828:bvlSem_v list).
  v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error = err) \/ (?(v829:num).
  v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error = err) \/ (?(v830:bool)
  (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort Rtype_error = err)))
  \/ (?(v812:64 word). v798 = bvlSem_Word64 v812 /\ Rabort Rtype_error = err)
  \/ (?(v813:num) (v814:bvlSem_v list). v798 = bvlSem_Block v813 v814
  /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 = bvlSem_CodePtr v815
  /\ Rabort Rtype_error = err) \/ (?(v816:bool) (v817:num). v798 =
  bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/ (?(v802:bvlSem_v)
  (v803:bvlSem_v list). v799 = CONS v802 v803 /\ ((?(v839:int). v802 =
  bvlSem_Number v839 /\ Rabort Rtype_error = err) \/ (?(v840:64 word). v802 =
  bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/ (?(v841:num)
  (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort Rtype_error =
  err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort Rtype_error =
  err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844 dst /\ (v803 =
  [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v) (v849:bvlSem_v list).
  v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 = bvlSem_Number dstoff
  /\ ((?(len':int). v798 = bvlSem_Number len' /\ ((?(srcoff:int). v794 =
  bvlSem_Number srcoff /\ (v849 = [] /\ Rabort Rtype_error = err \/
  (?(v894:bvlSem_v) (v895:bvlSem_v list). v849 = CONS v894 v895 /\ Rabort
  Rtype_error = err))) \/ (?(v886:64 word). v794 = bvlSem_Word64 v886
  /\ Rabort Rtype_error = err) \/ (?(v887:num) (v888:bvlSem_v list). v794 =
  bvlSem_Block v887 v888 /\ Rabort Rtype_error = err) \/ (?(v889:num). v794 =
  bvlSem_CodePtr v889 /\ Rabort Rtype_error = err) \/ (?(v890:bool)
  (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort Rtype_error = err)))
  \/ (?(v872:64 word). v798 = bvlSem_Word64 v872 /\ Rabort Rtype_error = err)
  \/ (?(v873:num) (v874:bvlSem_v list). v798 = bvlSem_Block v873 v874
  /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 = bvlSem_CodePtr v875
  /\ Rabort Rtype_error = err) \/ (?(v876:bool) (v877:num). v798 =
  bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err))) \/ (?(v858:64 word).
  v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err) \/ (?(v859:num)
  (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860 /\ Rabort Rtype_error =
  err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861 /\ Rabort Rtype_error =
  err) \/ (?(v862:bool) (v863:num). v848 = bvlSem_RefPtr v862 v863 /\ Rabort
  Rtype_error = err)))))))))))))) \/ ~v468 /\ ((?(v785:int). bvlSem_Boolv T =
  bvlSem_Number v785 /\ Rabort Rtype_error = err) \/ (?(v786:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v787 v788
  /\ Rabort Rtype_error = err) \/ (?(v789:num). bvlSem_Boolv T =
  bvlSem_CodePtr v789 /\ Rabort Rtype_error = err) \/ (?(v790:bool)
  (src:num). bvlSem_Boolv T = bvlSem_RefPtr v790 src /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v794:bvlSem_v) (v795:bvlSem_v list). vs1 = CONS
  v794 v795 /\ (v795 = [] /\ Rabort Rtype_error = err \/ (?(v798:bvlSem_v)
  (v799:bvlSem_v list). v795 = CONS v798 v799 /\ (v799 = []
  /\ ((?(len'':int). v798 = bvlSem_Number len'' /\ ((?(srcoff':int). v794 =
  bvlSem_Number srcoff' /\ Rabort Rtype_error = err) \/ (?(v826:64 word).
  v794 = bvlSem_Word64 v826 /\ Rabort Rtype_error = err) \/ (?(v827:num)
  (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error =
  err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error =
  err) \/ (?(v830:bool) (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort
  Rtype_error = err))) \/ (?(v812:64 word). v798 = bvlSem_Word64 v812
  /\ Rabort Rtype_error = err) \/ (?(v813:num) (v814:bvlSem_v list). v798 =
  bvlSem_Block v813 v814 /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 =
  bvlSem_CodePtr v815 /\ Rabort Rtype_error = err) \/ (?(v816:bool)
  (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/
  (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS v802 v803
  /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error = err) \/
  (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/
  (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort
  Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort
  Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844
  dst /\ (v803 = [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v)
  (v849:bvlSem_v list). v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 =
  bvlSem_Number dstoff /\ ((?(len':int). v798 = bvlSem_Number len'
  /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ copy_array (ws,srcoff) len'
  (SOME (ds,dstoff)) = NONE /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v894:bvlSem_v) (v895:bvlSem_v list).
  v849 = CONS v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word).
  v794 = bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))))) \/ v64
  = clos_FromListByte /\ (vs1 = [] /\ some (\(ns:num list). bvlSem_v_to_list
  (bvlSem_Boolv T) = SOME (MAP (bvlSem_Number o int_of_num) ns) /\ ALL
  (\(n:num). n < 256) ns) = NONE /\ Rabort Rtype_error = err \/
  (?(v902:bvlSem_v) (v903:bvlSem_v list). vs1 = CONS v902 v903 /\ Rabort
  Rtype_error = err)) \/ v64 = clos_ToListByte /\ ((?(v915:int). bvlSem_Boolv
  T = bvlSem_Number v915 /\ Rabort Rtype_error = err) \/ (?(v916:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v916 /\ Rabort Rtype_error = err) \/
  (?(v917:num) (v918:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v917 v918
  /\ Rabort Rtype_error = err) \/ (?(v919:num). bvlSem_Boolv T =
  bvlSem_CodePtr v919 /\ Rabort Rtype_error = err) \/ (?(v920:bool)
  (ptr1:num). bvlSem_Boolv T = bvlSem_RefPtr v920 ptr1 /\ (vs1 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr1 = NONE /\ Rabort Rtype_error = err
  \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr1 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v924:bvlSem_v)
  (v925:bvlSem_v list). vs1 = CONS v924 v925 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByteVec /\ Rabort Rtype_error = err \/ v64 =
  clos_DerefByteVec /\ Rabort Rtype_error = err \/ (?(b'':bool) (cmp:opb).
  v64 = clos_StringCmp b'' cmp /\ ((?(v937:int). bvlSem_Boolv T =
  bvlSem_Number v937 /\ Rabort Rtype_error = err) \/ (?(v938:64 word).
  bvlSem_Boolv T = bvlSem_Word64 v938 /\ Rabort Rtype_error = err) \/
  (?(v939:num) (v940:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v939 v940
  /\ Rabort Rtype_error = err) \/ (?(v941:num). bvlSem_Boolv T =
  bvlSem_CodePtr v941 /\ Rabort Rtype_error = err) \/ (?(v942:bool) (s1:num).
  bvlSem_Boolv T = bvlSem_RefPtr v942 s1 /\ (vs1 = [] /\ Rabort Rtype_error =
  err \/ (?(v946:bvlSem_v) (v947:bvlSem_v list). vs1 = CONS v946 v947
  /\ ((?(v955:int). v946 = bvlSem_Number v955 /\ Rabort Rtype_error = err) \/
  (?(v956:64 word). v946 = bvlSem_Word64 v956 /\ Rabort Rtype_error = err) \/
  (?(v957:num) (v958:bvlSem_v list). v946 = bvlSem_Block v957 v958 /\ Rabort
  Rtype_error = err) \/ (?(v959:num). v946 = bvlSem_CodePtr v959 /\ Rabort
  Rtype_error = err) \/ (?(v960:bool) (s2:num). v946 = bvlSem_RefPtr v960 s2
  /\ (v947 = [] /\ (FLOOKUP (bvlSem_state_refs s) s1 = NONE /\ Rabort
  Rtype_error = err \/ (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs
  s) s1 = SOME v5 /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162
  /\ Rabort Rtype_error = err) \/ (?(v175:bool) (ws1:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws1 /\ (FLOOKUP (bvlSem_state_refs s) s2 = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) s2 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode)
  (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err)
  \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v
  list). v271 = bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error =
  err))))) \/ (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192
  v201 /\ Rabort Rtype_error = err) \/ (?(v214:num) (v223:bool)
  (v231:bvlSem_v list) (v241:bvlSem_v) (v252:bvlSem_v list). v5 =
  bvlSem_MutBlock v214 v223 v231 v241 v252 /\ Rabort Rtype_error = err)))) \/
  (?(v964:bvlSem_v) (v965:bvlSem_v list). v947 = CONS v964 v965 /\ Rabort
  Rtype_error = err))))))))) \/ v64 = clos_XorByte /\ ((?(v977:int).
  bvlSem_Boolv T = bvlSem_Number v977 /\ Rabort Rtype_error = err) \/
  (?(v978:64 word). bvlSem_Boolv T = bvlSem_Word64 v978 /\ Rabort Rtype_error
  = err) \/ (?(v979:num) (v980:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block
  v979 v980 /\ Rabort Rtype_error = err) \/ (?(v981:num). bvlSem_Boolv T =
  bvlSem_CodePtr v981 /\ Rabort Rtype_error = err) \/ (?(v982:bool)
  (dst':num). bvlSem_Boolv T = bvlSem_RefPtr v982 dst' /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v986:bvlSem_v) (v987:bvlSem_v list). vs1 = CONS
  v986 v987 /\ ((?(v995:int). v986 = bvlSem_Number v995 /\ Rabort Rtype_error
  = err) \/ (?(v996:64 word). v986 = bvlSem_Word64 v996 /\ Rabort Rtype_error
  = err) \/ (?(v997:num) (v998:bvlSem_v list). v986 = bvlSem_Block v997 v998
  /\ Rabort Rtype_error = err) \/ (?(v999:num). v986 = bvlSem_CodePtr v999
  /\ Rabort Rtype_error = err) \/ (?(v1000:bool) (src':num). v986 =
  bvlSem_RefPtr v1000 src' /\ (v987 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  src' = NONE /\ Rabort Rtype_error = err \/ (?(v5:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) src' = SOME v5 /\ ((?(v162:bvlSem_v list). v5
  = bvlSem_ValueArray v162 /\ Rabort Rtype_error = err) \/ (?(v175:bool)
  (ws:(8 word) list). v5 = bvlSem_ByteArray v175 ws /\ (FLOOKUP
  (bvlSem_state_refs s) dst' = NONE /\ Rabort Rtype_error = err \/
  (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) dst' = SOME
  v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(fl:bool) (ds:(8 word) list). v271 =
  bvlSem_ByteArray fl ds /\ xor_bytes ws ds = NONE /\ Rabort Rtype_error =
  err) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v1004:bvlSem_v) (v1005:bvlSem_v
  list). v987 = CONS v1004 v1005 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_BoundsCheckArray /\ ((?(v121:int). bvlSem_Boolv T = bvlSem_Number v121
  /\ Rabort Rtype_error = err) \/ (?(v222:64 word). bvlSem_Boolv T =
  bvlSem_Word64 v222 /\ Rabort Rtype_error = err) \/ (?(v23:num)
  (v24:bvlSem_v list). bvlSem_Boolv T = bvlSem_Block v23 v24 /\ Rabort
  Rtype_error = err) \/ (?(v25:num). bvlSem_Boolv T = bvlSem_CodePtr v25
  /\ Rabort Rtype_error = err) \/ (?(v261:bool) (ptr:num). bvlSem_Boolv T =
  bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30 v31 /\ ((?(i:int). v30
  = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(v133:bool) (v143:(8 word) list).
  v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v) (v49:bvlSem_v
  list). v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/ (?(v40:64
  word). v30 = bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/ (?(v41:num)
  (v42:bvlSem_v list). v30 = bvlSem_Block v41 v42 /\ Rabort Rtype_error =
  err) \/ (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort Rtype_error = err)
  \/ (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45 /\ Rabort
  Rtype_error = err)))))) \/ (?(v471:bool). v64 = clos_BoundsCheckByte v471
  /\ ((?(v142:int). bvlSem_Boolv T = bvlSem_Number v142 /\ Rabort Rtype_error
  = err) \/ (?(v222:64 word). bvlSem_Boolv T = bvlSem_Word64 v222 /\ Rabort
  Rtype_error = err) \/ (?(v23:num) (v24:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block v23 v24 /\ Rabort Rtype_error = err) \/ (?(v25:num).
  bvlSem_Boolv T = bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/
  (?(v261:bool) (ptr:num). bvlSem_Boolv T = bvlSem_RefPtr v261 ptr /\ (vs1 =
  [] /\ Rabort Rtype_error = err \/ (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1
  = CONS v30 v31 /\ ((?(i:int). v30 = bvlSem_Number i /\ (v31 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v)
  (v49:bvlSem_v list). v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/
  (?(v40:64 word). v30 = bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/
  (?(v41:num) (v42:bvlSem_v list). v30 = bvlSem_Block v41 v42 /\ Rabort
  Rtype_error = err) \/ (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort
  Rtype_error = err) \/ (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45
  /\ Rabort Rtype_error = err))))))) \/ (?(v472:num) (v473:num). v64 =
  clos_MutCons v472 v473 /\ Rabort Rtype_error = err) \/ v64 =
  clos_UpdateCons /\ Rabort Rtype_error = err \/ v64 = clos_FinaliseCons
  /\ Rabort Rtype_error = err \/ v64 = clos_ConfigGC /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v1012:bvlSem_v) (v1013:bvlSem_v list). vs1 = CONS
  v1012 v1013 /\ ((?(v1021:int). v1012 = bvlSem_Number v1021
  /\ ((?(v1035:int) (v1044:bvlSem_v) (v1045:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Number v1035 /\ v1013 = CONS v1044 v1045 /\ Rabort Rtype_error =
  err) \/ (?(v1036:64 word). bvlSem_Boolv T = bvlSem_Word64 v1036 /\ Rabort
  Rtype_error = err) \/ (?(v1037:num) (v1038:bvlSem_v list). bvlSem_Boolv T =
  bvlSem_Block v1037 v1038 /\ Rabort Rtype_error = err) \/ (?(v1039:num).
  bvlSem_Boolv T = bvlSem_CodePtr v1039 /\ Rabort Rtype_error = err) \/
  (?(v1040:bool) (v1041:num). bvlSem_Boolv T = bvlSem_RefPtr v1040 v1041
  /\ Rabort Rtype_error = err))) \/ (?(v1022:64 word). v1012 = bvlSem_Word64
  v1022 /\ Rabort Rtype_error = err) \/ (?(v1023:num) (v1024:bvlSem_v list).
  v1012 = bvlSem_Block v1023 v1024 /\ Rabort Rtype_error = err) \/
  (?(v1025:num). v1012 = bvlSem_CodePtr v1025 /\ Rabort Rtype_error = err) \/
  (?(v1026:bool) (v1027:num). v1012 = bvlSem_RefPtr v1026 v1027 /\ Rabort
  Rtype_error = err)))))) \/ op = clos_Install /\ bvlSem_do_install (CONS
  (bvlSem_Boolv T) vs1) s = Rerr err \/ (?(v65:ast_thunk_op). op =
  clos_ThunkOp v65 /\ (match v65 with AllocThunk m -> (if
  bvlSem_bad_thunk_update m (bvlSem_Boolv T) (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m (bvlSem_Boolv T)))) s)
  | (CONS v26 v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match
  vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v' v31) -> (match
  bvlSem_Boolv T with bvlSem_Number v39 -> Rerr (Rabort Rtype_error) |
  bvlSem_Word64 v40 -> Rerr (Rabort Rtype_error) | bvlSem_Block v41 v42 ->
  Rerr (Rabort Rtype_error) | bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error)
  | bvlSem_RefPtr v44 y1 -> COND v44 (\(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if
  bvlSem_bad_thunk_update m' v' (bvlSem_state_refs s) then \(ptr:num). (match
  v31 with [] -> Rerr (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort
  Rtype_error)) else \(ptr:num). (match v31 with [] -> (match FLOOKUP
  (bvlSem_state_refs s) ptr with NONE -> Rerr (Rabort Rtype_error) | SOME v2
  -> (match v2 with bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) |
  bvlSem_ByteArray v14 v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16
  v17 -> (match v16 with Evaluated -> Rerr (Rabort Rtype_error) |
  NotEvaluated -> Rval (bvlSem_Unit,bvlSem_state_refs_fupd (K
  (bvlSem_state_refs s |+ (ptr,bvlSem_Thunk m' v'))) s)) | bvlSem_MutBlock
  v18 v19 v20 v21 v22 -> Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr
  (Rabort Rtype_error))) y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) =
  Rerr err)) /\ (v = bvlSem_Boolv T \/ (?(n5:num). op = clos_Label n5
  /\ Rabort Rtype_error = err) \/ (?(n4:mlstring). op = clos_FFI n4
  /\ ((?(v81:int). v = bvlSem_Number v81 /\ Rabort Rtype_error = err) \/
  (?(v82:64 word). v = bvlSem_Word64 v82 /\ Rabort Rtype_error = err) \/
  (?(v83:num) (v84:bvlSem_v list). v = bvlSem_Block v83 v84 /\ Rabort
  Rtype_error = err) \/ (?(v85:num). v = bvlSem_CodePtr v85 /\ Rabort
  Rtype_error = err) \/ (?(v86:bool) (cptr:num). v = bvlSem_RefPtr v86 cptr
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v90:bvlSem_v) (v91:bvlSem_v
  list). vs1 = CONS v90 v91 /\ ((?(v99:int). v90 = bvlSem_Number v99
  /\ Rabort Rtype_error = err) \/ (?(v100:64 word). v90 = bvlSem_Word64 v100
  /\ Rabort Rtype_error = err) \/ (?(v101:num) (v102:bvlSem_v list). v90 =
  bvlSem_Block v101 v102 /\ Rabort Rtype_error = err) \/ (?(v103:num). v90 =
  bvlSem_CodePtr v103 /\ Rabort Rtype_error = err) \/ (?(v104:bool)
  (ptr6:num). v90 = bvlSem_RefPtr v104 ptr6 /\ (v91 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) cptr = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) cptr = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (l:(8 word) list). v5 =
  bvlSem_ByteArray v175 l /\ (~v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 =
  NONE /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr6 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v393:bool) (l3:(8
  word) list). v271 = bvlSem_ByteArray v393 l3 /\ (~v393 \/ Rabort
  Rtype_error = err) /\ (v393 \/ (?(outcome:final_event). call_FFI
  (bvlSem_state_ffi s) (ffi_ExtCall n4) l l3 = FFI_final outcome /\ Rabort
  (Rffi_error outcome) = err))) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271
  = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))
  /\ (v175 \/ FLOOKUP (bvlSem_state_refs s) ptr6 = NONE /\ Rabort Rtype_error
  = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr6 =
  SOME v271 /\ ((?(v38:bvlSem_v list). v271 = bvlSem_ValueArray v38 /\ Rabort
  Rtype_error = err) \/ (?(v393:bool) (ws:(8 word) list). v271 =
  bvlSem_ByteArray v393 ws /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v108:bvlSem_v) (v109:bvlSem_v list).
  v91 = CONS v108 v109 /\ Rabort Rtype_error = err))))))))) \/
  (?(intop:clos_int_op). op = clos_IntOp intop /\ bvlSem_do_int_app intop
  (CONS v vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(wordop:clos_word_op). op = clos_WordOp wordop /\ bvlSem_do_word_app
  wordop (CONS v vs1) = NONE /\ Rabort Rtype_error = err) \/
  (?(v62:block_op). op = clos_BlockOp v62 /\ ((?(n'':num). v62 = clos_ElemAt
  n'' /\ (vs1 = [] /\ ((?(v149:int). v = bvlSem_Number v149 /\ Rabort
  Rtype_error = err) \/ (?(v150:64 word). v = bvlSem_Word64 v150 /\ Rabort
  Rtype_error = err) \/ (?(tag5:num) (xs5:bvlSem_v list). v = bvlSem_Block
  tag5 xs5 /\ ~(n'' < LENGTH xs5) /\ Rabort Rtype_error = err) \/
  (?(v153:num). v = bvlSem_CodePtr v153 /\ Rabort Rtype_error = err) \/
  (?(v154:bool) (ptr':num). v = bvlSem_RefPtr v154 ptr' /\ (FLOOKUP
  (bvlSem_state_refs s) ptr' = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr' = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ ~(n'' < LENGTH xs)
  /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v140:bvlSem_v)
  (v141:bvlSem_v list). vs1 = CONS v140 v141 /\ Rabort Rtype_error = err)))
  \/ (?(n3:num) (l':num). v62 = clos_TagLenEq n3 l' /\ ((?(v167:int). v =
  bvlSem_Number v167 /\ Rabort Rtype_error = err) \/ (?(v168:64 word). v =
  bvlSem_Word64 v168 /\ Rabort Rtype_error = err) \/ (?(tag4:num)
  (xs4:bvlSem_v list) (v176:bvlSem_v) (v177:bvlSem_v list). v = bvlSem_Block
  tag4 xs4 /\ vs1 = CONS v176 v177 /\ Rabort Rtype_error = err) \/
  (?(v171:num). v = bvlSem_CodePtr v171 /\ Rabort Rtype_error = err) \/
  (?(v172:bool) (v173:num). v = bvlSem_RefPtr v172 v173 /\ Rabort Rtype_error
  = err))) \/ (?(l2:num). v62 = clos_LenEq l2 /\ ((?(v189:int). v =
  bvlSem_Number v189 /\ Rabort Rtype_error = err) \/ (?(v190:64 word). v =
  bvlSem_Word64 v190 /\ Rabort Rtype_error = err) \/ (?(tag3:num)
  (xs3:bvlSem_v list) (v198:bvlSem_v) (v199:bvlSem_v list). v = bvlSem_Block
  tag3 xs3 /\ vs1 = CONS v198 v199 /\ Rabort Rtype_error = err) \/
  (?(v193:num). v = bvlSem_CodePtr v193 /\ Rabort Rtype_error = err) \/
  (?(v194:bool) (v195:num). v = bvlSem_RefPtr v194 v195 /\ Rabort Rtype_error
  = err))) \/ (?(n2:num). v62 = clos_TagEq n2 /\ ((?(v211:int). v =
  bvlSem_Number v211 /\ Rabort Rtype_error = err) \/ (?(v212:64 word). v =
  bvlSem_Word64 v212 /\ Rabort Rtype_error = err) \/ (?(tag2:num)
  (xs2:bvlSem_v list) (v220:bvlSem_v) (v221:bvlSem_v list). v = bvlSem_Block
  tag2 xs2 /\ vs1 = CONS v220 v221 /\ Rabort Rtype_error = err) \/
  (?(v215:num). v = bvlSem_CodePtr v215 /\ Rabort Rtype_error = err) \/
  (?(v216:bool) (v217:num). v = bvlSem_RefPtr v216 v217 /\ Rabort Rtype_error
  = err))) \/ v62 = clos_LengthBlock /\ ((?(v233:int). v = bvlSem_Number v233
  /\ Rabort Rtype_error = err) \/ (?(v234:64 word). v = bvlSem_Word64 v234
  /\ Rabort Rtype_error = err) \/ (?(tag1:num) (xs1:bvlSem_v list)
  (v242:bvlSem_v) (v243:bvlSem_v list). v = bvlSem_Block tag1 xs1 /\ vs1 =
  CONS v242 v243 /\ Rabort Rtype_error = err) \/ (?(v237:num). v =
  bvlSem_CodePtr v237 /\ Rabort Rtype_error = err) \/ (?(v238:bool)
  (v239:num). v = bvlSem_RefPtr v238 v239 /\ Rabort Rtype_error = err)) \/
  (?(test:ast_test). v62 = clos_BoolTest test /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v28:bvlSem_v) (l1:bvlSem_v list). vs1 = CONS v28 l1
  /\ ((v28 = bvlSem_Boolv T \/ v28 = bvlSem_Boolv F) \/ l1 = [] /\ Rabort
  Rtype_error = err \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 = CONS v254
  v255 /\ Rabort Rtype_error = err)) /\ (~(v28 = bvlSem_Boolv T) /\ ~(v28 =
  bvlSem_Boolv F) \/ (?(v254:bvlSem_v) (v255:bvlSem_v list). l1 = CONS v254
  v255 /\ Rabort Rtype_error = err))))) \/ v62 = clos_BoolNot /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v262:bvlSem_v) (v263:bvlSem_v list). vs1
  = CONS v262 v263 /\ Rabort Rtype_error = err)) \/ v62 =
  clos_BoundsCheckBlock /\ ((?(v112:int). v = bvlSem_Number v112 /\ Rabort
  Rtype_error = err) \/ (?(v123:64 word). v = bvlSem_Word64 v123 /\ Rabort
  Rtype_error = err) \/ (?(tag:num) (ys:bvlSem_v list). v = bvlSem_Block tag
  ys /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v201:bvlSem_v)
  (v213:bvlSem_v list). vs1 = CONS v201 v213 /\ ((?(i:int) (v381:bvlSem_v)
  (v392:bvlSem_v list). v201 = bvlSem_Number i /\ v213 = CONS v381 v392
  /\ Rabort Rtype_error = err) \/ (?(v303:64 word). v201 = bvlSem_Word64 v303
  /\ Rabort Rtype_error = err) \/ (?(v311:num) (v32:bvlSem_v list). v201 =
  bvlSem_Block v311 v32 /\ Rabort Rtype_error = err) \/ (?(v33:num). v201 =
  bvlSem_CodePtr v33 /\ Rabort Rtype_error = err) \/ (?(v34:bool) (v35:num).
  v201 = bvlSem_RefPtr v34 v35 /\ Rabort Rtype_error = err))))) \/
  (?(v152:num). v = bvlSem_CodePtr v152 /\ Rabort Rtype_error = err) \/
  (?(v163:bool) (v174:num). v = bvlSem_RefPtr v163 v174 /\ Rabort Rtype_error
  = err)) \/ (?(tag':num). v62 = clos_ConsExtend tag' /\ ((?(v284:int). v =
  bvlSem_Number v284 /\ Rabort Rtype_error = err) \/ (?(v285:64 word). v =
  bvlSem_Word64 v285 /\ Rabort Rtype_error = err) \/ (?(v286:num)
  (xs':bvlSem_v list). v = bvlSem_Block v286 xs' /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v295:bvlSem_v) (v296:bvlSem_v list). vs1 = CONS
  v295 v296 /\ (v296 = [] /\ Rabort Rtype_error = err \/ (?(v301:bvlSem_v)
  (v302:bvlSem_v list). v296 = CONS v301 v302 /\ (v302 = [] /\ Rabort
  Rtype_error = err \/ (?(v307:bvlSem_v) (xs:bvlSem_v list). v302 = CONS v307
  xs /\ ((?(tot:int). v307 = bvlSem_Number tot /\ ((?(len:int). v301 =
  bvlSem_Number len /\ ((?(lower:int). v295 = bvlSem_Number lower /\ (lower <
  &0 \/ len < &0 \/ lower + len > &(LENGTH xs') \/ tot = &0 \/ ~(tot =
  &(LENGTH xs) + len)) /\ Rabort Rtype_error = err) \/ (?(v366:64 word). v295
  = bvlSem_Word64 v366 /\ Rabort Rtype_error = err) \/ (?(v367:num)
  (v368:bvlSem_v list). v295 = bvlSem_Block v367 v368 /\ Rabort Rtype_error =
  err) \/ (?(v369:num). v295 = bvlSem_CodePtr v369 /\ Rabort Rtype_error =
  err) \/ (?(v370:bool) (v371:num). v295 = bvlSem_RefPtr v370 v371 /\ Rabort
  Rtype_error = err))) \/ (?(v345:64 word). v301 = bvlSem_Word64 v345
  /\ Rabort Rtype_error = err) \/ (?(v346:num) (v347:bvlSem_v list). v301 =
  bvlSem_Block v346 v347 /\ Rabort Rtype_error = err) \/ (?(v348:num). v301 =
  bvlSem_CodePtr v348 /\ Rabort Rtype_error = err) \/ (?(v349:bool)
  (v350:num). v301 = bvlSem_RefPtr v349 v350 /\ Rabort Rtype_error = err)))
  \/ (?(v324:64 word). v307 = bvlSem_Word64 v324 /\ Rabort Rtype_error = err)
  \/ (?(v325:num) (v326:bvlSem_v list). v307 = bvlSem_Block v325 v326
  /\ Rabort Rtype_error = err) \/ (?(v327:num). v307 = bvlSem_CodePtr v327
  /\ Rabort Rtype_error = err) \/ (?(v328:bool) (v329:num). v307 =
  bvlSem_RefPtr v328 v329 /\ Rabort Rtype_error = err))))))))) \/
  (?(v288:num). v = bvlSem_CodePtr v288 /\ Rabort Rtype_error = err) \/
  (?(v289:bool) (v290:num). v = bvlSem_RefPtr v289 v290 /\ Rabort Rtype_error
  = err))) \/ (?(n1:num). v62 = clos_FromList n1 /\ (vs1 = []
  /\ bvlSem_v_to_list v = NONE /\ Rabort Rtype_error = err \/
  (?(v378:bvlSem_v) (v379:bvlSem_v list). vs1 = CONS v378 v379 /\ Rabort
  Rtype_error = err))) \/ v62 = clos_ListAppend /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(x2:bvlSem_v) (v387:bvlSem_v list). vs1 = CONS x2
  v387 /\ (v387 = [] /\ (bvlSem_v_to_list v = NONE /\ Rabort Rtype_error =
  err \/ (?(xs:bvlSem_v list). bvlSem_v_to_list v = SOME xs
  /\ bvlSem_v_to_list x2 = NONE /\ Rabort Rtype_error = err)) \/
  (?(v390:bvlSem_v) (v391:bvlSem_v list). v387 = CONS v390 v391 /\ Rabort
  Rtype_error = err)))) \/ (?(v131:const). v62 = clos_Constant v131 /\ Rabort
  Rtype_error = err) \/ v62 = clos_Equal /\ (vs1 = [] /\ Rabort Rtype_error =
  err \/ (?(x2':bvlSem_v) (v399:bvlSem_v list). vs1 = CONS x2' v399 /\ (v399
  = [] /\ bvlSem_do_eq (bvlSem_state_refs s) v x2' = Eq_type_error /\ Rabort
  Rtype_error = err \/ (?(v402:bvlSem_v) (v403:bvlSem_v list). v399 = CONS
  v402 v403 /\ Rabort Rtype_error = err)))) \/ (?(v132:const_part). v62 =
  clos_EqualConst v132 /\ (vs1 = [] /\ ((?(v6:num) (v232:num list). v132 =
  clos_Con v6 v232 /\ Rabort Rtype_error = err) \/ (?(i:int). v132 = clos_Int
  i /\ ((?(v87:64 word). v = bvlSem_Word64 v87 /\ Rabort Rtype_error = err)
  \/ (?(v9:num) (v10:bvlSem_v list). v = bvlSem_Block v9 v10 /\ Rabort
  Rtype_error = err) \/ (?(v11:num). v = bvlSem_CodePtr v11 /\ Rabort
  Rtype_error = err) \/ (?(v122:bool) (v134:num). v = bvlSem_RefPtr v122 v134
  /\ Rabort Rtype_error = err))) \/ (?(i5:mlstring). v132 = clos_Str i5
  /\ ((?(v8:int). v = bvlSem_Number v8 /\ Rabort Rtype_error = err) \/
  (?(v92:64 word). v = bvlSem_Word64 v92 /\ Rabort Rtype_error = err) \/
  (?(v105:num) (v111:bvlSem_v list). v = bvlSem_Block v105 v111 /\ Rabort
  Rtype_error = err) \/ (?(v144:num). v = bvlSem_CodePtr v144 /\ Rabort
  Rtype_error = err) \/ (?(v223:bool) (p:num). v = bvlSem_RefPtr v223 p
  /\ (FLOOKUP (bvlSem_state_refs s) p = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) p = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(l:(8 word) list). v1 = bvlSem_ByteArray F l /\ Rabort
  Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))))))
  \/ (?(i7:64 word). v132 = clos_W64 i7 /\ ((?(v7:int). v = bvlSem_Number v7
  /\ Rabort Rtype_error = err) \/ (?(v9:num) (v10:bvlSem_v list). v =
  bvlSem_Block v9 v10 /\ Rabort Rtype_error = err) \/ (?(v11:num). v =
  bvlSem_CodePtr v11 /\ Rabort Rtype_error = err) \/ (?(v122:bool)
  (v134:num). v = bvlSem_RefPtr v122 v134 /\ Rabort Rtype_error = err)))) \/
  (?(v410:bvlSem_v) (v411:bvlSem_v list). vs1 = CONS v410 v411 /\ Rabort
  Rtype_error = err))) \/ (?(parts':const_part list). v62 = clos_Build parts'
  /\ Rabort Rtype_error = err))) \/ (?(v63:glob_op). op = clos_GlobOp v63
  /\ (vs1 = [] /\ ((?(v430:num). v63 = clos_Global v430 /\ ((?(i:int). v =
  bvlSem_Number i /\ (i < &0 /\ Rabort Rtype_error = err \/ ~(i < &0)
  /\ (get_global (num_of_int i + num_added_globals) (bvlSem_state_globals s)
  = NONE /\ Rabort Rtype_error = err \/ get_global (num_of_int i +
  num_added_globals) (bvlSem_state_globals s) = SOME NONE /\ Rabort
  Rtype_error = err))) \/ (?(v440:64 word). v = bvlSem_Word64 v440 /\ Rabort
  Rtype_error = err) \/ (?(v441:num) (v442:bvlSem_v list). v = bvlSem_Block
  v441 v442 /\ Rabort Rtype_error = err) \/ (?(v443:num). v = bvlSem_CodePtr
  v443 /\ Rabort Rtype_error = err) \/ (?(v444:bool) (v445:num). v =
  bvlSem_RefPtr v444 v445 /\ Rabort Rtype_error = err))) \/ (?(n':num). v63 =
  clos_SetGlobal n' /\ get_global n' (bvlSem_state_globals s) = NONE
  /\ Rabort Rtype_error = err) \/ v63 = clos_AllocGlobal /\ ((?(i':int). v =
  bvlSem_Number i' /\ i' < &0 /\ Rabort Rtype_error = err) \/ (?(v454:64
  word). v = bvlSem_Word64 v454 /\ Rabort Rtype_error = err) \/ (?(v455:num)
  (v456:bvlSem_v list). v = bvlSem_Block v455 v456 /\ Rabort Rtype_error =
  err) \/ (?(v457:num). v = bvlSem_CodePtr v457 /\ Rabort Rtype_error = err)
  \/ (?(v458:bool) (v459:num). v = bvlSem_RefPtr v458 v459 /\ Rabort
  Rtype_error = err)) \/ v63 = clos_GlobalsPtr /\ Rabort Rtype_error = err \/
  v63 = clos_SetGlobalsPtr /\ Rabort Rtype_error = err) \/ (?(v426:bvlSem_v)
  (v427:bvlSem_v list). vs1 = CONS v426 v427 /\ Rabort Rtype_error = err)))
  \/ (?(v64:clos_mem_op). op = clos_MemOp v64 /\ (v64 = clos_Update
  /\ ((?(v485:int). v = bvlSem_Number v485 /\ Rabort Rtype_error = err) \/
  (?(v486:64 word). v = bvlSem_Word64 v486 /\ Rabort Rtype_error = err) \/
  (?(v487:num) (v488:bvlSem_v list). v = bvlSem_Block v487 v488 /\ Rabort
  Rtype_error = err) \/ (?(v489:num). v = bvlSem_CodePtr v489 /\ Rabort
  Rtype_error = err) \/ (?(v490:bool) (ptr5:num). v = bvlSem_RefPtr v490 ptr5
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v494:bvlSem_v)
  (v495:bvlSem_v list). vs1 = CONS v494 v495 /\ (v495 = [] /\ Rabort
  Rtype_error = err \/ (?(x:bvlSem_v) (v499:bvlSem_v list). v495 = CONS x
  v499 /\ ((?(i6:int). v494 = bvlSem_Number i6 /\ (v499 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr5 = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr5 = SOME v1
  /\ ((?(xs:bvlSem_v list). v1 = bvlSem_ValueArray xs /\ (~(&0 <= i6) \/ ~(i6
  < &(LENGTH xs))) /\ Rabort Rtype_error = err) \/ (?(v133:bool) (v143:(8
  word) list). v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v516:bvlSem_v)
  (v517:bvlSem_v list). v499 = CONS v516 v517 /\ Rabort Rtype_error = err)))
  \/ (?(v508:64 word). v494 = bvlSem_Word64 v508 /\ Rabort Rtype_error = err)
  \/ (?(v509:num) (v510:bvlSem_v list). v494 = bvlSem_Block v509 v510
  /\ Rabort Rtype_error = err) \/ (?(v511:num). v494 = bvlSem_CodePtr v511
  /\ Rabort Rtype_error = err) \/ (?(v512:bool) (v513:num). v494 =
  bvlSem_RefPtr v512 v513 /\ Rabort Rtype_error = err)))))))) \/ v64 =
  clos_El /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v524:bvlSem_v)
  (v525:bvlSem_v list). vs1 = CONS v524 v525 /\ ((?(i'':int). v524 =
  bvlSem_Number i'' /\ (v525 = [] /\ ((?(v551:int). v = bvlSem_Number v551
  /\ Rabort Rtype_error = err) \/ (?(v552:64 word). v = bvlSem_Word64 v552
  /\ Rabort Rtype_error = err) \/ (?(tag'':num) (xs'':bvlSem_v list). v =
  bvlSem_Block tag'' xs'' /\ (~(&0 <= i'') \/ ~(num_of_int i'' < LENGTH
  xs'')) /\ Rabort Rtype_error = err) \/ (?(v555:num). v = bvlSem_CodePtr
  v555 /\ Rabort Rtype_error = err) \/ (?(v556:bool) (ptr:num). v =
  bvlSem_RefPtr v556 ptr /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(xs:bvlSem_v list). v1 =
  bvlSem_ValueArray xs /\ (~(&0 <= i'') \/ ~(i'' < &(LENGTH xs))) /\ Rabort
  Rtype_error = err) \/ (?(v133:bool) (v143:(8 word) list). v1 =
  bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))))) \/ (?(v542:bvlSem_v)
  (v543:bvlSem_v list). v525 = CONS v542 v543 /\ Rabort Rtype_error = err)))
  \/ (?(v534:64 word). v524 = bvlSem_Word64 v534 /\ Rabort Rtype_error = err)
  \/ (?(v535:num) (v536:bvlSem_v list). v524 = bvlSem_Block v535 v536
  /\ Rabort Rtype_error = err) \/ (?(v537:num). v524 = bvlSem_CodePtr v537
  /\ Rabort Rtype_error = err) \/ (?(v538:bool) (v539:num). v524 =
  bvlSem_RefPtr v538 v539 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_Length /\ ((?(v569:int). v = bvlSem_Number v569 /\ Rabort Rtype_error
  = err) \/ (?(v570:64 word). v = bvlSem_Word64 v570 /\ Rabort Rtype_error =
  err) \/ (?(v571:num) (v572:bvlSem_v list). v = bvlSem_Block v571 v572
  /\ Rabort Rtype_error = err) \/ (?(v573:num). v = bvlSem_CodePtr v573
  /\ Rabort Rtype_error = err) \/ (?(v574:bool) (ptr'':num). v =
  bvlSem_RefPtr v574 ptr'' /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr'' = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr'' = SOME v1 /\ ((?(v133:bool) (v143:(8
  word) list). v1 = bvlSem_ByteArray v133 v143 /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v578:bvlSem_v)
  (v579:bvlSem_v list). vs1 = CONS v578 v579 /\ Rabort Rtype_error = err))))
  \/ v64 = clos_LengthByte /\ ((?(v591:int). v = bvlSem_Number v591 /\ Rabort
  Rtype_error = err) \/ (?(v592:64 word). v = bvlSem_Word64 v592 /\ Rabort
  Rtype_error = err) \/ (?(v593:num) (v594:bvlSem_v list). v = bvlSem_Block
  v593 v594 /\ Rabort Rtype_error = err) \/ (?(v595:num). v = bvlSem_CodePtr
  v595 /\ Rabort Rtype_error = err) \/ (?(v596:bool) (ptr4:num). v =
  bvlSem_RefPtr v596 ptr4 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr4
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr4 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v600:bvlSem_v) (v601:bvlSem_v list).
  vs1 = CONS v600 v601 /\ Rabort Rtype_error = err)))) \/ (?(v467:bool). v64
  = clos_RefByte v467 /\ (v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v608:bvlSem_v) (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int).
  v608 = bvlSem_Number b /\ ((?(i4:int). v = bvlSem_Number i4 /\ (v609 = []
  /\ Rabort Rtype_error = err \/ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609
  = CONS v640 v641 /\ Rabort Rtype_error = err))) \/ (?(v632:64 word). v =
  bvlSem_Word64 v632 /\ Rabort Rtype_error = err) \/ (?(v633:num)
  (v634:bvlSem_v list). v = bvlSem_Block v633 v634 /\ Rabort Rtype_error =
  err) \/ (?(v635:num). v = bvlSem_CodePtr v635 /\ Rabort Rtype_error = err)
  \/ (?(v636:bool) (v637:num). v = bvlSem_RefPtr v636 v637 /\ Rabort
  Rtype_error = err))) \/ (?(v618:64 word). v608 = bvlSem_Word64 v618
  /\ Rabort Rtype_error = err) \/ (?(v619:num) (v620:bvlSem_v list). v608 =
  bvlSem_Block v619 v620 /\ Rabort Rtype_error = err) \/ (?(v621:num). v608 =
  bvlSem_CodePtr v621 /\ Rabort Rtype_error = err) \/ (?(v622:bool)
  (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort Rtype_error = err))))
  \/ ~v467 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v608:bvlSem_v)
  (v609:bvlSem_v list). vs1 = CONS v608 v609 /\ ((?(b:int). v608 =
  bvlSem_Number b /\ ((?(i4:int). v = bvlSem_Number i4 /\ ((?(w:8 word). (&0
  <= i4 /\ b = &(w2n w)) /\ (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 =
  CONS v640 v641 /\ Rabort Rtype_error = err)) \/ (!(w:8 word). ~(&0 <= i4)
  \/ ~(b = &(w2n w))) /\ (v609 = [] /\ Rabort Rtype_error = err \/
  (?(v640:bvlSem_v) (v641:bvlSem_v list). v609 = CONS v640 v641 /\ Rabort
  Rtype_error = err)))) \/ (?(v632:64 word). v = bvlSem_Word64 v632 /\ Rabort
  Rtype_error = err) \/ (?(v633:num) (v634:bvlSem_v list). v = bvlSem_Block
  v633 v634 /\ Rabort Rtype_error = err) \/ (?(v635:num). v = bvlSem_CodePtr
  v635 /\ Rabort Rtype_error = err) \/ (?(v636:bool) (v637:num). v =
  bvlSem_RefPtr v636 v637 /\ Rabort Rtype_error = err))) \/ (?(v618:64 word).
  v608 = bvlSem_Word64 v618 /\ Rabort Rtype_error = err) \/ (?(v619:num)
  (v620:bvlSem_v list). v608 = bvlSem_Block v619 v620 /\ Rabort Rtype_error =
  err) \/ (?(v621:num). v608 = bvlSem_CodePtr v621 /\ Rabort Rtype_error =
  err) \/ (?(v622:bool) (v623:num). v608 = bvlSem_RefPtr v622 v623 /\ Rabort
  Rtype_error = err)))))) \/ v64 = clos_RefArray /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v':bvlSem_v) (v649:bvlSem_v list). vs1 = CONS v'
  v649 /\ ((?(i3:int). v = bvlSem_Number i3 /\ (&0 <= i3 /\ (?(v666:bvlSem_v)
  (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort Rtype_error = err) \/
  ~(&0 <= i3) /\ (v649 = [] /\ Rabort Rtype_error = err \/ (?(v666:bvlSem_v)
  (v667:bvlSem_v list). v649 = CONS v666 v667 /\ Rabort Rtype_error = err))))
  \/ (?(v658:64 word). v = bvlSem_Word64 v658 /\ Rabort Rtype_error = err) \/
  (?(v659:num) (v660:bvlSem_v list). v = bvlSem_Block v659 v660 /\ Rabort
  Rtype_error = err) \/ (?(v661:num). v = bvlSem_CodePtr v661 /\ Rabort
  Rtype_error = err) \/ (?(v662:bool) (v663:num). v = bvlSem_RefPtr v662 v663
  /\ Rabort Rtype_error = err)))) \/ v64 = clos_DerefByte /\ ((?(v679:int). v
  = bvlSem_Number v679 /\ Rabort Rtype_error = err) \/ (?(v680:64 word). v =
  bvlSem_Word64 v680 /\ Rabort Rtype_error = err) \/ (?(v681:num)
  (v682:bvlSem_v list). v = bvlSem_Block v681 v682 /\ Rabort Rtype_error =
  err) \/ (?(v683:num). v = bvlSem_CodePtr v683 /\ Rabort Rtype_error = err)
  \/ (?(v684:bool) (ptr3:num). v = bvlSem_RefPtr v684 ptr3 /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v688:bvlSem_v) (v689:bvlSem_v list). vs1
  = CONS v688 v689 /\ ((?(i2:int). v688 = bvlSem_Number i2 /\ (v689 = []
  /\ (FLOOKUP (bvlSem_state_refs s) ptr3 = NONE /\ Rabort Rtype_error = err
  \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr3 = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ (~(&0 <= i2) \/ ~(i2 < &(LENGTH ws))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v706:bvlSem_v)
  (v707:bvlSem_v list). v689 = CONS v706 v707 /\ Rabort Rtype_error = err)))
  \/ (?(v698:64 word). v688 = bvlSem_Word64 v698 /\ Rabort Rtype_error = err)
  \/ (?(v699:num) (v700:bvlSem_v list). v688 = bvlSem_Block v699 v700
  /\ Rabort Rtype_error = err) \/ (?(v701:num). v688 = bvlSem_CodePtr v701
  /\ Rabort Rtype_error = err) \/ (?(v702:bool) (v703:num). v688 =
  bvlSem_RefPtr v702 v703 /\ Rabort Rtype_error = err)))))) \/ v64 =
  clos_UpdateByte /\ ((?(v719:int). v = bvlSem_Number v719 /\ Rabort
  Rtype_error = err) \/ (?(v720:64 word). v = bvlSem_Word64 v720 /\ Rabort
  Rtype_error = err) \/ (?(v721:num) (v722:bvlSem_v list). v = bvlSem_Block
  v721 v722 /\ Rabort Rtype_error = err) \/ (?(v723:num). v = bvlSem_CodePtr
  v723 /\ Rabort Rtype_error = err) \/ (?(v724:bool) (ptr2:num). v =
  bvlSem_RefPtr v724 ptr2 /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v728:bvlSem_v) (v729:bvlSem_v list). vs1 = CONS v728 v729 /\ (v729 = []
  /\ Rabort Rtype_error = err \/ (?(v732:bvlSem_v) (v733:bvlSem_v list). v729
  = CONS v732 v733 /\ ((?(b':int). v732 = bvlSem_Number b' /\ ((?(i1:int).
  v728 = bvlSem_Number i1 /\ (v733 = [] /\ (FLOOKUP (bvlSem_state_refs s)
  ptr2 = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref).
  FLOOKUP (bvlSem_state_refs s) ptr2 = SOME v1 /\ ((?(v12:bvlSem_v list). v1
  = bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(f:bool) (bs:(8
  word) list). v1 = bvlSem_ByteArray f bs /\ (!(w:8 word). ~(&0 <= i1) \/
  ~(i1 < &(LENGTH bs)) \/ ~(b' = &(w2n w))) /\ Rabort Rtype_error = err) \/
  (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort
  Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list)
  (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191
  v201 v213 /\ Rabort Rtype_error = err)))) \/ (?(v764:bvlSem_v)
  (v765:bvlSem_v list). v733 = CONS v764 v765 /\ Rabort Rtype_error = err)))
  \/ (?(v756:64 word). v728 = bvlSem_Word64 v756 /\ Rabort Rtype_error = err)
  \/ (?(v757:num) (v758:bvlSem_v list). v728 = bvlSem_Block v757 v758
  /\ Rabort Rtype_error = err) \/ (?(v759:num). v728 = bvlSem_CodePtr v759
  /\ Rabort Rtype_error = err) \/ (?(v760:bool) (v761:num). v728 =
  bvlSem_RefPtr v760 v761 /\ Rabort Rtype_error = err))) \/ (?(v742:64 word).
  v732 = bvlSem_Word64 v742 /\ Rabort Rtype_error = err) \/ (?(v743:num)
  (v744:bvlSem_v list). v732 = bvlSem_Block v743 v744 /\ Rabort Rtype_error =
  err) \/ (?(v745:num). v732 = bvlSem_CodePtr v745 /\ Rabort Rtype_error =
  err) \/ (?(v746:bool) (v747:num). v732 = bvlSem_RefPtr v746 v747 /\ Rabort
  Rtype_error = err)))))))) \/ v64 = clos_ConcatByteVec /\ (vs1 = [] /\ some
  (\(wss:((8 word) list) list). ?(ps:num list). bvlSem_v_to_list v = SOME
  (MAP (bvlSem_RefPtr T) ps) /\ MAP (FLOOKUP (bvlSem_state_refs s)) ps = MAP
  (SOME o bvlSem_ByteArray T) wss) = NONE /\ Rabort Rtype_error = err \/
  (?(v772:bvlSem_v) (v773:bvlSem_v list). vs1 = CONS v772 v773 /\ Rabort
  Rtype_error = err)) \/ (?(v468:bool). v64 = clos_CopyByte v468 /\ (v468
  /\ ((?(v785:int). v = bvlSem_Number v785 /\ Rabort Rtype_error = err) \/
  (?(v786:64 word). v = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). v = bvlSem_Block v787 v788 /\ Rabort
  Rtype_error = err) \/ (?(v789:num). v = bvlSem_CodePtr v789 /\ Rabort
  Rtype_error = err) \/ (?(v790:bool) (src:num). v = bvlSem_RefPtr v790 src
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v794:bvlSem_v)
  (v795:bvlSem_v list). vs1 = CONS v794 v795 /\ (v795 = [] /\ Rabort
  Rtype_error = err \/ (?(v798:bvlSem_v) (v799:bvlSem_v list). v795 = CONS
  v798 v799 /\ (v799 = [] /\ ((?(len'':int). v798 = bvlSem_Number len''
  /\ ((?(srcoff':int). v794 = bvlSem_Number srcoff' /\ (FLOOKUP
  (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME v1
  /\ ((?(v12:bvlSem_v list). v1 = bvlSem_ValueArray v12 /\ Rabort Rtype_error
  = err) \/ (?(v133:bool) (ws:(8 word) list). v1 = bvlSem_ByteArray v133 ws
  /\ copy_array (ws,srcoff') len'' NONE = NONE /\ Rabort Rtype_error = err)
  \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161
  /\ Rabort Rtype_error = err) \/ (?(v174:num) (v181:bool) (v191:bvlSem_v
  list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181
  v191 v201 v213 /\ Rabort Rtype_error = err))))) \/ (?(v826:64 word). v794 =
  bvlSem_Word64 v826 /\ Rabort Rtype_error = err) \/ (?(v827:num)
  (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828 /\ Rabort Rtype_error =
  err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829 /\ Rabort Rtype_error =
  err) \/ (?(v830:bool) (v831:num). v794 = bvlSem_RefPtr v830 v831 /\ Rabort
  Rtype_error = err))) \/ (?(v812:64 word). v798 = bvlSem_Word64 v812
  /\ Rabort Rtype_error = err) \/ (?(v813:num) (v814:bvlSem_v list). v798 =
  bvlSem_Block v813 v814 /\ Rabort Rtype_error = err) \/ (?(v815:num). v798 =
  bvlSem_CodePtr v815 /\ Rabort Rtype_error = err) \/ (?(v816:bool)
  (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort Rtype_error = err)) \/
  (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS v802 v803
  /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error = err) \/
  (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error = err) \/
  (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842 /\ Rabort
  Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843 /\ Rabort
  Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 = bvlSem_RefPtr v844
  dst /\ (v803 = [] /\ Rabort Rtype_error = err \/ (?(v848:bvlSem_v)
  (v849:bvlSem_v list). v803 = CONS v848 v849 /\ ((?(dstoff:int). v848 =
  bvlSem_Number dstoff /\ ((?(len':int). v798 = bvlSem_Number len'
  /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849 = [] /\ Rabort
  Rtype_error = err \/ (?(v894:bvlSem_v) (v895:bvlSem_v list). v849 = CONS
  v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word). v794 =
  bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))) \/ ~v468
  /\ ((?(v785:int). v = bvlSem_Number v785 /\ Rabort Rtype_error = err) \/
  (?(v786:64 word). v = bvlSem_Word64 v786 /\ Rabort Rtype_error = err) \/
  (?(v787:num) (v788:bvlSem_v list). v = bvlSem_Block v787 v788 /\ Rabort
  Rtype_error = err) \/ (?(v789:num). v = bvlSem_CodePtr v789 /\ Rabort
  Rtype_error = err) \/ (?(v790:bool) (src:num). v = bvlSem_RefPtr v790 src
  /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v794:bvlSem_v)
  (v795:bvlSem_v list). vs1 = CONS v794 v795 /\ (v795 = [] /\ Rabort
  Rtype_error = err \/ (?(v798:bvlSem_v) (v799:bvlSem_v list). v795 = CONS
  v798 v799 /\ (v799 = [] /\ ((?(len'':int). v798 = bvlSem_Number len''
  /\ ((?(srcoff':int). v794 = bvlSem_Number srcoff' /\ Rabort Rtype_error =
  err) \/ (?(v826:64 word). v794 = bvlSem_Word64 v826 /\ Rabort Rtype_error =
  err) \/ (?(v827:num) (v828:bvlSem_v list). v794 = bvlSem_Block v827 v828
  /\ Rabort Rtype_error = err) \/ (?(v829:num). v794 = bvlSem_CodePtr v829
  /\ Rabort Rtype_error = err) \/ (?(v830:bool) (v831:num). v794 =
  bvlSem_RefPtr v830 v831 /\ Rabort Rtype_error = err))) \/ (?(v812:64 word).
  v798 = bvlSem_Word64 v812 /\ Rabort Rtype_error = err) \/ (?(v813:num)
  (v814:bvlSem_v list). v798 = bvlSem_Block v813 v814 /\ Rabort Rtype_error =
  err) \/ (?(v815:num). v798 = bvlSem_CodePtr v815 /\ Rabort Rtype_error =
  err) \/ (?(v816:bool) (v817:num). v798 = bvlSem_RefPtr v816 v817 /\ Rabort
  Rtype_error = err)) \/ (?(v802:bvlSem_v) (v803:bvlSem_v list). v799 = CONS
  v802 v803 /\ ((?(v839:int). v802 = bvlSem_Number v839 /\ Rabort Rtype_error
  = err) \/ (?(v840:64 word). v802 = bvlSem_Word64 v840 /\ Rabort Rtype_error
  = err) \/ (?(v841:num) (v842:bvlSem_v list). v802 = bvlSem_Block v841 v842
  /\ Rabort Rtype_error = err) \/ (?(v843:num). v802 = bvlSem_CodePtr v843
  /\ Rabort Rtype_error = err) \/ (?(v844:bool) (dst:num). v802 =
  bvlSem_RefPtr v844 dst /\ (v803 = [] /\ Rabort Rtype_error = err \/
  (?(v848:bvlSem_v) (v849:bvlSem_v list). v803 = CONS v848 v849
  /\ ((?(dstoff:int). v848 = bvlSem_Number dstoff /\ ((?(len':int). v798 =
  bvlSem_Number len' /\ ((?(srcoff:int). v794 = bvlSem_Number srcoff /\ (v849
  = [] /\ (FLOOKUP (bvlSem_state_refs s) src = NONE /\ Rabort Rtype_error =
  err \/ (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src = SOME
  v5 /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ copy_array (ws,srcoff) len'
  (SOME (ds,dstoff)) = NONE /\ Rabort Rtype_error = err) \/
  (?(v412:thunk_mode) (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421
  /\ Rabort Rtype_error = err) \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list)
  (v46:bvlSem_v) (v47:bvlSem_v list). v271 = bvlSem_MutBlock v43 v44 v451 v46
  v47 /\ Rabort Rtype_error = err))))) \/ (?(v192:thunk_mode)
  (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort Rtype_error = err)
  \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list) (v241:bvlSem_v)
  (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231 v241 v252
  /\ Rabort Rtype_error = err)))) \/ (?(v894:bvlSem_v) (v895:bvlSem_v list).
  v849 = CONS v894 v895 /\ Rabort Rtype_error = err))) \/ (?(v886:64 word).
  v794 = bvlSem_Word64 v886 /\ Rabort Rtype_error = err) \/ (?(v887:num)
  (v888:bvlSem_v list). v794 = bvlSem_Block v887 v888 /\ Rabort Rtype_error =
  err) \/ (?(v889:num). v794 = bvlSem_CodePtr v889 /\ Rabort Rtype_error =
  err) \/ (?(v890:bool) (v891:num). v794 = bvlSem_RefPtr v890 v891 /\ Rabort
  Rtype_error = err))) \/ (?(v872:64 word). v798 = bvlSem_Word64 v872
  /\ Rabort Rtype_error = err) \/ (?(v873:num) (v874:bvlSem_v list). v798 =
  bvlSem_Block v873 v874 /\ Rabort Rtype_error = err) \/ (?(v875:num). v798 =
  bvlSem_CodePtr v875 /\ Rabort Rtype_error = err) \/ (?(v876:bool)
  (v877:num). v798 = bvlSem_RefPtr v876 v877 /\ Rabort Rtype_error = err)))
  \/ (?(v858:64 word). v848 = bvlSem_Word64 v858 /\ Rabort Rtype_error = err)
  \/ (?(v859:num) (v860:bvlSem_v list). v848 = bvlSem_Block v859 v860
  /\ Rabort Rtype_error = err) \/ (?(v861:num). v848 = bvlSem_CodePtr v861
  /\ Rabort Rtype_error = err) \/ (?(v862:bool) (v863:num). v848 =
  bvlSem_RefPtr v862 v863 /\ Rabort Rtype_error = err)))))))))))))))) \/ v64
  = clos_FromListByte /\ (vs1 = [] /\ some (\(ns:num list). bvlSem_v_to_list
  v = SOME (MAP (bvlSem_Number o int_of_num) ns) /\ ALL (\(n:num). n < 256)
  ns) = NONE /\ Rabort Rtype_error = err \/ (?(v902:bvlSem_v) (v903:bvlSem_v
  list). vs1 = CONS v902 v903 /\ Rabort Rtype_error = err)) \/ v64 =
  clos_ToListByte /\ ((?(v915:int). v = bvlSem_Number v915 /\ Rabort
  Rtype_error = err) \/ (?(v916:64 word). v = bvlSem_Word64 v916 /\ Rabort
  Rtype_error = err) \/ (?(v917:num) (v918:bvlSem_v list). v = bvlSem_Block
  v917 v918 /\ Rabort Rtype_error = err) \/ (?(v919:num). v = bvlSem_CodePtr
  v919 /\ Rabort Rtype_error = err) \/ (?(v920:bool) (ptr1:num). v =
  bvlSem_RefPtr v920 ptr1 /\ (vs1 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr1
  = NONE /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr1 = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v924:bvlSem_v) (v925:bvlSem_v list).
  vs1 = CONS v924 v925 /\ Rabort Rtype_error = err)))) \/ v64 =
  clos_LengthByteVec /\ Rabort Rtype_error = err \/ v64 = clos_DerefByteVec
  /\ Rabort Rtype_error = err \/ (?(b'':bool) (cmp:opb). v64 = clos_StringCmp
  b'' cmp /\ ((?(v937:int). v = bvlSem_Number v937 /\ Rabort Rtype_error =
  err) \/ (?(v938:64 word). v = bvlSem_Word64 v938 /\ Rabort Rtype_error =
  err) \/ (?(v939:num) (v940:bvlSem_v list). v = bvlSem_Block v939 v940
  /\ Rabort Rtype_error = err) \/ (?(v941:num). v = bvlSem_CodePtr v941
  /\ Rabort Rtype_error = err) \/ (?(v942:bool) (s1:num). v = bvlSem_RefPtr
  v942 s1 /\ (vs1 = [] /\ Rabort Rtype_error = err \/ (?(v946:bvlSem_v)
  (v947:bvlSem_v list). vs1 = CONS v946 v947 /\ ((?(v955:int). v946 =
  bvlSem_Number v955 /\ Rabort Rtype_error = err) \/ (?(v956:64 word). v946 =
  bvlSem_Word64 v956 /\ Rabort Rtype_error = err) \/ (?(v957:num)
  (v958:bvlSem_v list). v946 = bvlSem_Block v957 v958 /\ Rabort Rtype_error =
  err) \/ (?(v959:num). v946 = bvlSem_CodePtr v959 /\ Rabort Rtype_error =
  err) \/ (?(v960:bool) (s2:num). v946 = bvlSem_RefPtr v960 s2 /\ (v947 = []
  /\ (FLOOKUP (bvlSem_state_refs s) s1 = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) s1 = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws1:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws1 /\ (FLOOKUP (bvlSem_state_refs s) s2 = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) s2 = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode)
  (v421:bvlSem_v). v271 = bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err)
  \/ (?(v43:num) (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v
  list). v271 = bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error =
  err))))) \/ (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192
  v201 /\ Rabort Rtype_error = err) \/ (?(v214:num) (v223:bool)
  (v231:bvlSem_v list) (v241:bvlSem_v) (v252:bvlSem_v list). v5 =
  bvlSem_MutBlock v214 v223 v231 v241 v252 /\ Rabort Rtype_error = err)))) \/
  (?(v964:bvlSem_v) (v965:bvlSem_v list). v947 = CONS v964 v965 /\ Rabort
  Rtype_error = err))))))))) \/ v64 = clos_XorByte /\ ((?(v977:int). v =
  bvlSem_Number v977 /\ Rabort Rtype_error = err) \/ (?(v978:64 word). v =
  bvlSem_Word64 v978 /\ Rabort Rtype_error = err) \/ (?(v979:num)
  (v980:bvlSem_v list). v = bvlSem_Block v979 v980 /\ Rabort Rtype_error =
  err) \/ (?(v981:num). v = bvlSem_CodePtr v981 /\ Rabort Rtype_error = err)
  \/ (?(v982:bool) (dst':num). v = bvlSem_RefPtr v982 dst' /\ (vs1 = []
  /\ Rabort Rtype_error = err \/ (?(v986:bvlSem_v) (v987:bvlSem_v list). vs1
  = CONS v986 v987 /\ ((?(v995:int). v986 = bvlSem_Number v995 /\ Rabort
  Rtype_error = err) \/ (?(v996:64 word). v986 = bvlSem_Word64 v996 /\ Rabort
  Rtype_error = err) \/ (?(v997:num) (v998:bvlSem_v list). v986 =
  bvlSem_Block v997 v998 /\ Rabort Rtype_error = err) \/ (?(v999:num). v986 =
  bvlSem_CodePtr v999 /\ Rabort Rtype_error = err) \/ (?(v1000:bool)
  (src':num). v986 = bvlSem_RefPtr v1000 src' /\ (v987 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) src' = NONE /\ Rabort Rtype_error = err \/
  (?(v5:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) src' = SOME v5
  /\ ((?(v162:bvlSem_v list). v5 = bvlSem_ValueArray v162 /\ Rabort
  Rtype_error = err) \/ (?(v175:bool) (ws:(8 word) list). v5 =
  bvlSem_ByteArray v175 ws /\ (FLOOKUP (bvlSem_state_refs s) dst' = NONE
  /\ Rabort Rtype_error = err \/ (?(v271:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) dst' = SOME v271 /\ ((?(v38:bvlSem_v list). v271 =
  bvlSem_ValueArray v38 /\ Rabort Rtype_error = err) \/ (?(fl:bool) (ds:(8
  word) list). v271 = bvlSem_ByteArray fl ds /\ xor_bytes ws ds = NONE
  /\ Rabort Rtype_error = err) \/ (?(v412:thunk_mode) (v421:bvlSem_v). v271 =
  bvlSem_Thunk v412 v421 /\ Rabort Rtype_error = err) \/ (?(v43:num)
  (v44:bool) (v451:bvlSem_v list) (v46:bvlSem_v) (v47:bvlSem_v list). v271 =
  bvlSem_MutBlock v43 v44 v451 v46 v47 /\ Rabort Rtype_error = err))))) \/
  (?(v192:thunk_mode) (v201:bvlSem_v). v5 = bvlSem_Thunk v192 v201 /\ Rabort
  Rtype_error = err) \/ (?(v214:num) (v223:bool) (v231:bvlSem_v list)
  (v241:bvlSem_v) (v252:bvlSem_v list). v5 = bvlSem_MutBlock v214 v223 v231
  v241 v252 /\ Rabort Rtype_error = err)))) \/ (?(v1004:bvlSem_v)
  (v1005:bvlSem_v list). v987 = CONS v1004 v1005 /\ Rabort Rtype_error =
  err)))))))) \/ v64 = clos_BoundsCheckArray /\ ((?(v121:int). v =
  bvlSem_Number v121 /\ Rabort Rtype_error = err) \/ (?(v222:64 word). v =
  bvlSem_Word64 v222 /\ Rabort Rtype_error = err) \/ (?(v23:num)
  (v24:bvlSem_v list). v = bvlSem_Block v23 v24 /\ Rabort Rtype_error = err)
  \/ (?(v25:num). v = bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/
  (?(v261:bool) (ptr:num). v = bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort
  Rtype_error = err \/ (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30
  v31 /\ ((?(i:int). v30 = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP
  (bvlSem_state_refs s) ptr = NONE /\ Rabort Rtype_error = err \/
  (?(v1:bvlSem_v bvlSem_ref). FLOOKUP (bvlSem_state_refs s) ptr = SOME v1
  /\ ((?(v133:bool) (v143:(8 word) list). v1 = bvlSem_ByteArray v133 v143
  /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode) (v161:bvlSem_v). v1 =
  bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err) \/ (?(v174:num)
  (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v) (v213:bvlSem_v list). v1 =
  bvlSem_MutBlock v174 v181 v191 v201 v213 /\ Rabort Rtype_error = err)))) \/
  (?(v48:bvlSem_v) (v49:bvlSem_v list). v31 = CONS v48 v49 /\ Rabort
  Rtype_error = err))) \/ (?(v40:64 word). v30 = bvlSem_Word64 v40 /\ Rabort
  Rtype_error = err) \/ (?(v41:num) (v42:bvlSem_v list). v30 = bvlSem_Block
  v41 v42 /\ Rabort Rtype_error = err) \/ (?(v43:num). v30 = bvlSem_CodePtr
  v43 /\ Rabort Rtype_error = err) \/ (?(v44:bool) (v45:num). v30 =
  bvlSem_RefPtr v44 v45 /\ Rabort Rtype_error = err)))))) \/ (?(v471:bool).
  v64 = clos_BoundsCheckByte v471 /\ ((?(v142:int). v = bvlSem_Number v142
  /\ Rabort Rtype_error = err) \/ (?(v222:64 word). v = bvlSem_Word64 v222
  /\ Rabort Rtype_error = err) \/ (?(v23:num) (v24:bvlSem_v list). v =
  bvlSem_Block v23 v24 /\ Rabort Rtype_error = err) \/ (?(v25:num). v =
  bvlSem_CodePtr v25 /\ Rabort Rtype_error = err) \/ (?(v261:bool) (ptr:num).
  v = bvlSem_RefPtr v261 ptr /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v30:bvlSem_v) (v31:bvlSem_v list). vs1 = CONS v30 v31 /\ ((?(i:int). v30
  = bvlSem_Number i /\ (v31 = [] /\ (FLOOKUP (bvlSem_state_refs s) ptr = NONE
  /\ Rabort Rtype_error = err \/ (?(v1:bvlSem_v bvlSem_ref). FLOOKUP
  (bvlSem_state_refs s) ptr = SOME v1 /\ ((?(v12:bvlSem_v list). v1 =
  bvlSem_ValueArray v12 /\ Rabort Rtype_error = err) \/ (?(v151:thunk_mode)
  (v161:bvlSem_v). v1 = bvlSem_Thunk v151 v161 /\ Rabort Rtype_error = err)
  \/ (?(v174:num) (v181:bool) (v191:bvlSem_v list) (v201:bvlSem_v)
  (v213:bvlSem_v list). v1 = bvlSem_MutBlock v174 v181 v191 v201 v213
  /\ Rabort Rtype_error = err)))) \/ (?(v48:bvlSem_v) (v49:bvlSem_v list).
  v31 = CONS v48 v49 /\ Rabort Rtype_error = err))) \/ (?(v40:64 word). v30 =
  bvlSem_Word64 v40 /\ Rabort Rtype_error = err) \/ (?(v41:num) (v42:bvlSem_v
  list). v30 = bvlSem_Block v41 v42 /\ Rabort Rtype_error = err) \/
  (?(v43:num). v30 = bvlSem_CodePtr v43 /\ Rabort Rtype_error = err) \/
  (?(v44:bool) (v45:num). v30 = bvlSem_RefPtr v44 v45 /\ Rabort Rtype_error =
  err))))))) \/ (?(v472:num) (v473:num). v64 = clos_MutCons v472 v473
  /\ Rabort Rtype_error = err) \/ v64 = clos_UpdateCons /\ Rabort Rtype_error
  = err \/ v64 = clos_FinaliseCons /\ Rabort Rtype_error = err \/ v64 =
  clos_ConfigGC /\ (vs1 = [] /\ Rabort Rtype_error = err \/
  (?(v1012:bvlSem_v) (v1013:bvlSem_v list). vs1 = CONS v1012 v1013
  /\ ((?(v1021:int). v1012 = bvlSem_Number v1021 /\ ((?(v1035:int)
  (v1044:bvlSem_v) (v1045:bvlSem_v list). v = bvlSem_Number v1035 /\ v1013 =
  CONS v1044 v1045 /\ Rabort Rtype_error = err) \/ (?(v1036:64 word). v =
  bvlSem_Word64 v1036 /\ Rabort Rtype_error = err) \/ (?(v1037:num)
  (v1038:bvlSem_v list). v = bvlSem_Block v1037 v1038 /\ Rabort Rtype_error =
  err) \/ (?(v1039:num). v = bvlSem_CodePtr v1039 /\ Rabort Rtype_error =
  err) \/ (?(v1040:bool) (v1041:num). v = bvlSem_RefPtr v1040 v1041 /\ Rabort
  Rtype_error = err))) \/ (?(v1022:64 word). v1012 = bvlSem_Word64 v1022
  /\ Rabort Rtype_error = err) \/ (?(v1023:num) (v1024:bvlSem_v list). v1012
  = bvlSem_Block v1023 v1024 /\ Rabort Rtype_error = err) \/ (?(v1025:num).
  v1012 = bvlSem_CodePtr v1025 /\ Rabort Rtype_error = err) \/ (?(v1026:bool)
  (v1027:num). v1012 = bvlSem_RefPtr v1026 v1027 /\ Rabort Rtype_error =
  err)))))) \/ op = clos_Install /\ bvlSem_do_install (CONS v vs1) s = Rerr
  err \/ (?(v65:ast_thunk_op). op = clos_ThunkOp v65 /\ (match v65 with
  AllocThunk m -> (if bvlSem_bad_thunk_update m v (bvlSem_state_refs s) then
  (match vs1 with [] -> Rerr (Rabort Rtype_error) | (CONS v26 v27) -> Rerr
  (Rabort Rtype_error)) else (match vs1 with [] -> Rval (bvlSem_RefPtr F
  (minimal (ptr:num). ~(ptr IN FDOM (bvlSem_state_refs
  s))),bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+ ((minimal (ptr:num).
  ~(ptr IN FDOM (bvlSem_state_refs s))),bvlSem_Thunk m v))) s) | (CONS v26
  v27) -> Rerr (Rabort Rtype_error))) | UpdateThunk m' -> (match vs1 with []
  -> Rerr (Rabort Rtype_error) | (CONS v' v31) -> (match v with bvlSem_Number
  v39 -> Rerr (Rabort Rtype_error) | bvlSem_Word64 v40 -> Rerr (Rabort
  Rtype_error) | bvlSem_Block v41 v42 -> Rerr (Rabort Rtype_error) |
  bvlSem_CodePtr v43 -> Rerr (Rabort Rtype_error) | bvlSem_RefPtr v44 y1 ->
  COND v44 (\(ptr:num). (match v31 with [] -> Rerr (Rabort Rtype_error) |
  (CONS v48 v49) -> Rerr (Rabort Rtype_error))) (if bvlSem_bad_thunk_update
  m' v' (bvlSem_state_refs s) then \(ptr:num). (match v31 with [] -> Rerr
  (Rabort Rtype_error) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)) else
  \(ptr:num). (match v31 with [] -> (match FLOOKUP (bvlSem_state_refs s) ptr
  with NONE -> Rerr (Rabort Rtype_error) | SOME v2 -> (match v2 with
  bvlSem_ValueArray v13 -> Rerr (Rabort Rtype_error) | bvlSem_ByteArray v14
  v15 -> Rerr (Rabort Rtype_error) | bvlSem_Thunk v16 v17 -> (match v16 with
  Evaluated -> Rerr (Rabort Rtype_error) | NotEvaluated -> Rval
  (bvlSem_Unit,bvlSem_state_refs_fupd (K (bvlSem_state_refs s |+
  (ptr,bvlSem_Thunk m' v'))) s)) | bvlSem_MutBlock v18 v19 v20 v21 v22 ->
  Rerr (Rabort Rtype_error))) | (CONS v48 v49) -> Rerr (Rabort Rtype_error)))
  y1)) | ForceThunk -> Rerr (Rabort Rtype_error)) = Rerr err)))))`,
  CHEAT_TAC);;

let do_app_Rval_swap = prove
 (`bvlSem_do_app op a (s1:('a,'b)bvlSem_state) = Rval (x0,x1) /\ ~(op =
  clos_Install) /\
    (sptree_domain (bvlSem_state_code s1)) SUBSET (sptree_domain
      (bvlSem_state_code t1)) ==>
    bvlSem_do_app op a
      (bvlSem_state_ffi_fupd (K (bvlSem_state_ffi s1))
        (bvlSem_state_clock_fupd (K (bvlSem_state_clock s1))
        (bvlSem_state_refs_fupd (K (bvlSem_state_refs s1))
        (bvlSem_state_globals_fupd (K (bvlSem_state_globals s1))
        (t1:('a,'b)bvlSem_state))))) =
    Rval
      (x0,bvlSem_state_ffi_fupd (K (bvlSem_state_ffi x1))
        (bvlSem_state_clock_fupd (K (bvlSem_state_clock x1))
        (bvlSem_state_refs_fupd (K (bvlSem_state_refs x1))
        (bvlSem_state_globals_fupd (K (bvlSem_state_globals x1)) t1))))`,
  CHEAT_TAC);;

let do_app_with_code = prove
 (`bvlSem_do_app op vs s = Rval (r,s') /\ ~(op = clos_Install) ==>
   sptree_domain (bvlSem_state_code s) SUBSET sptree_domain c ==>
   bvlSem_do_app op vs (bvlSem_state_compile_oracle_fupd (K co)
     (bvlSem_state_compile_fupd (K cc) (bvlSem_state_code_fupd (K c) s))) =
        Rval (r,bvlSem_state_compile_oracle_fupd (K co)
          (bvlSem_state_compile_fupd (K cc) (bvlSem_state_code_fupd (K c)
          s')))`,
  CHEAT_TAC);;

let do_app_Rerr_swap = prove
 (`bvlSem_do_app op a (s1:('a,'b)bvlSem_state) = Rerr e /\ ~(op = clos_Install)
  /\
   (sptree_domain (bvlSem_state_code t1)) SUBSET (sptree_domain
     (bvlSem_state_code s1)) ==>
   bvlSem_do_app op a
    (bvlSem_state_ffi_fupd (K (bvlSem_state_ffi s1))
      (bvlSem_state_clock_fupd (K (bvlSem_state_clock s1))
      (bvlSem_state_refs_fupd (K (bvlSem_state_refs s1))
      (bvlSem_state_globals_fupd (K (bvlSem_state_globals s1))
      (t1:('a,'b)bvlSem_state))))) = Rerr e`,
  CHEAT_TAC);;

let do_app_with_code_err_not_Install = prove
 (`bvlSem_do_app op vs s = Rerr e /\ ~(op = clos_Install) ==>
   (sptree_domain c SUBSET sptree_domain (bvlSem_state_code s) \/ ~(e =
     Rabort Rtype_error)) ==>
   bvlSem_do_app op vs (bvlSem_state_compile_oracle_fupd (K co)
     (bvlSem_state_compile_fupd (K cc) (bvlSem_state_code_fupd (K c) s))) =
     Rerr e`,
  CHEAT_TAC);;

let do_app_with_code_err = prove
 (`bvlSem_do_app op vs s = Rerr e ==>
   (sptree_domain c = sptree_domain (bvlSem_state_code s) \/ ~(e = Rabort
     Rtype_error)) ==>
   bvlSem_do_app op vs (bvlSem_state_code_fupd (K c) s) = Rerr e`,
  CHEAT_TAC);;

let initial_state_simp = prove
 (`bvlSem_state_code
      (bvlSem_initial_state f c co cc k) = c /\ bvlSem_state_ffi
      (bvlSem_initial_state f c co cc k) = f /\ bvlSem_state_clock
      (bvlSem_initial_state f c co cc k) = k /\ bvlSem_state_compile
      (bvlSem_initial_state f c co cc k) = cc /\ bvlSem_state_compile_oracle
      (bvlSem_initial_state f c co cc k) = co /\ bvlSem_state_refs
      (bvlSem_initial_state f c co cc k) = FEMPTY /\ bvlSem_state_globals
      (bvlSem_initial_state f c co cc k) = []`,
  CHEAT_TAC);;
add_simp initial_state_simp;;

let initial_state_with_simp = prove
 (`bvlSem_state_clock_fupd (K k1)
      (bvlSem_initial_state f c co cc k) = bvlSem_initial_state f c co cc k1
        /\ bvlSem_state_code_fupd (K c1)
      (bvlSem_initial_state f c co cc k) = bvlSem_initial_state f c1 co cc
        k`,
  CHEAT_TAC);;
add_simp initial_state_with_simp;;

let bool_to_tag_11 = prove
 (`bool_to_tag b1 = bool_to_tag b2 <=> (b1 = b2)`,
  CHEAT_TAC);;
add_simp bool_to_tag_11;;

(* Boolv_11 *)
let bvlProps_Boolv_11 = prove
 (`bvlSem_Boolv b1 = bvlSem_Boolv b2 <=> b1 = b2`,
  CHEAT_TAC);;
add_simp bvlProps_Boolv_11;;

let find_code_EVERY_IMP = prove
 (`(bvlSem_find_code dest a (bvlSem_state_code (r:('c,'ffi)bvlSem_state)) =
  SOME (q,t)) ==>
    ALL P a ==> ALL P q`,
  CHEAT_TAC);;

let do_app_err = prove
 (`bvlSem_do_app op vs s = Rerr e ==>
                             (e = Rabort Rtype_error) \/
                             (?i x. op = clos_FFI i /\ e = Rabort
                               (Rffi_error x))`,
  CHEAT_TAC);;

(* HOL4 bvlPropsScript.sml:213-223: a theorem that HOL4 states as the value
   of an ML expression: evaluate_LENGTH *)

(* HOL4 bvlPropsScript.sml:225: HOL4 computes this statement *)
let evaluate_LENGTH = prove
 (`!(xs:bvl_exp list) (s:bvlSem_v list) (env:('a,'b)bvlSem_state). (match
  bvlSem_evaluate (xs,s,env) with (v2,s1) -> (match v2 with Rval res ->
  LENGTH xs = LENGTH res | Rerr v7 -> T))`,
  CHEAT_TAC);;

let evaluate_IMP_LENGTH = prove
 (`(bvlSem_evaluate (xs,s,env) = (Rval res,s1)) ==> (LENGTH xs = LENGTH res)`,
  CHEAT_TAC);;

let evaluate_CONS = prove
 (`bvlSem_evaluate (CONS x xs,env,s) =
      match bvlSem_evaluate ([x],env,s) with (Rval v,s2) ->
         (match bvlSem_evaluate (xs,env,s2) with (Rval vs,s1) -> (Rval (CONS
           (HD v) vs),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

let evaluate_SNOC = prove
 (`!xs env s x.
      bvlSem_evaluate (SNOC x xs,env,s) =
      match bvlSem_evaluate (xs,env,s) with (Rval vs,s2) ->
         (match bvlSem_evaluate ([x],env,s2) with (Rval v,s1) -> (Rval
           (APPEND vs v),s1)
          | t -> t)
      | t -> t`,
  CHEAT_TAC);;

let evaluate_APPEND = prove
 (`!xs env s ys.
      bvlSem_evaluate (APPEND xs ys,env,s) =
      match bvlSem_evaluate (xs,env,s) with
        (Rval vs,s2) ->
          (match bvlSem_evaluate (ys,env,s2) with
             (Rval ws,s1) -> (Rval (APPEND vs ws),s1)
           | res -> res)
      | res -> res`,
  CHEAT_TAC);;

let evaluate_SING = prove
 (`(bvlSem_evaluate ([x],env,s) = (Rval a,p1)) ==> (?d1. a = [d1])`,
  CHEAT_TAC);;

let evaluate_code = prove
 (`!xs env s1 vs s2.
     (bvlSem_evaluate (xs,env,s1) = (vs,s2)) ==>
     (?n. bvlSem_state_compile_oracle
       s2 = misc_shift_seq n (bvlSem_state_compile_oracle s1)
         /\ bvlSem_state_code
       s2 = FOLDL sptree_union (bvlSem_state_code s1) (MAP (fromAList o SND)
         (list_of_seq (bvlSem_state_compile_oracle s1) n)))`,
  CHEAT_TAC);;

let evaluate_mono = prove
 (`!xs env s1 vs s2.
     (bvlSem_evaluate (xs,env,s1) = (vs,s2)) ==>
     subspt (bvlSem_state_code s1) (bvlSem_state_code s2)`,
  CHEAT_TAC);;

let evaluate_mk_tick = prove
 (`!exp env s n.
     bvlSem_evaluate ([mk_tick n exp],env,s) =
     if bvlSem_state_clock s < n then
       (Rerr (Rabort Rtimeout_error),bvlSem_state_clock_fupd (K 0) s)
     else bvlSem_evaluate ([exp],env,bvlSem_dec_clock n s)`,
  CHEAT_TAC);;

let evaluate_MAP_Const = prove
 (`!exps.
     bvlSem_evaluate (MAP (K (bvl_Op (clos_IntOp (clos_Const i)) []))
       (exps:'a list),env,t1) =
     (Rval (MAP (K (bvlSem_Number i)) exps),t1)`,
  CHEAT_TAC);;

let evaluate_Bool = prove
 (`bvlSem_evaluate ([bvl_Bool b],env,s) = (Rval [bvlSem_Boolv b],s)`,
  CHEAT_TAC);;
add_simp evaluate_Bool;;

(* HOL4 bvlPropsScript.sml:417: a proof *)

let evaluate_expand_env = prove
 (`!xs a s env. ~(FST (bvlSem_evaluate (xs,a,s)) = Rerr (Rabort Rtype_error))
  ==>
     (bvlSem_evaluate (xs,APPEND a env,s) = bvlSem_evaluate (xs,a,s))`,
  CHEAT_TAC);;

let inc_clock_def = new_definition
  `bvlProps_inc_clock ck s = bvlSem_state_clock_fupd (K (bvlSem_state_clock
  s + ck)) s`;;

let inc_clock_code = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_code (bvlProps_inc_clock n s)
  = bvlSem_state_code s`,
  CHEAT_TAC);;
add_simp inc_clock_code;;

let inc_clock_refs = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_refs (bvlProps_inc_clock n s)
  = bvlSem_state_refs s`,
  CHEAT_TAC);;
add_simp inc_clock_refs;;

let inc_clock_ffi = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_ffi (bvlProps_inc_clock n s)
  = bvlSem_state_ffi s`,
  CHEAT_TAC);;
add_simp inc_clock_ffi;;

let inc_clock_clock = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_clock (bvlProps_inc_clock n
  s) = bvlSem_state_clock s + n`,
  CHEAT_TAC);;
add_simp inc_clock_clock;;

let inc_clock0 = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlProps_inc_clock 0 s = s`,
  CHEAT_TAC);;
add_simp inc_clock0;;

let inc_clock_add = prove
 (`bvlProps_inc_clock k1 (bvlProps_inc_clock k2 s) = bvlProps_inc_clock (k1 +
  k2) s`,
  CHEAT_TAC);;

let dec_clock_code = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_code (bvlSem_dec_clock n s) =
  bvlSem_state_code s`,
  CHEAT_TAC);;
add_simp dec_clock_code;;

let dec_clock_refs = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_refs (bvlSem_dec_clock n s) =
  bvlSem_state_refs s`,
  CHEAT_TAC);;
add_simp dec_clock_refs;;

let dec_clock_ffi = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_state_ffi (bvlSem_dec_clock n s) =
  bvlSem_state_ffi s`,
  CHEAT_TAC);;
add_simp dec_clock_ffi;;

let dec_clock0 = prove
 (`!n ((s:('c,'ffi)bvlSem_state)). bvlSem_dec_clock 0 s = s`,
  CHEAT_TAC);;
add_simp dec_clock0;;

let do_app_change_clock = prove
 (`(bvlSem_do_app op args s1 = Rval (res,s2)) ==>
   (bvlSem_do_app op args (bvlSem_state_clock_fupd (K ck) s1) = Rval
     (res,bvlSem_state_clock_fupd (K ck) s2))`,
  CHEAT_TAC);;

let do_app_change_clock_err = prove
 (`(bvlSem_do_app op args s1 = Rerr e) ==>
   (bvlSem_do_app op args (bvlSem_state_clock_fupd (K ck) s1) = Rerr e)`,
  CHEAT_TAC);;

let evaluate_add_clock = prove
 (`!exps env s1 res s2.
     bvlSem_evaluate (exps,env,s1) = (res,s2) /\ ~(res = Rerr (Rabort
       Rtimeout_error)) ==>
     (!ck. bvlSem_evaluate (exps,env,bvlProps_inc_clock ck s1) =
       (res,bvlProps_inc_clock ck s2))`,
  CHEAT_TAC);;

let evaluate_add_clock_initial_state = prove
 (`bvlSem_evaluate (es,env,bvlSem_initial_state ffi code co cc k) = (r,s')
  /\ ~(r = Rerr (Rabort Rtimeout_error)) ==>
    (!extra.
      bvlSem_evaluate (es,env,bvlSem_initial_state ffi code co cc (k +
        extra)) =
      (r,bvlSem_state_clock_fupd (K (bvlSem_state_clock s' + extra)) s'))`,
  CHEAT_TAC);;

let do_app_io_events_mono = prove
 (`bvlSem_do_app op vs s1 = Rval (x,s2) ==> ffi_state_io_events
  (bvlSem_state_ffi
   s1) <<= ffi_state_io_events (bvlSem_state_ffi s2)`,
  CHEAT_TAC);;

let evaluate_io_events_mono = prove
 (`!exps env s1 res s2.
     bvlSem_evaluate (exps,env,s1) = (res,s2) ==> ffi_state_io_events
       (bvlSem_state_ffi
     s1) <<= ffi_state_io_events (bvlSem_state_ffi s2)`,
  CHEAT_TAC);;

(* [local] *)
let do_app_inc_clock = prove
 (`bvlSem_do_app op vs (bvlProps_inc_clock x y) =
    map_result (\(v,s). (v,bvlSem_state_clock_fupd (K (x +
      bvlSem_state_clock y)) s)) I (bvlSem_do_app op vs y)`,
  CHEAT_TAC);;

(* [local] *)
let dec_clock_1_inc_clock = prove
 (`~(x = 0) ==> bvlSem_dec_clock 1 (bvlProps_inc_clock x s) =
  bvlProps_inc_clock (x - 1) s`,
  CHEAT_TAC);;

(* [local] *)
let dec_clock_1_inc_clock2 = prove
 (`~(bvlSem_state_clock
     s = 0) ==> bvlSem_dec_clock 1 (bvlProps_inc_clock x s) =
       bvlProps_inc_clock x (bvlSem_dec_clock 1 s)`,
  CHEAT_TAC);;

(* [local] *)
let dec_clock_inc_clock = prove
 (`~(bvlSem_state_clock s < n) ==> bvlSem_dec_clock n (bvlProps_inc_clock x
  s) = bvlProps_inc_clock x (bvlSem_dec_clock n s)`,
  CHEAT_TAC);;

let evaluate_add_to_clock_io_events_mono = prove
 (`!exps env s extra. ffi_state_io_events (bvlSem_state_ffi
    (SND (bvlSem_evaluate (exps,env,s)))) <<= ffi_state_io_events
      (bvlSem_state_ffi
    (SND (bvlSem_evaluate (exps,env,bvlProps_inc_clock extra s))))`,
  CHEAT_TAC);;

(* [local] *)
let take_drop_lem = prove
 (`!skip env.
     skip < LENGTH env /\
     skip + SUC n <= LENGTH env /\ ~(DROP skip env = []) ==> CONS (EL skip
       env) (TAKE n (DROP (1 + skip) env)) = TAKE (n + 1) (DROP skip env)`,
  CHEAT_TAC);;

let evaluate_genlist_vars = prove
 (`!skip env n st.
    n + skip <= LENGTH env ==>
    bvlSem_evaluate (list_of_seq (\arg. bvl_Var (arg + skip)) n,env,st) =
    (Rval (TAKE n (DROP skip env)),st)`,
  CHEAT_TAC);;

let evaluate_var_reverse = prove
 (`!xs env ys (st:('c,'ffi)bvlSem_state).
   bvlSem_evaluate (MAP bvl_Var xs,env,st) = (Rval ys,st) ==>
   bvlSem_evaluate (REVERSE (MAP bvl_Var xs),env,st) = (Rval (REVERSE
     ys),st)`,
  CHEAT_TAC);;

let evaluate_genlist_vars_rev = prove
 (`!skip env n st.
     n + skip <= LENGTH env ==>
     bvlSem_evaluate (REVERSE (list_of_seq (\arg. bvl_Var (arg + skip))
       n),env,st) =
     (Rval (REVERSE (TAKE n (DROP skip env))),st)`,
  CHEAT_TAC);;

(* [local] *)
let do_build_SUBSET = prove
 (`!m n parts' refs q rs.
     bvlSem_do_build m n parts' refs = (q,rs) ==> FDOM refs SUBSET FDOM rs`,
  CHEAT_TAC);;

let do_app_refs_SUBSET = prove
 (`(bvlSem_do_app op a r = Rval (q,t)) ==> FDOM (bvlSem_state_refs r) SUBSET
  FDOM (bvlSem_state_refs t)`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_refs_SUBSET_lemma = prove
 (`!xs env s. FDOM (bvlSem_state_refs s) SUBSET FDOM (bvlSem_state_refs (SND
  (bvlSem_evaluate (xs,env,s))))`,
  CHEAT_TAC);;

let evaluate_refs_SUBSET = prove
 (`(bvlSem_evaluate (xs,env,s) = (res,t)) ==> FDOM (bvlSem_state_refs s)
  SUBSET FDOM (bvlSem_state_refs t)`,
  CHEAT_TAC);;

let bvlProps_get_vars_def,bvlProps_get_vars_ind = define_rec
  `(bvlProps_get_vars [] env = SOME []) /\
   (bvlProps_get_vars (CONS n ns) env =
         if n < LENGTH env then
           (match bvlProps_get_vars ns env with NONE -> NONE
            | SOME vs -> SOME (CONS (EL n env) vs))
         else NONE)`;;

let isVar_def = new_definition
  `isVar x1 =
     match x1 with
       ((bvl_Var n):bvl_exp) -> T
     | _ -> F`;;

let destVar_def = define_general
  `(destVar ((bvl_Var n):bvl_exp) = n)`;;

let evaluate_Var_list = prove
 (`!l. ALL isVar l ==>
       (bvlSem_evaluate (l,env,s) = (Rerr (Rabort Rtype_error),s)) \/
       (?vs. (bvlSem_evaluate (l,env,s) = (Rval vs,s)) /\
            (bvlProps_get_vars (MAP destVar l) env = SOME vs) /\
            (LENGTH vs = LENGTH l))`,
  CHEAT_TAC);;

make_size "bvl_exp";;
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 bvlPropsScript.sml:836-840: the tactic that proves the termination *)
let bVarBound_def,bVarBound_ind = define_wf
  `MEASURE (list_size bvl_exp_size o SND)`
  `(bVarBound n [] <=> T) /\
   (bVarBound n (CONS (x:bvl_exp) (CONS y xs)) <=>
         bVarBound n [x] /\ bVarBound n (CONS y xs)) /\
   (bVarBound n [bvl_Var v] <=> v < n) /\
   (bVarBound n [bvl_If x1 x2 x3] <=>
         bVarBound n [x1] /\ bVarBound n [x2] /\ bVarBound n [x3]) /\
   (bVarBound n [bvl_Let xs x2] <=>
         bVarBound n xs /\ bVarBound (n + LENGTH xs) [x2]) /\
   (bVarBound n [bvl_Raise x1] <=> bVarBound n [x1]) /\
   (bVarBound n [bvl_Tick x1] <=> bVarBound n [x1]) /\
   (bVarBound n [bvl_Op op xs] <=> bVarBound n xs) /\
   (bVarBound n [bvl_Force loc v] <=> v < n) /\
   (bVarBound n [bvl_Handle x1 x2] <=>
         bVarBound n [x1] /\ bVarBound (n + 1) [x2]) /\
   (bVarBound n [bvl_Call ticks dest xs] <=> bVarBound n xs)`;;
add_simp bVarBound_def;;

(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 bvlPropsScript.sml:858-862: the tactic that proves the termination *)
let bEvery_def,bEvery_ind = define_wf
  `MEASURE (list_size bvl_exp_size o SND)`
  `(bEvery P [] <=> T) /\
   (bEvery P (CONS (x:bvl_exp) (CONS y xs)) <=>
         bEvery P [x] /\ bEvery P (CONS y xs)) /\
   (bEvery P [bvl_Var v] <=> P ((bvl_Var v:bvl_exp))) /\
   (bEvery P [bvl_If x1 x2 x3] <=> P ((bvl_If x1 x2 x3:bvl_exp)) /\
         bEvery P [x1] /\ bEvery P [x2] /\ bEvery P [x3]) /\
   (bEvery P [bvl_Let xs x2] <=> P ((bvl_Let xs x2:bvl_exp)) /\
         bEvery P xs /\ bEvery P [x2]) /\
   (bEvery P [bvl_Raise x1] <=> P ((bvl_Raise x1:bvl_exp)) /\ bEvery P [x1]) /\
   (bEvery P [bvl_Tick x1] <=> P ((bvl_Tick x1:bvl_exp)) /\ bEvery P [x1]) /\
   (bEvery P [bvl_Force m n] <=> P ((bvl_Force m n:bvl_exp))) /\
   (bEvery P [bvl_Op op xs] <=> P ((bvl_Op op xs:bvl_exp)) /\ bEvery P xs) /\
   (bEvery P [bvl_Handle x1 x2] <=> P ((bvl_Handle x1 x2:bvl_exp)) /\
         bEvery P [x1] /\ bEvery P [x2]) /\
   (bEvery P [bvl_Call ticks dest xs] <=> P ((bvl_Call ticks dest
    xs:bvl_exp)) /\ bEvery P xs)`;;
add_simp bEvery_def;;

let bVarBound_EVERY = prove
 (`!ls. bVarBound P ls <=> ALL (\e. bVarBound P [e]) ls`,
  CHEAT_TAC);;

let bEvery_EVERY = prove
 (`!ls. bEvery P ls <=> ALL (\e. bEvery P [e]) ls`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE flat_exp_size
   which is not one that HOL Light takes here; the one
   below is what the port found for it *)
(* HOL4 bvlPropsScript.sml:888-895: the tactic that proves the termination *)
let bvlProps_get_code_labels_def,bvlProps_get_code_labels_ind = define_wf
  `MEASURE (\x0. bvl_exp_size x0)`
  `(bvlProps_get_code_labels (bvl_Var _) = {}) /\
   (bvlProps_get_code_labels (bvl_If e1 e2 e3) = bvlProps_get_code_labels
    e1 UNION bvlProps_get_code_labels e2 UNION bvlProps_get_code_labels e3) /\
   (bvlProps_get_code_labels (bvl_Let es e) = UNIONS (set_of_list (MAP
    bvlProps_get_code_labels es)) UNION bvlProps_get_code_labels e) /\
   (bvlProps_get_code_labels (bvl_Raise e) = bvlProps_get_code_labels e) /\
   (bvlProps_get_code_labels (bvl_Handle e1 e2) = bvlProps_get_code_labels
    e1 UNION bvlProps_get_code_labels e2) /\
   (bvlProps_get_code_labels (bvl_Tick e) = bvlProps_get_code_labels e) /\
   (bvlProps_get_code_labels (bvl_Force loc v) = {loc}) /\
   (bvlProps_get_code_labels (bvl_Call _ d es) = (match d with NONE -> {} |
    SOME n -> {n}) UNION UNIONS (set_of_list (MAP bvlProps_get_code_labels
    es))) /\
   (bvlProps_get_code_labels (bvl_Op op es) = assign_get_code_label op
    UNION UNIONS (set_of_list (MAP bvlProps_get_code_labels es)))`;;

(* HOL4 bvlPropsScript.sml:897-898: HOL4 computes this statement *)
(* get_code_labels_def[compute,allow_rebind] *)
let bvlProps_get_code_labels_def = prove
 (`bvlProps_get_code_labels (bvl_Var (v0:num)) = EMPTY
  /\ bvlProps_get_code_labels (bvl_If (e1:bvl_exp) (e2:bvl_exp) (e3:bvl_exp))
  = bvlProps_get_code_labels e1 UNION bvlProps_get_code_labels e2 UNION
  bvlProps_get_code_labels e3 /\ bvlProps_get_code_labels (bvl_Let
  (es:bvl_exp list) (e:bvl_exp)) = UNIONS (set_of_list (MAP
  bvlProps_get_code_labels es)) UNION bvlProps_get_code_labels e
  /\ bvlProps_get_code_labels (bvl_Raise e) = bvlProps_get_code_labels e
  /\ bvlProps_get_code_labels (bvl_Handle e1 e2) = bvlProps_get_code_labels
  e1 UNION bvlProps_get_code_labels e2 /\ bvlProps_get_code_labels (bvl_Tick
  e) = bvlProps_get_code_labels e /\ bvlProps_get_code_labels (bvl_Force
  (loc:num) (v:num)) = loc INSERT EMPTY /\ bvlProps_get_code_labels (bvl_Call
  (v1:num) (d:num option) es) = (match d with NONE -> EMPTY | SOME n -> n
  INSERT EMPTY) UNION UNIONS (set_of_list (MAP bvlProps_get_code_labels es))
  /\ bvlProps_get_code_labels (bvl_Op (op:clos_op) es) =
  assign_get_code_label op UNION UNIONS (set_of_list (MAP
  bvlProps_get_code_labels es))`,
  CHEAT_TAC);;
add_simp bvlProps_get_code_labels_def;;

let mk_tick_code_labels = prove
 (`!n x. bvlProps_get_code_labels (mk_tick n x) = bvlProps_get_code_labels x`,
  CHEAT_TAC);;
add_simp mk_tick_code_labels;;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["exps";
   "parts"];;

(* and the interface *)
let _ = unhide_overloads ();;
