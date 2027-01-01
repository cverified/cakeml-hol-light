(* ======================================================== *)
(*  arm8_target: ported from HOL4's
    compiler/encoders/arm8/arm8_targetScript.sml
    A definition theory, with 18 definitions and 5 theorems.  Needed
    by 9 files of the port.  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for ARMv8.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "compiler/encoders/asm/asmSem.ml";;
needs "lib/alignment.ml";;
needs "lib/arm8.ml";;
needs "lib/bitstring.ml";;
needs "lib/integer_word.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "arm8_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: arm8_step arithmetic words *)

(* HOL4 arm8_targetScript.sml:10: ML code, not ported *)

(* --- The next-state function --- *)

let arm8_next_def = new_definition
  `arm8_next = THE o arm8_NextStateARM8`;;

(* --- Valid ARMv8 states --- *)

let arm8_ok_def = new_definition
  `arm8_ok ms <=>
   (arm8_ProcState_EL (arm8_state_PSTATE ms) = (n2w 0)) /\
   ~(arm8_SCTLRType_E0E (arm8_state_SCTLR_EL1 ms)) /\ ~(arm8_SCTLRType_SA0
     (arm8_state_SCTLR_EL1 ms)) /\
   ~(arm8_TCR_EL1_TBI1 (arm8_state_TCR_EL1 ms)) /\ ~(arm8_TCR_EL1_TBI0
     (arm8_state_TCR_EL1 ms)) /\
   (arm8_state_exception ms = arm8_NoException) /\ alignment_aligned 2
     (arm8_state_PC ms)`;;

(* --- Encode ASM instructions to ARM bytes. --- *)

let arm8_encode_fail_def = new_definition
  `arm8_encode_fail = [arm8_NoOperation]`;;

let arm8_encode_def = new_definition
  `arm8_encode i =
   match arm8_Encode i with
      arm8_ARM8 w -> [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]
    | _ -> [(n2w 0); (n2w 0); (n2w 0); (n2w 0)]:word8 list`;;

let bop_enc_def = define_cases
  `(bop_enc asm_And = arm8_LogicalOp_AND) /\
   (bop_enc asm_Or = arm8_LogicalOp_ORR) /\
   (bop_enc asm_Xor = arm8_LogicalOp_EOR)`;;

let cmp_cond_def = define_cases
  `(cmp_cond asm_Less = ((n2w 0b1011):word4)) /\
   (cmp_cond asm_Lower = (((n2w 0b0011)):word4)) /\
   (cmp_cond asm_Equal = (((n2w 0b0000)):word4)) /\
   (cmp_cond asm_Test = (((n2w 0b0000)):word4)) /\
   (cmp_cond asm_NotLess = (((n2w 0b1010)):word4)) /\
   (cmp_cond asm_NotLower = (((n2w 0b0010)):word4)) /\
   (cmp_cond asm_NotEqual = (((n2w 0b0001)):word4)) /\
   (cmp_cond asm_NotTest = (((n2w 0b0001)):word4))`;;

let arm8_shv_def = define_cases
  `(arm8_shv Lsl = arm8_ShiftType_LSL) /\
   (arm8_shv Lsr = arm8_ShiftType_LSR) /\
   (arm8_shv Asr = arm8_ShiftType_ASR) /\
   (arm8_shv Ror = arm8_ShiftType_ROR)`;;

let arm8_enc_mov_imm_def = new_definition
  `arm8_enc_mov_imm (i:word64) =
   if (i && (n2w 0xFFFFFFFFFFFF0000)) = (n2w 0) then
      SOME ((15 >< 0) i,((n2w 0):word2))
   else if (i && (n2w 0xFFFFFFFF0000FFFF)) = (n2w 0) then
      SOME ((31 >< 16) i,(n2w 1))
   else if (i && (n2w 0xFFFF0000FFFFFFFF)) = (n2w 0) then
      SOME ((47 >< 32) i,(n2w 2))
   else if (i && (n2w 0x0000FFFFFFFFFFFF)) = (n2w 0) then
      SOME ((63 >< 48) i,(n2w 3))
   else NONE`;;

(* HOL4 arm8_targetScript.sml:79: the ML values that the definitions below
   antiquote *)

let arm8_load_store_ast_def = new_definition
  `arm8_load_store_ast ls r1 r2 a =
   let unsigned = ~(word_msb a) in
   if ~(a = sw2sw ((8 >< 0) a:word9)) /\
      (unsigned ==> ~(a = w2w ((11 >< 0) (a >>> 3):word12) << 3)) then
     let (b,c) = (if unsigned then (a - (n2w 0xFF),(n2w 0xFF)) else (--a -
       (n2w 0x100),--(n2w 0x100))) in
       [arm8_Data (arm8_AddSubImmediate_64 ((n2w 1),~unsigned,F,b,n2w
         r2,((n2w 26):word5)));
        arm8_LoadStore
          (arm8_LoadStoreImmediate_64
             ((n2w 3),F,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,c,
              ((n2w 26):word5),n2w r1))]
   else [arm8_LoadStore
        (arm8_LoadStoreImmediate_64
           ((n2w 3),F,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,a,
            n2w r2,n2w r1))]`;;

let arm8_load_store_ast32_def = new_definition
  `arm8_load_store_ast32 ls r1 r2 a =
   let unsigned = ~(word_msb a) in
   if ~(a = sw2sw ((8 >< 0) a:word9)) /\
      (unsigned ==> ~(a = w2w ((11 >< 0) (a >>> 2):word12) << 2)) then
     let (b,c) = (if unsigned then (a - (n2w 0xFF),(n2w 0xFF)) else (--a -
       (n2w 0x100),--(n2w 0x100))) in
       [arm8_Data (arm8_AddSubImmediate_64 ((n2w 1),~unsigned,F,b,n2w
         r2,((n2w 26):word5)));
        arm8_LoadStore
          (arm8_LoadStoreImmediate_32
             ((n2w 2),T,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,c,
              ((n2w 26):word5),n2w r1))]
   else [arm8_LoadStore
        (arm8_LoadStoreImmediate_32
           ((n2w 2),T,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,a,
            n2w r2,n2w r1))]`;;

let arm8_load_store_ast16_def = new_definition
  `arm8_load_store_ast16 ls r1 r2 a =
   let unsigned = ~(word_msb a) in
   if ~(a = sw2sw ((8 >< 0) a:word9)) /\
      (unsigned ==> ~(a = w2w ((11 >< 0) (a >>> 1):word12) << 1)) then
     let (b,c) = (if unsigned then (a - (n2w 0xFF),(n2w 0xFF)) else (--a -
       (n2w 0x100),--(n2w 0x100))) in
       [arm8_Data (arm8_AddSubImmediate_64 ((n2w 1),~unsigned,F,b,n2w
         r2,((n2w 26):word5)));
        arm8_LoadStore
          (arm8_LoadStoreImmediate_16
             ((n2w 1),T,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,c,
              ((n2w 26):word5),n2w r1))]
   else [arm8_LoadStore
        (arm8_LoadStoreImmediate_16
           ((n2w 1),T,ls,arm8_AccType_NORMAL,F,F,F,F,F,unsigned,a,
            n2w r2,n2w r1))]`;;

let arm8_ast_def = new_definition
  `arm8_ast x1 =
     match x1 with
       asm_Inst asm_Skip -> [arm8_NoOperation]
     | asm_Inst (asm_Const r i) ->
         (match arm8_enc_mov_imm i with
            SOME (imm16,hw) ->
              [arm8_Data (arm8_MoveWide_64 ((n2w
                1),arm8_MoveWideOp_Z,hw,imm16,n2w r))]
          | NONE ->
             (match arm8_enc_mov_imm (word_not i) with
                  SOME (imm16,hw) ->
                     [arm8_Data (arm8_MoveWide_64 ((n2w
                       1),arm8_MoveWideOp_N,hw,imm16,n2w r))]
               | NONE ->
                   if IS_SOME (arm8_EncodeBitMask i) then
                     [arm8_Data (arm8_LogicalImmediate_64
                              ((n2w 1),arm8_LogicalOp_ORR,F,i,(n2w 0x1F),n2w
                                r))]
                   else [arm8_Data (arm8_MoveWide_64
                              ((n2w 1),arm8_MoveWideOp_K,(n2w 0),(15 >< 0)
                                i,n2w r));
                      arm8_Data (arm8_MoveWide_64
                              ((n2w 1),arm8_MoveWideOp_K,(n2w 1),(31 >< 16)
                                i,n2w r));
                      arm8_Data (arm8_MoveWide_64
                              ((n2w 1),arm8_MoveWideOp_K,(n2w 2),(47 >< 32)
                                i,n2w r));
                      arm8_Data (arm8_MoveWide_64
                              ((n2w 1),arm8_MoveWideOp_K,(n2w 3),(63 >< 48)
                                i,n2w r))]))
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
         [arm8_Data
           (match bop with
               asm_Add -> arm8_AddSubShiftedRegister_64
                        ((n2w 1),F,F,arm8_ShiftType_LSL,n2w r3,(n2w 0),n2w
                          r2,n2w r1)
             | asm_Sub -> arm8_AddSubShiftedRegister_64
                        ((n2w 1),T,F,arm8_ShiftType_LSL,n2w r3,(n2w 0),n2w
                          r2,n2w r1)
             | x -> arm8_LogicalShiftedRegister_64
                        ((n2w 1),bop_enc x,F,F,arm8_ShiftType_LSL,0,
                         n2w r3,n2w r2,n2w r1))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Imm i))) ->
         [arm8_Data
           (match bop with
               asm_Add -> arm8_AddSubImmediate_64 ((n2w 1),F,F,i,n2w r2,n2w
                 r1)
             | asm_Sub -> arm8_AddSubImmediate_64 ((n2w 1),T,F,i,n2w r2,n2w
               r1)
             | asm_Xor -> if i = --(n2w 1) then
                        arm8_LogicalShiftedRegister_64
                          ((n2w
                            1),arm8_LogicalOp_ORR,T,F,arm8_ShiftType_LSL,0,n2w
                            r2,(n2w 31),
                           n2w r1)
                      else arm8_LogicalImmediate_64
                          ((n2w 1),arm8_LogicalOp_EOR,F,i,n2w r2,n2w r1)
             | x -> arm8_LogicalImmediate_64 ((n2w 1),bop_enc x,F,i,n2w
               r2,n2w r1))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Imm i))) ->
         (let n = w2n i in
         match sh with
            Lsl -> (let i = (n2w n:word6) in
                    let r = --i and s = (n2w 63) - i in
                       match arm8_DecodeBitMasks ((n2w 1),s,r,F) with
                          SOME (wmask,tmask) ->
                            [arm8_Data
                              (arm8_BitfieldMove_64
                              ((n2w 1),T,F,wmask,tmask,w2n r,w2n s,n2w r2,
                              n2w r1))]
                        | NONE -> arm8_encode_fail)
          | Ror -> [arm8_Data (arm8_ExtractRegister_64 ((n2w 1),n2w n,n2w
            r2,n2w r2,n2w r1))]
          | x -> (match arm8_DecodeBitMasks ((n2w 1),(n2w 63),n2w n,F) with
                     SOME (wmask,tmask) ->
                        [arm8_Data
                          (arm8_BitfieldMove_64
                            ((n2w 1),T,(x = Asr),wmask,tmask,n,63,n2w r2,n2w
                              r1))]
                   | NONE -> arm8_encode_fail))
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Reg r))) ->
         [arm8_Data (arm8_Shift_64 ((n2w 1),arm8_shv sh,n2w r,n2w r2,n2w
           r1))]
     | asm_Inst (asm_Arith (asm_Div r1 r2 r3)) ->
         [arm8_Data (arm8_Division_64 ((n2w 1),F,n2w r3,n2w r2,n2w r1))]
     | asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 r4)) ->
         [arm8_Data (arm8_MultiplyHigh (F,n2w r4,n2w r3,n2w r1));
          arm8_Data (arm8_MultiplyAddSub_64 ((n2w 1),F,n2w r4,(n2w 31),n2w
            r3,n2w r2))]
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ _)) -> arm8_encode_fail
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
         [arm8_Data (arm8_AddSubImmediate_64 ((n2w 1),T,T,(n2w 0),n2w
           r4,(n2w 0x1F)));
          arm8_Data (arm8_ConditionalCompareImmediate_64
                  ((n2w 1),F,(n2w 0),(n2w 0),(F,F,T,F),n2w r2));
          arm8_Data (arm8_AddSubCarry_64 ((n2w 1),F,T,n2w r3,n2w r2,n2w
            r1));
          arm8_Data (arm8_MoveWide_64 ((n2w 1),arm8_MoveWideOp_Z,(n2w
            0),(n2w 0),n2w r4));
          arm8_Data (arm8_AddSubCarry_64 ((n2w 1),F,F,(n2w 31),n2w r4,n2w
            r4))]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)) ->
         [arm8_Data (arm8_AddSubShiftedRegister_64
                  ((n2w 1),F,T,arm8_ShiftType_LSL,n2w r3,(n2w 0),n2w r2,n2w
                    r1));
          arm8_Data (arm8_ConditionalSelect_64 ((n2w 1),F,T,(n2w 7),(n2w
            31),(n2w 31),n2w r4))]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) ->
         [arm8_Data (arm8_AddSubShiftedRegister_64
                  ((n2w 1),T,T,arm8_ShiftType_LSL,n2w r3,(n2w 0),n2w r2,n2w
                    r1));
          arm8_Data (arm8_ConditionalSelect_64 ((n2w 1),F,T,(n2w 7),(n2w
            31),(n2w 31),n2w r4))]
     | asm_Inst (asm_Mem asm_Load r1 (Addr r2 a)) ->
         arm8_load_store_ast arm8_MemOp_LOAD r1 r2 a
     | asm_Inst (asm_Mem asm_Load32 r1 (Addr r2 a)) ->
       arm8_load_store_ast32 arm8_MemOp_LOAD r1 r2 a
     | asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 a)) ->
       arm8_load_store_ast16 arm8_MemOp_LOAD r1 r2 a
     | asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 a)) ->
         [arm8_LoadStore
            (arm8_LoadStoreImmediate_8
               ((n2w
                 0),F,arm8_MemOp_LOAD,arm8_AccType_NORMAL,F,F,F,F,F,~(word_msb
                 a),
                a,n2w r2,n2w r1))]
     | asm_Inst (asm_Mem asm_Store r1 (Addr r2 a)) ->
         arm8_load_store_ast arm8_MemOp_STORE r1 r2 a
     | asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 a)) ->
       arm8_load_store_ast32 arm8_MemOp_STORE r1 r2 a
     | asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 a)) ->
       arm8_load_store_ast16 arm8_MemOp_STORE r1 r2 a
     | asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 a)) ->
         [arm8_LoadStore
            (arm8_LoadStoreImmediate_8
               ((n2w
                 0),F,arm8_MemOp_STORE,arm8_AccType_NORMAL,F,F,F,F,F,~(word_msb
                 a),
                a,n2w r2,n2w r1))]
     | asm_Inst (asm_FP _) -> arm8_encode_fail
     | asm_Jump a ->
         [arm8_Branch (arm8_BranchImmediate (a,arm8_BranchType_JMP))]
     | asm_JumpCmp cmp r1 (asm_Reg r2) a ->
         [arm8_Data (if is_test cmp then
                   arm8_LogicalShiftedRegister_64
                      ((n2w 1),arm8_LogicalOp_AND,F,T,arm8_ShiftType_LSL,0,
                       n2w r2,n2w r1,(n2w 0x1F))
                else arm8_AddSubShiftedRegister_64
                      ((n2w 1),T,T,arm8_ShiftType_LSL,n2w r2,(n2w 0),n2w
                        r1,(n2w 0x1F)));
          arm8_Branch (arm8_BranchConditional (a - (n2w 4),cmp_cond cmp))]
     | asm_JumpCmp cmp r (asm_Imm i) a ->
         [arm8_Data (if is_test cmp then
                   arm8_LogicalImmediate_64
                      ((n2w 1),arm8_LogicalOp_AND,T,i,n2w r,(n2w 0x1F))
                else arm8_AddSubImmediate_64 ((n2w 1),T,T,i,n2w r,(n2w
                  0x1F)));
          arm8_Branch (arm8_BranchConditional (a - (n2w 4),cmp_cond cmp))]
     | asm_Call a ->
         [arm8_Branch (arm8_BranchImmediate (a,arm8_BranchType_CALL))]
     | asm_JumpReg r ->
         [arm8_Branch (arm8_BranchRegister (n2w r,arm8_BranchType_JMP))]
     | asm_Loc r i ->
         if sw2sw (word_L:word20) <= i /\ i <= sw2sw (word_H:word20) then
           [arm8_Address (F,i,n2w r)]
         else [
           arm8_Address (F,(n2w 0),n2w r);
           arm8_Data (arm8_MoveWide_64
                   ((n2w 1),arm8_MoveWideOp_K,(n2w 0),(15 >< 0) i,((n2w
                     26):word5)));
           arm8_Data (arm8_MoveWide_64
                   ((n2w 1),arm8_MoveWideOp_K,(n2w 1),(31 >< 16) i,((n2w
                     26):word5)));
           arm8_Data (arm8_MoveWide_64
                   ((n2w 1),arm8_MoveWideOp_K,(n2w 2),(47 >< 32) i,((n2w
                     26):word5)));
           arm8_Data (arm8_MoveWide_64
                   ((n2w 1),arm8_MoveWideOp_K,(n2w 3),(63 >< 48) i,((n2w
                     26):word5)));
           arm8_Data (arm8_AddSubShiftedRegister_64
                   ((n2w 1),F,F,arm8_ShiftType_LSL,((n2w 26):word5),(n2w
                     0),n2w r,n2w r))]`;;

let arm8_enc_def = new_definition
  `arm8_enc = (\l. LIST_BIND l arm8_encode) o arm8_ast`;;

(* --- Configuration for ARMv8 --- *)

(* HOL4 arm8_targetScript.sml:297-302: the ML values that the definitions
   below antiquote *)

(* HOL4 arm8_targetScript.sml:304-309: the ML values that the definitions
   below antiquote *)

let valid_immediate_def = new_definition
  `arm8_target_valid_immediate (c:asm_binop+cmp) (i:word64) =
   if c IN {INL asm_Add,INL asm_Sub,
            INR asm_Less,INR asm_Lower,INR asm_Equal,
            INR asm_NotLess,INR asm_NotLower,INR asm_NotEqual} then
      ((word_not (n2w 0xFFF) && i) = (n2w 0)) \/ ((word_not (n2w 0xFFF000)
        && i) = (n2w 0))
   else IS_SOME (arm8_EncodeBitMask i)`;;

let arm8_config_def = new_definition
  `arm8_config =
   mk_asm_config ARMv8 arm8_enc F 2 (SOME 30) [18; 26; 31] 32 0 F
     arm8_target_valid_immediate ((--(w2w (word_T:word12):word64) + (sw2sw
     (word_L:word9):word64)),((w2w (word_T:word12):word64) + (sw2sw
     (word_H:word9):word64))) ((--(w2w (word_T:word12):word64) + (sw2sw
     (word_L:word9):word64)),((w2w (word_T:word12):word64) + (sw2sw
     (word_H:word9):word64))) ((sw2sw (word_L:word9):word64),(w2w
     (word_T:word12):word64)) ((sw2sw (word_L:word28):word64),(sw2sw
     (word_H:word28):word64)) ((sw2sw (word_L:21 word) + ((n2w
     4):word64)),(sw2sw (word_H:21 word) + ((n2w 4):word64))) ((sw2sw
     (word_L:word32):word64),(sw2sw (word_H:word32):word64))
   // register x18 is reserved on some platforms, e.g., Apple platforms`;;

let arm8_proj_def = new_definition
  `arm8_proj d s =
   (arm8_state_PSTATE s,arm8_state_SCTLR_EL1 s,arm8_state_TCR_EL1
     s,arm8_state_exception s,arm8_state_REG s,fun2set (arm8_state_MEM
     s,d),arm8_state_PC
    s)`;;

let arm8_target_def = new_definition
  `arm8_target =
   mk_target arm8_config arm8_next arm8_state_PC (\s. arm8_state_REG s o
     n2w) (target_get_fp_reg ARB) arm8_state_MEM arm8_ok arm8_proj`;;

(* HOL4 arm8_targetScript.sml:361-364: ML code, not ported *)

(* HOL4 arm8_targetScript.sml:366-367: HOL4 computes this statement *)
let arm8_config = prove
 (`asm_config_ISA arm8_config = ARMv8 /\ asm_config_encode arm8_config =
  arm8_enc /\ (asm_config_big_endian arm8_config <=> F)
  /\ asm_config_code_alignment arm8_config = 2 /\ asm_config_link_reg
  arm8_config = SOME 30 /\ asm_config_avoid_regs arm8_config = [18; 26; 31]
  /\ asm_config_reg_count arm8_config = 32 /\ asm_config_fp_reg_count
  arm8_config = 0 /\ (asm_config_two_reg_arith arm8_config <=> F)
  /\ asm_config_valid_imm arm8_config = arm8_target_valid_immediate
  /\ asm_config_addr_offset arm8_config = (n2w 18446744073709547265,n2w 4350)
  /\ asm_config_hw_offset arm8_config = (n2w 18446744073709547265,n2w 4350)
  /\ asm_config_byte_offset arm8_config = (n2w 18446744073709551360,n2w 4095)
  /\ asm_config_jump_offset arm8_config = (n2w 18446744073575333888,n2w
  134217727) /\ asm_config_cjump_offset arm8_config = (n2w
  18446744073708503044,n2w 1048579) /\ asm_config_loc_offset arm8_config =
  (n2w 18446744071562067968,n2w 2147483647)`,
  CHEAT_TAC);;
(* HOL4 arm8_targetScript.sml:368-369: HOL4 computes this statement *)
let arm8_asm_ok = prove
 (`(asm_ok (asm_Inst asm_Skip) arm8_config <=> T) /\ (asm_ok (asm_Inst
  (asm_Const (r:num) (w:64 word))) arm8_config <=> r < 32 /\ ~(r = 18) /\ ~(r
  = 26) /\ ~(r = 31)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop
  (b:asm_binop) (r1:num) (r2:num) (asm_Reg (r3:num))))) arm8_config <=> (r1 <
  32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18)
  /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ r3 < 32 /\ ~(r3 = 18) /\ ~(r3 = 26) /\ ~(r3
  = 31)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop b r1 r2 (asm_Imm w))))
  arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2
  < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ (b = asm_Xor /\ w =
  --(n2w 1) \/ arm8_target_valid_immediate (INL b) w)) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_Shift (s:ast_shift) r1 r2 (n:64 asm_reg_imm)))) arm8_config
  <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2
  = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ (match n with asm_Reg r -> r < 32
  /\ ~(r = 18) /\ ~(r = 26) /\ ~(r = 31) | asm_Imm i -> ((i:64 word) = n2w 0
  ==> s = Lsl) /\ w2n i < 64)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Div r1 r2
  r3))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31))
  /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ r3 < 32 /\ ~(r3 =
  18) /\ ~(r3 = 26) /\ ~(r3 = 31)) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_LongMul r1 r2 r3 (r4:num)))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18)
  /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26)
  /\ ~(r2 = 31)) /\ (r3 < 32 /\ ~(r3 = 18) /\ ~(r3 = 26) /\ ~(r3 = 31))
  /\ (r4 < 32 /\ ~(r4 = 18) /\ ~(r4 = 26) /\ ~(r4 = 31)) /\ ~(r1 = r3)
  /\ ~(r1 = r4)) /\ (asm_ok (asm_Inst (asm_Arith (asm_LongDiv r1 r2 r3 r4
  (r5:num)))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_AddCarry r1 r2 r3 r4))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1
  = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31))
  /\ (r3 < 32 /\ ~(r3 = 18) /\ ~(r3 = 26) /\ ~(r3 = 31)) /\ r4 < 32 /\ ~(r4 =
  18) /\ ~(r4 = 26) /\ ~(r4 = 31)) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_AddOverflow r1 r2 r3 r4))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18)
  /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26)
  /\ ~(r2 = 31)) /\ (r3 < 32 /\ ~(r3 = 18) /\ ~(r3 = 26) /\ ~(r3 = 31)) /\ r4
  < 32 /\ ~(r4 = 18) /\ ~(r4 = 26) /\ ~(r4 = 31)) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_SubOverflow r1 r2 r3 r4))) arm8_config <=> (r1 < 32 /\ ~(r1
  = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26)
  /\ ~(r2 = 31)) /\ (r3 < 32 /\ ~(r3 = 18) /\ ~(r3 = 26) /\ ~(r3 = 31)) /\ r4
  < 32 /\ ~(r4 = 18) /\ ~(r4 = 26) /\ ~(r4 = 31)) /\ (asm_ok (asm_Inst
  (asm_Mem asm_Load r1 (Addr r2 w))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18)
  /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26)
  /\ ~(r2 = 31)) /\ n2w 18446744073709547265 <= w /\ w <= n2w 4350)
  /\ (asm_ok (asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 w))) arm8_config <=>
  (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 =
  18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ n2w 18446744073709551360 <= w /\ w <=
  n2w 4095) /\ (asm_ok (asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 w)))
  arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2
  < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ n2w 18446744073709547265
  <= w /\ w <= n2w 4350) /\ (asm_ok (asm_Inst (asm_Mem asm_Load32 r1 (Addr r2
  w))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31))
  /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ n2w
  18446744073709547265 <= w /\ w <= n2w 4350) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Store r1 (Addr r2 w))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 =
  26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31))
  /\ n2w 18446744073709547265 <= w /\ w <= n2w 4350) /\ (asm_ok (asm_Inst
  (asm_Mem asm_Store8 r1 (Addr r2 w))) arm8_config <=> (r1 < 32 /\ ~(r1 = 18)
  /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26)
  /\ ~(r2 = 31)) /\ n2w 18446744073709551360 <= w /\ w <= n2w 4095)
  /\ (asm_ok (asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 w))) arm8_config <=>
  (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2 < 32 /\ ~(r2 =
  18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ n2w 18446744073709547265 <= w /\ w <=
  n2w 4350) /\ (asm_ok (asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 w)))
  arm8_config <=> (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31)) /\ (r2
  < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31)) /\ n2w 18446744073709547265
  <= w /\ w <= n2w 4350) /\ (asm_ok (asm_Inst (asm_FP (FPLess r (d1:num)
  (d2:num)))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPLessEqual r
  d1 d2))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPEqual r d1
  d2))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMov d1 d2)))
  arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMovToReg r1 r2
  (d:num)))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMovFromReg d
  r1 r2))) arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPToInt r d)))
  arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPFromInt d r)))
  arm8_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPAbs d1 d2))) arm8_config
  <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPNeg d1 d2))) arm8_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPSqrt d1 d2))) arm8_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPAdd d1 d2 (d3:num)))) arm8_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPSub d1 d2 d3))) arm8_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPMul d1 d2 d3))) arm8_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPDiv d1 d2 d3))) arm8_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPFma d1 d2 d3))) arm8_config <=> F) /\ (asm_ok
  (asm_Jump w) arm8_config <=> n2w 18446744073575333888 <= w /\ w <= n2w
  134217727 /\ alignment_aligned 2 w) /\ (asm_ok (asm_JumpCmp (x:cmp) r1
  (asm_Reg r2) w) arm8_config <=> (n2w 18446744073708503044 <= w /\ w <= n2w
  1048579 /\ alignment_aligned 2 w) /\ (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26)
  /\ ~(r1 = 31)) /\ r2 < 32 /\ ~(r2 = 18) /\ ~(r2 = 26) /\ ~(r2 = 31))
  /\ (asm_ok (asm_JumpCmp x r1 (asm_Imm i) w) arm8_config <=> (n2w
  18446744073708503044 <= w /\ w <= n2w 1048579 /\ alignment_aligned 2 w)
  /\ (r1 < 32 /\ ~(r1 = 18) /\ ~(r1 = 26) /\ ~(r1 = 31))
  /\ arm8_target_valid_immediate (INR x) i) /\ (asm_ok (asm_Call (r6:64
  word)) arm8_config <=> n2w 18446744073575333888 <= r6 /\ r6 <= n2w
  134217727 /\ alignment_aligned 2 r6) /\ (asm_ok (asm_JumpReg r) arm8_config
  <=> r < 32 /\ ~(r = 18) /\ ~(r = 26) /\ ~(r = 31)) /\ (asm_ok (asm_Loc r w)
  arm8_config <=> (r < 32 /\ ~(r = 18) /\ ~(r = 26) /\ ~(r = 31)) /\ n2w
  18446744071562067968 <= w /\ w <= n2w 2147483647 /\ alignment_aligned 2 w)`,
  CHEAT_TAC);;

(* lemmas used in bootstrap translation *)

let log2_def,log2_ind = define_guess
  `log2 n =
   if n < 2 then 0
   else (log2 (n DIV 2)) + 1`;;

let LOG2_log2 = prove
 (`!n. ~(n = 0) ==>
   log2 n = LOG2 n`,
  CHEAT_TAC);;

let hsb_compute = prove
 (`arm8_HighestSetBit (w:word7) =
   if w = (n2w 0) then -- &1 else w2i (n2w (log2 (w2n w)):word7)`,
  CHEAT_TAC);;

let v2w_Ones = prove
 (`((v2w (arm8_Ones n)):word6) = n2w (2 EXP n - 1)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
