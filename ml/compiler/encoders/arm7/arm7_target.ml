(* ======================================================== *)
(*  arm7_target: ported from HOL4's
    compiler/encoders/arm7/arm7_targetScript.sml
    A definition theory, with 14 definitions and 2 theorems.  Needed
    by arm7Prog.ml, arm7_config.ml and compiler.ml.  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for ARMv7.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "lib/alignment.ml";;
needs "lib/arm.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "arm7_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: arm_step *)

(* HOL4 arm7_targetScript.sml:10: ML code, not ported *)

(* --- The next-state function --- *)

let arm7_next_def = new_definition
  `arm7_next = THE o arm_NextStateARM`;;

(* --- Valid ARMv7 states --- *)

(* NOTE: The underlying model of ARM VFP does not cover all possible
         details, e.g. floating-point exceptions, treatement of NaNs and
         flushing to zero (non-IEEE operation). However, the model should
         adequately capture CakeML use cases, provided arm7_ok below holds.
*)


let arm7_ok_def = new_definition
  `arm7_ok ms <=>
   arm_GoodMode (arm_PSR_M (arm_state_CPSR ms)) /\ ~(arm_PSR_E
     (arm_state_CPSR ms)) /\ ~(arm_PSR_J (arm_state_CPSR ms)) /\ ~(arm_PSR_T
     (arm_state_CPSR ms)) /\
   (arm_FPSCR_RMode (arm_FP_FPSCR (arm_state_FP ms)) = (n2w 0)) /\
   // Rounding mode is TiesToEven
   ~(arm_FPSCR_FZ (arm_FP_FPSCR (arm_state_FP ms))) /\
   // Disable flush to zero
   ~(arm_FPSCR_IXE (arm_FP_FPSCR (arm_state_FP ms))) /\ ~(arm_FPSCR_UFE
     (arm_FP_FPSCR (arm_state_FP ms))) /\ ~(arm_FPSCR_OFE (arm_FP_FPSCR
     (arm_state_FP ms))) /\
   ~(arm_FPSCR_DZE (arm_FP_FPSCR (arm_state_FP ms))) /\ ~(arm_FPSCR_IOE
     (arm_FP_FPSCR (arm_state_FP ms))) /\
   (arm_state_Architecture
    // Disable FP exception traps
    // TODO: Potentially change to ARMv7_A
    ms = arm_ARMv7_R) /\ ~(arm_state_Extensions ms arm_Extension_Security)
      /\
   (arm_state_VFPExtension ms = arm_VFPv4) /\ (arm_state_exception ms =
     arm_NoException) /\
   alignment_aligned 2 (arm_state_REG ms arm_RName_PC)`;;

(* --- Encode ASM instructions to ARM bytes. --- *)

let arm7_encode_fail_def = new_definition
  `arm7_encode_fail = ([(n2w 0); (n2w 0); (n2w 0); (n2w 0)]:word8 list)`;;

let arm7_encode1_def = new_definition
  `arm7_encode1 c i =
   match arm_encode (c,i) with
      arm_ARM w ->
        ([(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]:word8 list)
    | _ -> arm7_encode_fail`;;

let arm7_encode_def = new_definition
  `arm7_encode = (\l. LIST_BIND l (UNCURRY arm7_encode1))`;;

(* HOL4 arm7_targetScript.sml:64: the overload enc, which the port expands *)

let arm7_bop_def = define_cases
  `(arm7_bop asm_Add = ((n2w 0b0100):word4)) /\
   (arm7_bop asm_Sub = (((n2w 0b0010)):word4)) /\
   (arm7_bop asm_And = (((n2w 0b0000)):word4)) /\
   (arm7_bop asm_Or = (((n2w 0b1100)):word4)) /\
   (arm7_bop asm_Xor = (((n2w 0b0001)):word4))`;;

let arm7_sh_def = define_cases
  `(arm7_sh Lsl = arm_SRType_LSL) /\
   (arm7_sh Lsr = arm_SRType_LSR) /\
   (arm7_sh Asr = arm_SRType_ASR) /\
   (arm7_sh Ror = arm_SRType_ROR)`;;

let arm7_cmp_def = define_cases
  `(arm7_cmp asm_Less = (((n2w 2),(n2w 0b1011)):word2#word4)) /\
   (arm7_cmp asm_Lower = ((((n2w 2),(n2w 0b0011))):word2#word4)) /\
   (arm7_cmp asm_Equal = ((((n2w 2),(n2w 0b0000))):word2#word4)) /\
   (arm7_cmp asm_Test = ((((n2w 0),(n2w 0b0000))):word2#word4)) /\
   (arm7_cmp asm_NotLess = ((((n2w 2),(n2w 0b1010))):word2#word4)) /\
   (arm7_cmp asm_NotLower = ((((n2w 2),(n2w 0b0010))):word2#word4)) /\
   (arm7_cmp asm_NotEqual = ((((n2w 2),(n2w 0b0001))):word2#word4)) /\
   (arm7_cmp asm_NotTest = ((((n2w 0),(n2w 0b0001))):word2#word4))`;;

let arm7_vfp_cmp_def = new_definition
  `arm7_vfp_cmp c n d1 d2 =
   arm7_encode
     [((((n2w 14):word4)),arm_VFP (arm_vcmp (T,n2w d1,SOME (n2w d2))));
      ((((n2w 14):word4)),arm_VFP (arm_vmrs (n2w 15)));
      (
       // move FPSCR flags to CPSR flags
       (((n2w 14):word4)),arm_Data (arm_Move (F,F,n2w n,(n2w 0))));
      (c,arm_Data (arm_Move (F,F,n2w n,(n2w 1))));
      ((((n2w 6):word4)),arm_Data (arm_Move (F,F,n2w n,(n2w 0))))]
   // unordered (d1 or d2 is a NaN)`;;

let arm7_enc_def = new_definition
  `arm7_enc x1 =
     match x1 with
       asm_Inst asm_Skip ->
         // >= ARMv6T2 has dedicated NOP but using MOV r0, r0 instead.
         (arm7_encode1 (((n2w 14):word4))) (arm_Data (arm_ShiftImmediate
           (F,F,(n2w 0),(n2w 0),arm_SRType_LSL,0)))
     | asm_Inst (asm_Const r i) ->
         (match arm_EncodeARMImmediate i with
            SOME imm12 -> (arm7_encode1 (((n2w 14):word4))) (arm_Data
              (arm_Move (F,F,n2w r,imm12)))
          | NONE ->
              (match arm_EncodeARMImmediate (word_not i) with
                  SOME imm12 -> (arm7_encode1 (((n2w 14):word4))) (arm_Data
                    (arm_Move (F,T,n2w r,imm12)))
                | NONE -> APPEND (arm7_encode [((((n2w 14):word4)),arm_Load
                  (arm_LoadLiteral (T,n2w r,(n2w 0))));
                              ((((n2w 14):word4)),arm_Branch
                                (arm_BranchTarget ((n2w 0))))])
                    [(7 >< 0) i; (15 >< 8) i; (23 >< 16) i; (31 >< 24) i]))
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_Data (arm_Register (arm7_bop
           bop,F,n2w r1,n2w r2,n2w r3,
                              arm_SRType_LSL,0)))
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Imm i))) ->
         (if (bop = asm_Xor) /\ (i = --(n2w 1)) then
           (arm7_encode1 (((n2w 14):word4))) (arm_Data (arm_ShiftImmediate
             (T,F,n2w r1,n2w r2,arm_SRType_LSL,0)))
         else match arm_EncodeARMImmediate i with
              SOME imm12 ->
                (arm7_encode1 (((n2w 14):word4))) (arm_Data
                  (arm_ArithLogicImmediate
                              (arm7_bop bop,F,n2w r1,n2w r2,imm12)))
            | NONE -> arm7_encode_fail)
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Imm i))) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_Data (arm_ShiftImmediate
           (F,F,n2w r1,n2w r2,arm7_sh sh,w2n i)))
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Reg r3))) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_Data (arm_ShiftRegister
           (F,F,n2w r1,n2w r2,arm7_sh sh,n2w r3)))
     | asm_Inst (asm_Arith (asm_Div _ _ _)) -> arm7_encode_fail
     | asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 r4)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_Multiply
                (arm_MultiplyLong (F,F,F,n2w r1,n2w r2,n2w r3,n2w r4)))
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ _)) -> arm7_encode_fail
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
         arm7_encode
           [((((n2w 14):word4)),arm_Data (arm_TestCompareImmediate ((n2w
             2),n2w r4,(n2w 0))));
            ((((n2w 0):word4)),arm_Data (arm_TestCompareImmediate ((n2w
              3),n2w r4,(n2w 0))));
            ((((n2w 14):word4)),arm_Data (arm_Register ((n2w 5),T,n2w r1,n2w
              r2,n2w r3,arm_SRType_LSL,0)));
            ((((n2w 3):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 0))));
            ((((n2w 2):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 1))))]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)) ->
         arm7_encode
           [((((n2w 14):word4)),arm_Data (arm_Register ((n2w 4),T,n2w r1,n2w
             r2,n2w r3,arm_SRType_LSL,0)));
            ((((n2w 7):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 0))));
            ((((n2w 6):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 1))))]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) ->
         arm7_encode
           [((((n2w 14):word4)),arm_Data (arm_Register ((n2w 2),T,n2w r1,n2w
             r2,n2w r3,arm_SRType_LSL,0)));
            ((((n2w 7):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 0))));
            ((((n2w 6):word4)),arm_Data (arm_Move (F,F,n2w r4,(n2w 1))))]
     | asm_Inst (asm_Mem asm_Load r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Load (arm_LoadWord
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Load32 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Load (arm_LoadWord
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Load (arm_LoadHalf
           (T,add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Load (arm_LoadByte
           (T,add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Store r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Store (arm_StoreWord
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Store (arm_StoreWord
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Store (arm_StoreHalf
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 a)) ->
         let (add',imm12) = (if (n2w 0) <= a then (T,a) else (F,--a)) in
         (arm7_encode1 (((n2w 14):word4))) (arm_Store (arm_StoreByte
           (add',T,F,n2w r1,n2w r2,
                              arm_immediate_form1 imm12)))
     | asm_Inst (asm_FP (FPLess n d1 d2)) -> arm7_vfp_cmp (((n2w 11):word4))
       n d1 d2
     | asm_Inst (asm_FP (FPLessEqual n d1 d2)) -> arm7_vfp_cmp (((n2w
       13):word4)) n d1 d2
     | asm_Inst (asm_FP (FPEqual n d1 d2)) -> arm7_vfp_cmp (((n2w 0):word4))
       n d1 d2
     | asm_Inst (asm_FP (FPMov d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vmov (F,n2w d1,n2w
           d2)))
     | asm_Inst (asm_FP (FPAbs d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vabs (T,n2w d1,n2w
           d2)))
     | asm_Inst (asm_FP (FPNeg d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vneg (T,n2w d1,n2w
           d2)))
     | asm_Inst (asm_FP (FPSqrt d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vsqrt (T,n2w d1,n2w
           d2)))
     | asm_Inst (asm_FP (FPAdd d1 d2 d3)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vadd (T,n2w d1,n2w
           d2,n2w d3)))
     | asm_Inst (asm_FP (FPSub d1 d2 d3)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vsub (T,n2w d1,n2w
           d2,n2w d3)))
     | asm_Inst (asm_FP (FPMul d1 d2 d3)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vmul (T,n2w d1,n2w
           d2,n2w d3)))
     | asm_Inst (asm_FP (FPDiv d1 d2 d3)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vdiv (T,n2w d1,n2w
           d2,n2w d3)))
     | asm_Inst (asm_FP (FPFma d1 d2 d3)) ->
         // FIXME: T or F for flags??
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vfma_vfms (T,T,n2w
           d1,n2w d2,n2w d3)))
     | asm_Inst (asm_FP (FPMovToReg r1 r2 d)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vmov_double (T,n2w
           r1,n2w r2,n2w d)))
     | asm_Inst (asm_FP (FPMovFromReg d r1 r2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vmov_double (F,n2w
           r1,n2w r2,n2w d)))
     | asm_Inst (asm_FP (FPToInt d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vcvt_to_integer
           (T,F,F,n2w d1,n2w d2)))
     | asm_Inst (asm_FP (FPFromInt d1 d2)) ->
         (arm7_encode1 (((n2w 14):word4))) (arm_VFP (arm_vcvt_from_integer
           (T,F,n2w d1,n2w d2)))
     | asm_Jump a -> (arm7_encode1 (((n2w 14):word4))) (arm_Branch
       (arm_BranchTarget (a - (n2w 8))))
     | asm_JumpCmp cmp r1 (asm_Reg r2) a ->
         let (opc,c) = arm7_cmp cmp in
         arm7_encode
           [((((n2w 14):word4)),arm_Data (arm_TestCompareRegister (opc,n2w
             r1,n2w r2,arm_SRType_LSL,0)));
            (c,arm_Branch (arm_BranchTarget (a - (n2w 12))))]
     | asm_JumpCmp cmp r (asm_Imm i) a ->
         (let (opc,c) = arm7_cmp cmp in
           match arm_EncodeARMImmediate i with
              SOME imm12 ->
                 arm7_encode
                   [((((n2w 14):word4)),arm_Data (arm_TestCompareImmediate
                     (opc,n2w r,imm12)));
                    (c,arm_Branch (arm_BranchTarget (a - (n2w 12))))]
            | NONE -> arm7_encode_fail)
     | asm_Call a ->
         (arm7_encode1 (((n2w 14):word4))) (arm_Branch
           (arm_BranchLinkExchangeImmediate (arm_InstrSet_ARM,a - (n2w 8))))
     | asm_JumpReg r -> (arm7_encode1 (((n2w 14):word4))) (arm_Branch
       (arm_BranchExchange (n2w r)))
     | asm_Loc r i ->
         let (opc,imm32) = (if (n2w 8) <= i then ((n2w 4),i - (n2w 8)) else
           ((n2w 2),(n2w 8) - i)) in
         let imm32b3 = ((31 >< 24) imm32:word8) and imm32b2 = ((23 >< 16)
           imm32:word8) and imm32b1 = ((15 >< 8) imm32:word8) and imm32b0 = ((7
           >< 0) imm32:word12) in
           (\f l. LIST_BIND l f)
            (\x. (arm7_encode1 (((n2w 14):word4))) (arm_Data
              (arm_ArithLogicImmediate (opc,F,n2w r,x))))
            (if ~(imm32b3 = (n2w 0)) then
               [((n2w 15),((n2w 4):word4) @@ imm32b3);
                (n2w r,((n2w 8):word4) @@ imm32b2);
                (n2w r,((n2w 12):word4) @@ imm32b1);
                (n2w r,imm32b0)]
             else if ~(imm32b2 = (n2w 0)) then
               [((n2w 15),((n2w 8):word4) @@ imm32b2);
                (n2w r,((n2w 12):word4) @@ imm32b1);
                (n2w r,imm32b0)]
             else if ~(imm32b1 = (n2w 0)) then
               [((n2w 15),((n2w 12):word4) @@ imm32b1);
                (n2w r,imm32b0)]
             else [((n2w 15),imm32b0)])`;;

(* --- Configuration for ARMv7 --- *)

(* HOL4 arm7_targetScript.sml:262-268: the ML values that the definitions
   below antiquote *)

let arm7_target_valid_immediate_def = new_definition
  `arm7_target_valid_immediate = IS_SOME o arm_EncodeARMImmediate`;;

let arm7_config_def = new_definition
  `arm7_config =
   mk_asm_config ARMv7 arm7_enc F 2 (SOME 14) [13; 15] 16 32 F (\c i.
     arm7_target_valid_immediate i) ((--((w2w (word_T:word12)):word32)),(w2w
     (word_T:word12):word32)) ((--((w2w (word_T:word8)):word32)),(w2w
     (word_T:word8):word32)) ((--((w2w (word_T:word12)):word32)),(w2w
     (word_T:word12):word32)) ((sw2sw (word_L:26 word):word32) + (n2w
     8),(sw2sw (word_H:26 word):word32) + (n2w 8)) ((sw2sw (word_L:26
     word):word32) + (n2w 12),(sw2sw (word_H:26 word):word32) + (n2w 12))
     (word_L,word_H)`;;

let arm7_proj_def = new_definition
  `arm7_proj d s =
   (arm_state_CPSR s,arm_FP_FPSCR (arm_state_FP s),arm_state_Architecture
     s,arm_state_Extensions s,arm_state_VFPExtension s,arm_state_exception
    s,arm_state_REG s o arm_R_mode (arm_PSR_M (arm_state_CPSR
      s)),arm_FP_REG (arm_state_FP s),fun2set (arm_state_MEM s,d))`;;

let arm7_target_def = new_definition
  `arm7_target =
   mk_target arm7_config arm7_next (\s. arm_state_REG s arm_RName_PC) (\s.
     arm_state_REG s o arm_R_mode (arm_PSR_M (arm_state_CPSR s)) o n2w) (\s.
     arm_FP_REG
     (arm_state_FP s) o n2w) arm_state_MEM arm7_ok arm7_proj`;;

(* HOL4 arm7_targetScript.sml:314: ML code, not ported *)

(* HOL4 arm7_targetScript.sml:316: HOL4 computes this statement *)
let arm7_config = prove
 (`asm_config_ISA arm7_config = ARMv7 /\ asm_config_encode arm7_config =
  arm7_enc /\ (asm_config_big_endian arm7_config <=> F)
  /\ asm_config_code_alignment arm7_config = 2 /\ asm_config_link_reg
  arm7_config = SOME 14 /\ asm_config_avoid_regs arm7_config = [13; 15]
  /\ asm_config_reg_count arm7_config = 16 /\ asm_config_fp_reg_count
  arm7_config = 32 /\ (asm_config_two_reg_arith arm7_config <=> F)
  /\ asm_config_valid_imm arm7_config = (\(c:asm_binop+cmp) (i:32 word).
  IS_SOME (arm_EncodeARMImmediate i)) /\ asm_config_addr_offset arm7_config =
  (n2w 4294963201,n2w 4095) /\ asm_config_hw_offset arm7_config = (n2w
  4294967041,n2w 255) /\ asm_config_byte_offset arm7_config = (n2w
  4294963201,n2w 4095) /\ asm_config_jump_offset arm7_config = (n2w
  4261412872,n2w 33554439) /\ asm_config_cjump_offset arm7_config = (n2w
  4261412876,n2w 33554443) /\ asm_config_loc_offset arm7_config = (n2w
  2147483648,n2w 2147483647)`,
  CHEAT_TAC);;
(* HOL4 arm7_targetScript.sml:317: HOL4 computes this statement *)
let arm7_asm_ok = prove
 (`(asm_ok (asm_Inst asm_Skip) arm7_config <=> T) /\ (asm_ok (asm_Inst
  (asm_Const (r:num) (w:32 word))) arm7_config <=> r < 16 /\ ~(r = 13) /\ ~(r
  = 15)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop (b:asm_binop) (r1:num)
  (r2:num) (asm_Reg (r3:num))))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13)
  /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ r3 < 16 /\ ~(r3
  = 13) /\ ~(r3 = 15)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop b r1 r2
  (asm_Imm w)))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2
  < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ (b = asm_Xor /\ w = --(n2w 1) \/
  IS_SOME (arm_EncodeARMImmediate w))) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_Shift (s:ast_shift) r1 r2 (n:32 asm_reg_imm)))) arm7_config <=> (r1 <
  16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15))
  /\ (match n with asm_Reg r -> r < 16 /\ ~(r = 13) /\ ~(r = 15) | asm_Imm i
  -> ((i:32 word) = n2w 0 ==> s = Lsl) /\ w2n i < 32)) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_Div r1 r2 r3))) arm7_config <=> F) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_LongMul r1 r2 r3 (r4:num)))) arm7_config <=> (r1 < 16
  /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15))
  /\ (r3 < 16 /\ ~(r3 = 13) /\ ~(r3 = 15)) /\ (r4 < 16 /\ ~(r4 = 13) /\ ~(r4
  = 15)) /\ ~(r1 = r2)) /\ (asm_ok (asm_Inst (asm_Arith (asm_LongDiv r1 r2 r3
  r4 (r5:num)))) arm7_config <=> F) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_AddCarry r1 r2 r3 r4))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1
  = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ (r3 < 16 /\ ~(r3 = 13)
  /\ ~(r3 = 15)) /\ r4 < 16 /\ ~(r4 = 13) /\ ~(r4 = 15)) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_AddOverflow r1 r2 r3 r4))) arm7_config <=> (r1 < 16 /\ ~(r1
  = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ (r3 < 16
  /\ ~(r3 = 13) /\ ~(r3 = 15)) /\ r4 < 16 /\ ~(r4 = 13) /\ ~(r4 = 15))
  /\ (asm_ok (asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4))) arm7_config
  <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2
  = 15)) /\ (r3 < 16 /\ ~(r3 = 13) /\ ~(r3 = 15)) /\ r4 < 16 /\ ~(r4 = 13)
  /\ ~(r4 = 15)) /\ (asm_ok (asm_Inst (asm_Mem asm_Load r1 (Addr r2 w)))
  arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 =
  13) /\ ~(r2 = 15)) /\ n2w 4294963201 <= w /\ w <= n2w 4095) /\ (asm_ok
  (asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 w))) arm7_config <=> (r1 < 16
  /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15))
  /\ n2w 4294963201 <= w /\ w <= n2w 4095) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Load16 r1 (Addr r2 w))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1
  = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ n2w 4294967041 <= w /\ w
  <= n2w 255) /\ (asm_ok (asm_Inst (asm_Mem asm_Load32 r1 (Addr r2 w)))
  arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 =
  13) /\ ~(r2 = 15)) /\ n2w 4294963201 <= w /\ w <= n2w 4095) /\ (asm_ok
  (asm_Inst (asm_Mem asm_Store r1 (Addr r2 w))) arm7_config <=> (r1 < 16
  /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15))
  /\ n2w 4294963201 <= w /\ w <= n2w 4095) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Store8 r1 (Addr r2 w))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1
  = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ n2w 4294963201 <= w /\ w
  <= n2w 4095) /\ (asm_ok (asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 w)))
  arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 =
  13) /\ ~(r2 = 15)) /\ n2w 4294967041 <= w /\ w <= n2w 255) /\ (asm_ok
  (asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 w))) arm7_config <=> (r1 < 16
  /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15))
  /\ n2w 4294963201 <= w /\ w <= n2w 4095) /\ (asm_ok (asm_Inst (asm_FP
  (FPLess r (d1:num) (d2:num)))) arm7_config <=> (r < 16 /\ ~(r = 13) /\ ~(r
  = 15)) /\ d1 < 32 /\ d2 < 32) /\ (asm_ok (asm_Inst (asm_FP (FPLessEqual r
  d1 d2))) arm7_config <=> (r < 16 /\ ~(r = 13) /\ ~(r = 15)) /\ d1 < 32
  /\ d2 < 32) /\ (asm_ok (asm_Inst (asm_FP (FPEqual r d1 d2))) arm7_config
  <=> (r < 16 /\ ~(r = 13) /\ ~(r = 15)) /\ d1 < 32 /\ d2 < 32) /\ (asm_ok
  (asm_Inst (asm_FP (FPMov d1 d2))) arm7_config <=> d1 < 32 /\ d2 < 32)
  /\ (asm_ok (asm_Inst (asm_FP (FPMovToReg r1 r2 (d:num)))) arm7_config <=>
  (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (~(r1 = r2) /\ r2 < 16 /\ ~(r2 =
  13) /\ ~(r2 = 15)) /\ d < 32) /\ (asm_ok (asm_Inst (asm_FP (FPMovFromReg d
  r1 r2))) arm7_config <=> (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ (~(r1 =
  r2) /\ r2 < 16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ d < 32) /\ (asm_ok (asm_Inst
  (asm_FP (FPToInt r d))) arm7_config <=> r < 32 /\ d < 32) /\ (asm_ok
  (asm_Inst (asm_FP (FPFromInt d r))) arm7_config <=> r < 32 /\ d < 32)
  /\ (asm_ok (asm_Inst (asm_FP (FPAbs d1 d2))) arm7_config <=> d1 < 32 /\ d2
  < 32) /\ (asm_ok (asm_Inst (asm_FP (FPNeg d1 d2))) arm7_config <=> d1 < 32
  /\ d2 < 32) /\ (asm_ok (asm_Inst (asm_FP (FPSqrt d1 d2))) arm7_config <=>
  d1 < 32 /\ d2 < 32) /\ (asm_ok (asm_Inst (asm_FP (FPAdd d1 d2 (d3:num))))
  arm7_config <=> d1 < 32 /\ d2 < 32 /\ d3 < 32) /\ (asm_ok (asm_Inst (asm_FP
  (FPSub d1 d2 d3))) arm7_config <=> d1 < 32 /\ d2 < 32 /\ d3 < 32)
  /\ (asm_ok (asm_Inst (asm_FP (FPMul d1 d2 d3))) arm7_config <=> d1 < 32
  /\ d2 < 32 /\ d3 < 32) /\ (asm_ok (asm_Inst (asm_FP (FPDiv d1 d2 d3)))
  arm7_config <=> d1 < 32 /\ d2 < 32 /\ d3 < 32) /\ (asm_ok (asm_Inst (asm_FP
  (FPFma d1 d2 d3))) arm7_config <=> d1 < 32 /\ d2 < 32 /\ d3 < 32)
  /\ (asm_ok (asm_Jump w) arm7_config <=> n2w 4261412872 <= w /\ w <= n2w
  33554439 /\ alignment_aligned 2 w) /\ (asm_ok (asm_JumpCmp (x:cmp) r1
  (asm_Reg r2) w) arm7_config <=> (n2w 4261412876 <= w /\ w <= n2w 33554443
  /\ alignment_aligned 2 w) /\ (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15)) /\ r2 <
  16 /\ ~(r2 = 13) /\ ~(r2 = 15)) /\ (asm_ok (asm_JumpCmp x r1 (asm_Imm i) w)
  arm7_config <=> (n2w 4261412876 <= w /\ w <= n2w 33554443
  /\ alignment_aligned 2 w) /\ (r1 < 16 /\ ~(r1 = 13) /\ ~(r1 = 15))
  /\ IS_SOME (arm_EncodeARMImmediate i)) /\ (asm_ok (asm_Call (r6:32 word))
  arm7_config <=> n2w 4261412872 <= r6 /\ r6 <= n2w 33554439
  /\ alignment_aligned 2 r6) /\ (asm_ok (asm_JumpReg r) arm7_config <=> r <
  16 /\ ~(r = 13) /\ ~(r = 15)) /\ (asm_ok (asm_Loc r w) arm7_config <=> (r <
  16 /\ ~(r = 13) /\ ~(r = 15)) /\ n2w 2147483648 <= w /\ w <= n2w 2147483647
  /\ alignment_aligned 2 w)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
