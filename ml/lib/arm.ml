(* ======================================================== *)
(*  arm: the ARMv7 machine model.
    HOL4's examples/l3-machine-code/arm/model/armScript.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* ======================================================== *)

let arm_Architecture_INDUCT,arm_Architecture_RECURSION =
  define_datatype
  "arm_Architecture = arm_ARMv4 | arm_ARMv4T | arm_ARMv5T | arm_ARMv5TE
     | arm_ARMv6 | arm_ARMv6K | arm_ARMv6T2 | arm_ARMv7_A | arm_ARMv7_R";;

let arm_Extensions_INDUCT,arm_Extensions_RECURSION =
  define_datatype
  "arm_Extensions = arm_Extension_ThumbEE | arm_Extension_Security
     | arm_Extension_Multiprocessing | arm_Extension_Virtualization
     | arm_Extension_AdvanvedSIMD";;

let arm_PSR_FIELDS = define_record "arm_PSR"
  ["A","bool";
   "C","bool";
   "E","bool";
   "F","bool";
   "GE","(4)word";
   "I","bool";
   "IT","(8)word";
   "J","bool";
   "M","(5)word";
   "N","bool";
   "Q","bool";
   "T","bool";
   "V","bool";
   "Z","bool";
   "psr'rst","(4)word"];;

let arm_CP14_FIELDS = define_record "arm_CP14"
  ["TEEHBR","(32)word"];;

let arm_SCTLR_FIELDS = define_record "arm_SCTLR"
  ["A","bool";
   "B","bool";
   "BR","bool";
   "C","bool";
   "DZ","bool";
   "EE","bool";
   "FI","bool";
   "I","bool";
   "IE","bool";
   "M","bool";
   "NMFI","bool";
   "RR","bool";
   "SW","bool";
   "TE","bool";
   "U","bool";
   "V","bool";
   "VE","bool";
   "Z","bool";
   "sctlr'rst","(14)word"];;

let arm_HSCTLR_FIELDS = define_record "arm_HSCTLR"
  ["A","bool";
   "C","bool";
   "CP15BEN","bool";
   "EE","bool";
   "FI","bool";
   "I","bool";
   "M","bool";
   "TE","bool";
   "WXN","bool";
   "hsctlr'rst","(23)word"];;

let arm_HSR_FIELDS = define_record "arm_HSR"
  ["EC","(6)word";
   "IL","bool";
   "ISS","(25)word"];;

let arm_SCR_FIELDS = define_record "arm_SCR"
  ["AW","bool";
   "EA","bool";
   "FIQ","bool";
   "FW","bool";
   "HCE","bool";
   "IRQ","bool";
   "NS","bool";
   "SCD","bool";
   "SIF","bool";
   "nET","bool";
   "scr'rst","(22)word"];;

let arm_NSACR_FIELDS = define_record "arm_NSACR"
  ["NSASEDIS","bool";
   "NSD32DIS","bool";
   "NSTRCDIS","bool";
   "RFR","bool";
   "cp","(14)word";
   "nsacr'rst","(14)word"];;

let arm_HCR_FIELDS = define_record "arm_HCR"
  ["AMO","bool";
   "BSU","(2)word";
   "DC","bool";
   "FB","bool";
   "FMO","bool";
   "IMO","bool";
   "PTW","bool";
   "SWIO","bool";
   "TAC","bool";
   "TGE","bool";
   "TID","(4)word";
   "TIDCP","bool";
   "TPC","bool";
   "TPU","bool";
   "TSC","bool";
   "TSW","bool";
   "TTLB","bool";
   "TVM","bool";
   "TWE","bool";
   "TWI","bool";
   "VA","bool";
   "VF","bool";
   "VI","bool";
   "VM","bool";
   "hcr'rst","(4)word"];;

let arm_CP15_FIELDS = define_record "arm_CP15"
  ["HCR","arm_HCR";
   "HSCTLR","arm_HSCTLR";
   "HSR","arm_HSR";
   "MVBAR","(32)word";
   "NSACR","arm_NSACR";
   "SCR","arm_SCR";
   "SCTLR","arm_SCTLR";
   "VBAR","(32)word"];;

let arm_InstrSet_INDUCT,arm_InstrSet_RECURSION =
  define_datatype
  "arm_InstrSet = arm_InstrSet_ARM | arm_InstrSet_Thumb
     | arm_InstrSet_Jazelle | arm_InstrSet_ThumbEE";;

let arm_Encoding_INDUCT,arm_Encoding_RECURSION =
  define_datatype
  "arm_Encoding = arm_Encoding_Thumb | arm_Encoding_Thumb2
     | arm_Encoding_ARM";;

let arm_RName_INDUCT,arm_RName_RECURSION =
  define_datatype
  "arm_RName = arm_RName_0usr | arm_RName_1usr | arm_RName_2usr
     | arm_RName_3usr | arm_RName_4usr | arm_RName_5usr | arm_RName_6usr
     | arm_RName_7usr | arm_RName_8usr | arm_RName_8fiq | arm_RName_9usr
     | arm_RName_9fiq | arm_RName_10usr | arm_RName_10fiq | arm_RName_11usr
     | arm_RName_11fiq | arm_RName_12usr | arm_RName_12fiq
     | arm_RName_SPusr | arm_RName_SPfiq | arm_RName_SPirq
     | arm_RName_SPsvc | arm_RName_SPabt | arm_RName_SPund
     | arm_RName_SPmon | arm_RName_SPhyp | arm_RName_LRusr
     | arm_RName_LRfiq | arm_RName_LRirq | arm_RName_LRsvc
     | arm_RName_LRabt | arm_RName_LRund | arm_RName_LRmon | arm_RName_PC";;

let arm_SRType_INDUCT,arm_SRType_RECURSION =
  define_datatype
  "arm_SRType = arm_SRType_LSL | arm_SRType_LSR | arm_SRType_ASR
     | arm_SRType_ROR | arm_SRType_RRX";;

let arm_VFPExtension_INDUCT,arm_VFPExtension_RECURSION =
  define_datatype
  "arm_VFPExtension = arm_NoVFP | arm_VFPv2 | arm_VFPv3 | arm_VFPv4";;

let arm_FPSCR_FIELDS = define_record "arm_FPSCR"
  ["AHP","bool";
   "C","bool";
   "DN","bool";
   "DZC","bool";
   "DZE","bool";
   "FZ","bool";
   "IDC","bool";
   "IDE","bool";
   "IOC","bool";
   "IOE","bool";
   "IXC","bool";
   "IXE","bool";
   "N","bool";
   "OFC","bool";
   "OFE","bool";
   "QC","bool";
   "RMode","(2)word";
   "UFC","bool";
   "UFE","bool";
   "V","bool";
   "Z","bool";
   "fpscr'rst","(10)word"];;

let arm_FP_FIELDS = define_record "arm_FP"
  ["FPSCR","arm_FPSCR";
   "REG","(5)word->(64)word"];;

let arm_VFPNegMul_INDUCT,arm_VFPNegMul_RECURSION =
  define_datatype
  "arm_VFPNegMul = arm_VFPNegMul_VNMLA | arm_VFPNegMul_VNMLS
     | arm_VFPNegMul_VNMUL";;

let arm_offset1_INDUCT,arm_offset1_RECURSION =
  define_datatype
  "arm_offset1 = arm_immediate_form1 ((32)word)
     | arm_register_form1 ((4)word#arm_SRType#num)";;

let arm_offset2_INDUCT,arm_offset2_RECURSION =
  define_datatype
  "arm_offset2 = arm_immediate_form2 ((32)word)
     | arm_register_form2 ((4)word)";;

let arm_Hint_INDUCT,arm_Hint_RECURSION =
  define_datatype
  "arm_Hint = arm_Breakpoint ((32)word) | arm_DataMemoryBarrier ((4)word)
     | arm_DataSynchronizationBarrier ((4)word) | arm_Debug ((4)word)
     | arm_InstructionSynchronizationBarrier ((4)word)
     | arm_PreloadData (bool#bool#(4)word#arm_offset1)
     | arm_PreloadDataLiteral (bool#(32)word)
     | arm_PreloadInstruction (bool#(4)word#arm_offset1) | arm_SendEvent
     | arm_WaitForEvent | arm_WaitForInterrupt | arm_Yield";;

let arm_System_INDUCT,arm_System_RECURSION =
  define_datatype
  "arm_System =
     arm_ChangeProcessorState (bool#bool#bool#bool#bool#((5)word)option)
     | arm_EnterxLeavex bool | arm_ExceptionReturn
     | arm_HypervisorCall ((16)word)
     | arm_MoveToBankedOrSpecialRegister (bool#(5)word#(4)word)
     | arm_MoveToRegisterFromBankedOrSpecial (bool#(5)word#(4)word)
     | arm_MoveToRegisterFromSpecial (bool#(4)word)
     | arm_MoveToSpecialFromImmediate (bool#(32)word#(4)word)
     | arm_MoveToSpecialFromRegister (bool#(4)word#(4)word)
     | arm_ReturnFromException (bool#bool#bool#(4)word)
     | arm_SecureMonitorCall ((4)word) | arm_Setend bool
     | arm_StoreReturnState (bool#bool#bool#(5)word)
     | arm_SupervisorCall ((32)word)";;

let arm_Store_INDUCT,arm_Store_RECURSION =
  define_datatype
  "arm_Store = arm_StoreByte (bool#bool#bool#(4)word#(4)word#arm_offset1)
     | arm_StoreByteUnprivileged (bool#bool#(4)word#(4)word#arm_offset1)
     | arm_StoreDual (bool#bool#bool#(4)word#(4)word#(4)word#arm_offset2)
     | arm_StoreExclusive ((4)word#(4)word#(4)word#(32)word)
     | arm_StoreExclusiveByte ((4)word#(4)word#(4)word)
     | arm_StoreExclusiveDoubleword ((4)word#(4)word#(4)word#(4)word)
     | arm_StoreExclusiveHalf ((4)word#(4)word#(4)word)
     | arm_StoreHalf (bool#bool#bool#(4)word#(4)word#arm_offset1)
     | arm_StoreHalfUnprivileged (bool#bool#(4)word#(4)word#arm_offset2)
     | arm_StoreMultiple (bool#bool#bool#(4)word#(16)word)
     | arm_StoreMultipleUserRegisters (bool#bool#(4)word#(16)word)
     | arm_StoreUnprivileged (bool#bool#(4)word#(4)word#arm_offset1)
     | arm_StoreWord (bool#bool#bool#(4)word#(4)word#arm_offset1)";;

let arm_Load_INDUCT,arm_Load_RECURSION =
  define_datatype
  "arm_Load = arm_LoadByte (bool#bool#bool#bool#(4)word#(4)word#arm_offset1)
     | arm_LoadByteLiteral (bool#bool#(4)word#(32)word)
     | arm_LoadByteUnprivileged (bool#bool#(4)word#(4)word#arm_offset1)
     | arm_LoadDual (bool#bool#bool#(4)word#(4)word#(4)word#arm_offset2)
     | arm_LoadDualLiteral (bool#(4)word#(4)word#(32)word)
     | arm_LoadExclusive ((4)word#(4)word#(32)word)
     | arm_LoadExclusiveByte ((4)word#(4)word)
     | arm_LoadExclusiveDoubleword ((4)word#(4)word#(4)word)
     | arm_LoadExclusiveHalf ((4)word#(4)word)
     | arm_LoadHalf (bool#bool#bool#bool#(4)word#(4)word#arm_offset1)
     | arm_LoadHalfLiteral (bool#bool#(4)word#(32)word)
     | arm_LoadHalfUnprivileged (bool#bool#bool#(4)word#(4)word#
       arm_offset2) | arm_LoadLiteral (bool#(4)word#(32)word)
     | arm_LoadMultiple (bool#bool#bool#(4)word#(16)word)
     | arm_LoadMultipleExceptionReturn (bool#bool#bool#(4)word#(15)word)
     | arm_LoadMultipleUserRegisters (bool#bool#(4)word#(15)word)
     | arm_LoadSignedByteUnprivileged (bool#bool#(4)word#(4)word#
       arm_offset2)
     | arm_LoadUnprivileged (bool#bool#(4)word#(4)word#arm_offset1)
     | arm_LoadWord (bool#bool#bool#(4)word#(4)word#arm_offset1)";;

let arm_Media_INDUCT,arm_Media_RECURSION =
  define_datatype
  "arm_Media = arm_BitFieldClearOrInsert ((4)word#(4)word#num#num)
     | arm_BitFieldExtract (bool#(4)word#(4)word#num#num)
     | arm_ByteReverse ((4)word#(4)word)
     | arm_ByteReversePackedHalfword ((4)word#(4)word)
     | arm_ByteReverseSignedHalfword ((4)word#(4)word)
     | arm_ExtendByte (bool#(4)word#(4)word#(4)word#num)
     | arm_ExtendByte16 (bool#(4)word#(4)word#(4)word#num)
     | arm_ExtendHalfword (bool#(4)word#(4)word#(4)word#num)
     | arm_PackHalfword (arm_SRType#num#bool#(4)word#(4)word#(4)word)
     | arm_ReverseBits ((4)word#(4)word)
     | arm_Saturate (arm_SRType#num#num#bool#(4)word#(4)word)
     | arm_Saturate16 (num#bool#(4)word#(4)word)
     | arm_SaturatingAddSubtract ((2)word#(4)word#(4)word#(4)word)
     | arm_SelectBytes ((4)word#(4)word#(4)word)";;

let arm_SIMD_INDUCT,arm_SIMD_RECURSION =
  define_datatype
  "arm_SIMD = arm_SignedAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_SignedAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_SignedHalvingAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_SignedHalvingAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_SignedSaturatingAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_SignedSaturatingAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_UnsignedAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_UnsignedAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_UnsignedHalvingAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_UnsignedHalvingAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_UnsignedSaturatingAddSub16 ((2)word#(4)word#(4)word#(4)word)
     | arm_UnsignedSaturatingAddSub8 (bool#(4)word#(4)word#(4)word)
     | arm_UnsignedSumAbsoluteDifferences ((4)word#(4)word#(4)word#(4)word)";;

let arm_Multiply_INDUCT,arm_Multiply_RECURSION =
  define_datatype
  "arm_Multiply = arm_Multiply32 (bool#(4)word#(4)word#(4)word)
     | arm_MultiplyAccumulate (bool#(4)word#(4)word#(4)word#(4)word)
     | arm_MultiplyAccumulateAccumulate ((4)word#(4)word#(4)word#(4)word)
     | arm_MultiplyLong (bool#bool#bool#(4)word#(4)word#(4)word#(4)word)
     | arm_MultiplySubtract ((4)word#(4)word#(4)word#(4)word)
     | arm_Signed16Multiply32Accumulate (bool#bool#(4)word#(4)word#(4)word#
       (4)word)
     | arm_Signed16Multiply32Result (bool#bool#(4)word#(4)word#(4)word)
     | arm_Signed16Multiply64Accumulate (bool#bool#(4)word#(4)word#(4)word#
       (4)word)
     | arm_Signed16x32Multiply32Accumulate (bool#(4)word#(4)word#(4)word#
       (4)word)
     | arm_Signed16x32Multiply32Result (bool#(4)word#(4)word#(4)word)
     | arm_SignedMostSignificantMultiply (bool#(4)word#(4)word#(4)word#
       (4)word)
     | arm_SignedMostSignificantMultiplySubtract (bool#(4)word#(4)word#
       (4)word#(4)word)
     | arm_SignedMultiplyDual (bool#bool#(4)word#(4)word#(4)word#(4)word)
     | arm_SignedMultiplyLongDual (bool#bool#(4)word#(4)word#(4)word#
       (4)word)";;

let arm_Data_INDUCT,arm_Data_RECURSION =
  define_datatype
  "arm_Data = arm_AddSub (bool#(4)word#(4)word#(12)word)
     | arm_ArithLogicImmediate ((4)word#bool#(4)word#(4)word#(12)word)
     | arm_CountLeadingZeroes ((4)word#(4)word)
     | arm_Move (bool#bool#(4)word#(12)word)
     | arm_MoveHalfword (bool#(4)word#(16)word)
     | arm_Register ((4)word#bool#(4)word#(4)word#(4)word#arm_SRType#num)
     | arm_RegisterShiftedRegister ((4)word#bool#(4)word#(4)word#(4)word#
       arm_SRType#(4)word)
     | arm_ShiftImmediate (bool#bool#(4)word#(4)word#arm_SRType#num)
     | arm_ShiftRegister (bool#bool#(4)word#(4)word#arm_SRType#(4)word)
     | arm_TestCompareImmediate ((2)word#(4)word#(12)word)
     | arm_TestCompareRegister ((2)word#(4)word#(4)word#arm_SRType#num)";;

let arm_Branch_INDUCT,arm_Branch_RECURSION =
  define_datatype
  "arm_Branch = arm_BranchExchange ((4)word)
     | arm_BranchLinkExchangeImmediate (arm_InstrSet#(32)word)
     | arm_BranchLinkExchangeRegister ((4)word)
     | arm_BranchTarget ((32)word) | arm_CheckArray ((4)word#(4)word)
     | arm_CompareBranch (bool#(4)word#(32)word)
     | arm_HandlerBranchLink (bool#(32)word)
     | arm_HandlerBranchLinkParameter ((32)word#(32)word)
     | arm_HandlerBranchParameter ((32)word#(32)word)
     | arm_TableBranchByte (bool#(4)word#(4)word)";;

let arm_VFP_INDUCT,arm_VFP_RECURSION =
  define_datatype
  "arm_VFP = arm_vabs (bool#(5)word#(5)word)
     | arm_vadd (bool#(5)word#(5)word#(5)word)
     | arm_vcmp (bool#(5)word#((5)word)option)
     | arm_vcvt_float (bool#(5)word#(5)word)
     | arm_vcvt_from_integer (bool#bool#(5)word#(5)word)
     | arm_vcvt_to_integer (bool#bool#bool#(5)word#(5)word)
     | arm_vdiv (bool#(5)word#(5)word#(5)word)
     | arm_vfma_vfms (bool#bool#(5)word#(5)word#(5)word)
     | arm_vfnma_vfnms (bool#bool#(5)word#(5)word#(5)word)
     | arm_vldm (bool#bool#bool#(5)word#(4)word#(8)word)
     | arm_vldr (bool#bool#(5)word#(4)word#(32)word)
     | arm_vmla_vmls (bool#bool#(5)word#(5)word#(5)word)
     | arm_vmov (bool#(5)word#(5)word)
     | arm_vmov_double (bool#(4)word#(4)word#(5)word)
     | arm_vmov_imm (bool#(5)word#(64)word)
     | arm_vmov_single (bool#(4)word#(5)word)
     | arm_vmov_two_singles (bool#(4)word#(4)word#(5)word)
     | arm_vmrs ((4)word) | arm_vmsr ((4)word)
     | arm_vmul (bool#(5)word#(5)word#(5)word)
     | arm_vneg (bool#(5)word#(5)word)
     | arm_vneg_mul (bool#arm_VFPNegMul#(5)word#(5)word#(5)word)
     | arm_vsqrt (bool#(5)word#(5)word)
     | arm_vstm (bool#bool#bool#(5)word#(4)word#(8)word)
     | arm_vstr (bool#bool#(5)word#(4)word#(32)word)
     | arm_vsub (bool#(5)word#(5)word#(5)word)";;

let arm_instruction_INDUCT,arm_instruction_RECURSION =
  define_datatype
  "arm_instruction = arm_Branch arm_Branch | arm_ClearExclusive
     | arm_Data arm_Data | arm_Divide (bool#(4)word#(4)word#(4)word)
     | arm_Hint arm_Hint | arm_IfThen ((4)word#(4)word) | arm_Load arm_Load
     | arm_Media arm_Media | arm_Multiply arm_Multiply | arm_NoOperation
     | arm_SIMD arm_SIMD | arm_Store arm_Store
     | arm_Swap (bool#(4)word#(4)word#(4)word) | arm_System arm_System
     | arm_Undefined ((32)word) | arm_VFP arm_VFP";;

let arm_MachineCode_INDUCT,arm_MachineCode_RECURSION =
  define_datatype
  "arm_MachineCode = arm_ARM ((32)word) | arm_BadCode ((char)list)
     | arm_Thumb ((16)word) | arm_Thumb2 ((16)word#(16)word)
     | arm_ThumbEE ((16)word)";;

let arm_exception_INDUCT,arm_exception_RECURSION =
  define_datatype
  "arm_exception = arm_ASSERT ((char)list) | arm_AlignmentFault ((32)word)
     | arm_IMPLEMENTATION_DEFINED ((char)list) | arm_NoException
     | arm_UNPREDICTABLE ((char)list) | arm_VFP_EXCEPTION ((char)list)";;

let arm_state_FIELDS = define_record "arm_state"
  ["Architecture","arm_Architecture";
   "CP14","arm_CP14";
   "CP15","arm_CP15";
   "CPSR","arm_PSR";
   "CurrentCondition","(4)word";
   "ELR_hyp","(32)word";
   "Encoding","arm_Encoding";
   "Extensions","arm_Extensions->bool";
   "FP","arm_FP";
   "MEM","(32)word->(8)word";
   "REG","arm_RName->(32)word";
   "SPSR_abt","arm_PSR";
   "SPSR_fiq","arm_PSR";
   "SPSR_hyp","arm_PSR";
   "SPSR_irq","arm_PSR";
   "SPSR_mon","arm_PSR";
   "SPSR_svc","arm_PSR";
   "SPSR_und","arm_PSR";
   "VFPExtension","arm_VFPExtension";
   "exception","arm_exception";
   "undefined","bool"];;

(* the functions whose value is the ML of the model, which the port does not
   have *)
(* HOL4 arm: EncodeARMImmediate encode *)
cake_declare "arm_EncodeARMImmediate" `:(32)word->((12)word)option`;;
cake_declare "arm_encode" `:(4)word#arm_instruction->arm_MachineCode`;;

(* HOL4 arm_step: NextStateARM GoodMode R_mode *)
cake_declare "arm_NextStateARM" `:arm_state->(arm_state)option`;;

let arm_GoodMode_def = new_definition
  `arm_GoodMode (m:(5)word) <=>
     m IN {n2w 16,n2w 17,n2w 18,n2w 19,n2w 23,n2w 27,n2w 31}`;;

let arm_R_mode_def = new_definition
  `arm_R_mode (m:(5)word) (n:(4)word) =
     let fiq = \a b. if m = n2w 17 then a else b in
     let bank = \f i s v a h u r.
       if m = n2w 17 then f else if m = n2w 18 then i else
       if m = n2w 19 then s else if m = n2w 22 then v else
       if m = n2w 23 then a else if m = n2w 26 then h else
       if m = n2w 27 then u else r in
     EL (w2n n)
       [arm_RName_0usr; arm_RName_1usr; arm_RName_2usr;
        arm_RName_3usr; arm_RName_4usr; arm_RName_5usr;
        arm_RName_6usr; arm_RName_7usr;
        fiq arm_RName_8fiq arm_RName_8usr;
        fiq arm_RName_9fiq arm_RName_9usr;
        fiq arm_RName_10fiq arm_RName_10usr;
        fiq arm_RName_11fiq arm_RName_11usr;
        fiq arm_RName_12fiq arm_RName_12usr;
        bank arm_RName_SPfiq arm_RName_SPirq arm_RName_SPsvc
             arm_RName_SPmon arm_RName_SPabt arm_RName_SPhyp
             arm_RName_SPund arm_RName_SPusr;
        bank arm_RName_LRfiq arm_RName_LRirq arm_RName_LRsvc
             arm_RName_LRmon arm_RName_LRabt arm_RName_LRusr
             arm_RName_LRund arm_RName_LRusr;
        arm_RName_PC]`;;
