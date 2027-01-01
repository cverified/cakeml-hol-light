(* ======================================================== *)
(*  arm8: the ARMv8 machine model.
    HOL4's examples/l3-machine-code/arm8/model/arm8Script.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* ======================================================== *)

let arm8_ProcState_FIELDS = define_record "arm8_ProcState"
  ["C","bool";
   "EL","(2)word";
   "N","bool";
   "SPS","bool";
   "V","bool";
   "Z","bool"];;

let arm8_TCR_EL1_FIELDS = define_record "arm8_TCR_EL1"
  ["TBI0","bool";
   "TBI1","bool";
   "tcr_el1'rst","(62)word"];;

let arm8_TCR_EL2_EL3_FIELDS = define_record "arm8_TCR_EL2_EL3"
  ["TBI","bool";
   "tcr_el2_el3'rst","(31)word"];;

let arm8_SCTLRType_FIELDS = define_record "arm8_SCTLRType"
  ["A","bool";
   "E0E","bool";
   "EE","bool";
   "SA","bool";
   "SA0","bool";
   "sctlrtype'rst","(27)word"];;

let arm8_BranchType_INDUCT,arm8_BranchType_RECURSION =
  define_datatype
  "arm8_BranchType = arm8_BranchType_CALL | arm8_BranchType_ERET
     | arm8_BranchType_DBGEXIT | arm8_BranchType_RET | arm8_BranchType_JMP
     | arm8_BranchType_EXCEPTION | arm8_BranchType_UNKNOWN";;

let arm8_AccType_INDUCT,arm8_AccType_RECURSION =
  define_datatype
  "arm8_AccType = arm8_AccType_NORMAL | arm8_AccType_VEC
     | arm8_AccType_STREAM | arm8_AccType_VECSTREAM | arm8_AccType_ATOMIC
     | arm8_AccType_ORDERED | arm8_AccType_UNPRIV | arm8_AccType_IFETCH
     | arm8_AccType_PTW | arm8_AccType_DC | arm8_AccType_IC
     | arm8_AccType_AT";;

let arm8_ShiftType_INDUCT,arm8_ShiftType_RECURSION =
  define_datatype
  "arm8_ShiftType = arm8_ShiftType_LSL | arm8_ShiftType_LSR
     | arm8_ShiftType_ASR | arm8_ShiftType_ROR";;

let arm8_ExtendType_INDUCT,arm8_ExtendType_RECURSION =
  define_datatype
  "arm8_ExtendType = arm8_ExtendType_UXTB | arm8_ExtendType_UXTH
     | arm8_ExtendType_UXTW | arm8_ExtendType_UXTX | arm8_ExtendType_SXTB
     | arm8_ExtendType_SXTH | arm8_ExtendType_SXTW | arm8_ExtendType_SXTX";;

let arm8_LogicalOp_INDUCT,arm8_LogicalOp_RECURSION =
  define_datatype
  "arm8_LogicalOp = arm8_LogicalOp_AND | arm8_LogicalOp_ORR
     | arm8_LogicalOp_EOR";;

let arm8_MemOp_INDUCT,arm8_MemOp_RECURSION =
  define_datatype
  "arm8_MemOp = arm8_MemOp_LOAD | arm8_MemOp_STORE | arm8_MemOp_PREFETCH";;

let arm8_MemBarrierOp_INDUCT,arm8_MemBarrierOp_RECURSION =
  define_datatype
  "arm8_MemBarrierOp = arm8_MemBarrierOp_DSB | arm8_MemBarrierOp_DMB
     | arm8_MemBarrierOp_ISB";;

let arm8_MoveWideOp_INDUCT,arm8_MoveWideOp_RECURSION =
  define_datatype
  "arm8_MoveWideOp = arm8_MoveWideOp_N | arm8_MoveWideOp_Z
     | arm8_MoveWideOp_K";;

let arm8_RevOp_INDUCT,arm8_RevOp_RECURSION =
  define_datatype
  "arm8_RevOp = arm8_RevOp_RBIT | arm8_RevOp_REV16 | arm8_RevOp_REV32
     | arm8_RevOp_REV64";;

let arm8_SystemHintOp_INDUCT,arm8_SystemHintOp_RECURSION =
  define_datatype
  "arm8_SystemHintOp = arm8_SystemHintOp_NOP | arm8_SystemHintOp_YIELD
     | arm8_SystemHintOp_WFE | arm8_SystemHintOp_WFI
     | arm8_SystemHintOp_SEV | arm8_SystemHintOp_SEVL";;

let arm8_PSTATEField_INDUCT,arm8_PSTATEField_RECURSION =
  define_datatype
  "arm8_PSTATEField = arm8_PSTATEField_DAIFSet | arm8_PSTATEField_DAIFClr
     | arm8_PSTATEField_SP";;

let arm8_System_INDUCT,arm8_System_RECURSION =
  define_datatype
  "arm8_System = arm8_ExceptionReturn | arm8_HypervisorCall ((16)word)
     | arm8_MoveImmediateProcState (arm8_PSTATEField#(4)word)
     | arm8_MoveSystemRegister (bool#(3)word#(3)word#(3)word#(4)word#
       (4)word#(5)word) | arm8_SecureMonitorCall ((16)word)
     | arm8_SupervisorCall ((16)word)
     | arm8_SystemInstruction ((3)word#(3)word#(4)word#(4)word#bool#
       (5)word)";;

let arm8_Debug_INDUCT,arm8_Debug_RECURSION =
  define_datatype
  "arm8_Debug = arm8_Breakpoint ((16)word) | arm8_DebugRestore
     | arm8_DebugSwitch ((2)word) | arm8_Halt ((16)word)";;

let arm8_LoadStore_INDUCT,arm8_LoadStore_RECURSION =
  define_datatype
  "arm8_LoadStore =
     arm8_LoadLiteral_32 ((32)word#arm8_MemOp#bool#(64)word#(5)word)
     | arm8_LoadLiteral_64 ((64)word#arm8_MemOp#bool#(64)word#(5)word)
     | arm8_LoadStoreAcquire_16 ((16)word#arm8_MemOp#arm8_AccType#bool#
       bool#bool#(5)word#(5)word#(5)word)
     | arm8_LoadStoreAcquire_32 ((32)word#arm8_MemOp#arm8_AccType#bool#
       bool#bool#(5)word#(5)word#(5)word)
     | arm8_LoadStoreAcquire_64 ((64)word#arm8_MemOp#arm8_AccType#bool#
       bool#bool#(5)word#(5)word#(5)word)
     | arm8_LoadStoreAcquire_8 ((8)word#arm8_MemOp#arm8_AccType#bool#bool#
       bool#(5)word#(5)word#(5)word)
     | arm8_LoadStoreAcquirePair_128 ((128)word#arm8_MemOp#arm8_AccType#
       bool#bool#(5)word#(5)word#(5)word#(5)word)
     | arm8_LoadStoreAcquirePair_64 ((64)word#arm8_MemOp#arm8_AccType#bool#
       bool#(5)word#(5)word#(5)word#(5)word)
     | arm8_LoadStoreImmediate_16 ((16)word#bool#arm8_MemOp#arm8_AccType#
       bool#bool#bool#bool#bool#bool#(64)word#(5)word#(5)word)
     | arm8_LoadStoreImmediate_32 ((32)word#bool#arm8_MemOp#arm8_AccType#
       bool#bool#bool#bool#bool#bool#(64)word#(5)word#(5)word)
     | arm8_LoadStoreImmediate_64 ((64)word#bool#arm8_MemOp#arm8_AccType#
       bool#bool#bool#bool#bool#bool#(64)word#(5)word#(5)word)
     | arm8_LoadStoreImmediate_8 ((8)word#bool#arm8_MemOp#arm8_AccType#
       bool#bool#bool#bool#bool#bool#(64)word#(5)word#(5)word)
     | arm8_LoadStorePair_32 ((32)word#arm8_MemOp#arm8_AccType#bool#bool#
       bool#bool#bool#(64)word#(5)word#(5)word#(5)word)
     | arm8_LoadStorePair_64 ((64)word#arm8_MemOp#arm8_AccType#bool#bool#
       bool#bool#bool#(64)word#(5)word#(5)word#(5)word)
     | arm8_LoadStoreRegister_16 ((16)word#bool#arm8_MemOp#bool#(5)word#
       arm8_ExtendType#num#(5)word#(5)word)
     | arm8_LoadStoreRegister_32 ((32)word#bool#arm8_MemOp#bool#(5)word#
       arm8_ExtendType#num#(5)word#(5)word)
     | arm8_LoadStoreRegister_64 ((64)word#bool#arm8_MemOp#bool#(5)word#
       arm8_ExtendType#num#(5)word#(5)word)
     | arm8_LoadStoreRegister_8 ((8)word#bool#arm8_MemOp#bool#(5)word#
       arm8_ExtendType#num#(5)word#(5)word)";;

let arm8_Branch_INDUCT,arm8_Branch_RECURSION =
  define_datatype
  "arm8_Branch = arm8_BranchConditional ((64)word#(4)word)
     | arm8_BranchImmediate ((64)word#arm8_BranchType)
     | arm8_BranchRegister ((5)word#arm8_BranchType)
     | arm8_CompareAndBranch_32 ((32)word#bool#(64)word#(5)word)
     | arm8_CompareAndBranch_64 ((64)word#bool#(64)word#(5)word)
     | arm8_TestBitAndBranch_32 ((32)word#(6)word#bool#(64)word#(5)word)
     | arm8_TestBitAndBranch_64 ((64)word#(6)word#bool#(64)word#(5)word)";;

let arm8_CRCExt_INDUCT,arm8_CRCExt_RECURSION =
  define_datatype
  "arm8_CRCExt = arm8_CRC_16 ((16)word#bool#(5)word#(5)word#(5)word)
     | arm8_CRC_32 ((32)word#bool#(5)word#(5)word#(5)word)
     | arm8_CRC_64 ((64)word#bool#(5)word#(5)word#(5)word)
     | arm8_CRC_8 ((8)word#bool#(5)word#(5)word#(5)word)";;

let arm8_Data_INDUCT,arm8_Data_RECURSION =
  define_datatype
  "arm8_Data =
     arm8_AddSubCarry_32 ((32)word#bool#bool#(5)word#(5)word#(5)word)
     | arm8_AddSubCarry_64 ((64)word#bool#bool#(5)word#(5)word#(5)word)
     | arm8_AddSubExtendRegister_32 ((32)word#bool#bool#(5)word#
       arm8_ExtendType#(3)word#(5)word#(5)word)
     | arm8_AddSubExtendRegister_64 ((64)word#bool#bool#(5)word#
       arm8_ExtendType#(3)word#(5)word#(5)word)
     | arm8_AddSubImmediate_32 ((32)word#bool#bool#(32)word#(5)word#
       (5)word)
     | arm8_AddSubImmediate_64 ((64)word#bool#bool#(64)word#(5)word#
       (5)word)
     | arm8_AddSubShiftedRegister_32 ((32)word#bool#bool#arm8_ShiftType#
       (5)word#(6)word#(5)word#(5)word)
     | arm8_AddSubShiftedRegister_64 ((64)word#bool#bool#arm8_ShiftType#
       (5)word#(6)word#(5)word#(5)word)
     | arm8_BitfieldMove_32 ((32)word#bool#bool#(32)word#(32)word#num#num#
       (5)word#(5)word)
     | arm8_BitfieldMove_64 ((64)word#bool#bool#(64)word#(64)word#num#num#
       (5)word#(5)word)
     | arm8_ConditionalCompareImmediate_32 ((32)word#bool#(32)word#(4)word#
       (bool#bool#bool#bool)#(5)word)
     | arm8_ConditionalCompareImmediate_64 ((64)word#bool#(64)word#(4)word#
       (bool#bool#bool#bool)#(5)word)
     | arm8_ConditionalCompareRegister_32 ((32)word#bool#(4)word#(bool#
       bool#bool#bool)#(5)word#(5)word)
     | arm8_ConditionalCompareRegister_64 ((64)word#bool#(4)word#(bool#
       bool#bool#bool)#(5)word#(5)word)
     | arm8_ConditionalSelect_32 ((32)word#bool#bool#(4)word#(5)word#
       (5)word#(5)word)
     | arm8_ConditionalSelect_64 ((64)word#bool#bool#(4)word#(5)word#
       (5)word#(5)word)
     | arm8_CountLeading_32 ((32)word#bool#(5)word#(5)word)
     | arm8_CountLeading_64 ((64)word#bool#(5)word#(5)word)
     | arm8_Division_32 ((32)word#bool#(5)word#(5)word#(5)word)
     | arm8_Division_64 ((64)word#bool#(5)word#(5)word#(5)word)
     | arm8_ExtractRegister_32 ((32)word#(6)word#(5)word#(5)word#(5)word)
     | arm8_ExtractRegister_64 ((64)word#(6)word#(5)word#(5)word#(5)word)
     | arm8_LogicalImmediate_32 ((32)word#arm8_LogicalOp#bool#(32)word#
       (5)word#(5)word)
     | arm8_LogicalImmediate_64 ((64)word#arm8_LogicalOp#bool#(64)word#
       (5)word#(5)word)
     | arm8_LogicalShiftedRegister_32 ((32)word#arm8_LogicalOp#bool#bool#
       arm8_ShiftType#num#(5)word#(5)word#(5)word)
     | arm8_LogicalShiftedRegister_64 ((64)word#arm8_LogicalOp#bool#bool#
       arm8_ShiftType#num#(5)word#(5)word#(5)word)
     | arm8_MoveWide_32 ((32)word#arm8_MoveWideOp#(2)word#(16)word#(5)word)
     | arm8_MoveWide_64 ((64)word#arm8_MoveWideOp#(2)word#(16)word#(5)word)
     | arm8_MultiplyAddSub_32 ((32)word#bool#(5)word#(5)word#(5)word#
       (5)word)
     | arm8_MultiplyAddSub_64 ((64)word#bool#(5)word#(5)word#(5)word#
       (5)word)
     | arm8_MultiplyAddSubLong (bool#bool#(5)word#(5)word#(5)word#(5)word)
     | arm8_MultiplyHigh (bool#(5)word#(5)word#(5)word)
     | arm8_Reverse_32 ((32)word#arm8_RevOp#(5)word#(5)word)
     | arm8_Reverse_64 ((64)word#arm8_RevOp#(5)word#(5)word)
     | arm8_Shift_32 ((32)word#arm8_ShiftType#(5)word#(5)word#(5)word)
     | arm8_Shift_64 ((64)word#arm8_ShiftType#(5)word#(5)word#(5)word)";;

let arm8_instruction_INDUCT,arm8_instruction_RECURSION =
  define_datatype
  "arm8_instruction = arm8_Address (bool#(64)word#(5)word)
     | arm8_Branch arm8_Branch | arm8_CRCExt arm8_CRCExt
     | arm8_ClearExclusive ((4)word) | arm8_Data arm8_Data
     | arm8_Debug arm8_Debug | arm8_Hint arm8_SystemHintOp
     | arm8_LoadStore arm8_LoadStore
     | arm8_MemoryBarrier (arm8_MemBarrierOp#(4)word) | arm8_Reserved
     | arm8_System arm8_System | arm8_Unallocated";;

let arm8_MachineCode_INDUCT,arm8_MachineCode_RECURSION =
  define_datatype
  "arm8_MachineCode = arm8_ARM8 ((32)word) | arm8_BadCode ((char)list)";;

let arm8_exception_INDUCT,arm8_exception_RECURSION =
  define_datatype
  "arm8_exception = arm8_ALIGNMENT_FAULT | arm8_ASSERT ((char)list)
     | arm8_NoException | arm8_UNDEFINED_FAULT ((char)list)";;

let arm8_state_FIELDS = define_record "arm8_state"
  ["MEM","(64)word->(8)word";
   "PC","(64)word";
   "PSTATE","arm8_ProcState";
   "REG","(5)word->(64)word";
   "SCTLR_EL1","arm8_SCTLRType";
   "SCTLR_EL2","arm8_SCTLRType";
   "SCTLR_EL3","arm8_SCTLRType";
   "SP_EL0","(64)word";
   "SP_EL1","(64)word";
   "SP_EL2","(64)word";
   "SP_EL3","(64)word";
   "TCR_EL1","arm8_TCR_EL1";
   "TCR_EL2","arm8_TCR_EL2_EL3";
   "TCR_EL3","arm8_TCR_EL2_EL3";
   "branch_hint","(arm8_BranchType)option";
   "exception","arm8_exception"];;

(* HOL4 arm8: NoOperation Ones HighestSetBit e_sf *)
let arm8_NoOperation_def = new_definition
  `arm8_NoOperation = arm8_Hint arm8_SystemHintOp_NOP`;;

let arm8_Ones_def = new_definition
  `arm8_Ones n = PAD_LEFT T n []`;;

let arm8_HighestSetBit_def = new_definition
  `arm8_HighestSetBit (w:(N)word) =
     if w = n2w 0 then --(&1):int else &(w2n (word_log2 w))`;;

let arm8_e_sf_def = new_definition
  `arm8_e_sf (sf:(N)word) = v2w [dimindex(:N) = 64]:(1)word`;;

(* the functions whose value is the ML of the model, which the port does not
   have *)
(* HOL4 arm8: CountTrailing DecodeBitMasks EncodeBitMask Encode *)
cake_declare "arm8_CountTrailing" `:bool#(N)word->num`;;
cake_declare "arm8_DecodeBitMasks"
  `:(1)word#(6)word#(6)word#bool->((M)word#(M)word)option`;;
cake_declare "arm8_EncodeBitMask"
  `:(N)word->((1)word#(6)word#(6)word)option`;;
cake_declare "arm8_Encode" `:arm8_instruction->arm8_MachineCode`;;

(* HOL4 arm8_step: NextStateARM8 *)
cake_declare "arm8_NextStateARM8" `:arm8_state->(arm8_state)option`;;
