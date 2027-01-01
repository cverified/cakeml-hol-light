(* ======================================================== *)
(*  mips: the MIPS machine model.
    HOL4's examples/l3-machine-code/mips/model/mipsScript.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* ======================================================== *)

let mips_Index_FIELDS = define_record "mips_Index"
  ["Index","(8)word";
   "P","bool";
   "index'rst","(23)word"];;

let mips_Random_FIELDS = define_record "mips_Random"
  ["Random","(8)word";
   "random'rst","(24)word"];;

let mips_Wired_FIELDS = define_record "mips_Wired"
  ["Wired","(8)word";
   "wired'rst","(24)word"];;

let mips_EntryLo_FIELDS = define_record "mips_EntryLo"
  ["C","(3)word";
   "D","bool";
   "G","bool";
   "PFN","(28)word";
   "V","bool";
   "entrylo'rst","(30)word"];;

let mips_PageMask_FIELDS = define_record "mips_PageMask"
  ["Mask","(12)word";
   "pagemask'rst","(20)word"];;

let mips_EntryHi_FIELDS = define_record "mips_EntryHi"
  ["ASID","(8)word";
   "R","(2)word";
   "VPN2","(27)word";
   "entryhi'rst","(27)word"];;

let mips_StatusRegister_FIELDS = define_record "mips_StatusRegister"
  ["BEV","bool";
   "CU0","bool";
   "CU1","bool";
   "ERL","bool";
   "EXL","bool";
   "FR","bool";
   "IE","bool";
   "IM","(8)word";
   "KSU","(2)word";
   "KX","bool";
   "RE","bool";
   "SX","bool";
   "UX","bool";
   "statusregister'rst","(11)word"];;

let mips_ConfigRegister_FIELDS = define_record "mips_ConfigRegister"
  ["AR","(3)word";
   "AT","(2)word";
   "BE","bool";
   "K0","(3)word";
   "M","bool";
   "MT","(3)word";
   "configregister'rst","(19)word"];;

let mips_ConfigRegister1_FIELDS = define_record "mips_ConfigRegister1"
  ["C2","bool";
   "CA","bool";
   "DA","(3)word";
   "DL","(3)word";
   "DS","(3)word";
   "EP","bool";
   "FP","bool";
   "IA","(3)word";
   "IL","(3)word";
   "IS","(3)word";
   "M","bool";
   "MD","bool";
   "MMUSize","(6)word";
   "PC","bool";
   "WR","bool"];;

let mips_ConfigRegister2_FIELDS = define_record "mips_ConfigRegister2"
  ["M","bool";
   "SA","(4)word";
   "SL","(4)word";
   "SS","(4)word";
   "SU","(4)word";
   "TA","(4)word";
   "TL","(4)word";
   "TS","(4)word";
   "TU","(3)word"];;

let mips_ConfigRegister3_FIELDS = define_record "mips_ConfigRegister3"
  ["DSPP","bool";
   "LPA","bool";
   "M","bool";
   "MT","bool";
   "SM","bool";
   "SP","bool";
   "TL","bool";
   "ULRI","bool";
   "VEIC","bool";
   "VInt","bool";
   "configregister3'rst","(22)word"];;

let mips_ConfigRegister6_FIELDS = define_record "mips_ConfigRegister6"
  ["LTLB","bool";
   "TLBSize","(16)word";
   "configregister6'rst","(15)word"];;

let mips_CauseRegister_FIELDS = define_record "mips_CauseRegister"
  ["BD","bool";
   "CE","(2)word";
   "ExcCode","(5)word";
   "IP","(8)word";
   "TI","bool";
   "causeregister'rst","(15)word"];;

let mips_Context_FIELDS = define_record "mips_Context"
  ["BadVPN2","(19)word";
   "PTEBase","(41)word";
   "context'rst","(4)word"];;

let mips_XContext_FIELDS = define_record "mips_XContext"
  ["BadVPN2","(27)word";
   "PTEBase","(31)word";
   "R","(2)word";
   "xcontext'rst","(4)word"];;

let mips_HWREna_FIELDS = define_record "mips_HWREna"
  ["CC","bool";
   "CCRes","bool";
   "CPUNum","bool";
   "UL","bool";
   "hwrena'rst","(28)word"];;

let mips_CP0_FIELDS = define_record "mips_CP0"
  ["BadVAddr","(64)word";
   "Cause","mips_CauseRegister";
   "Compare","(32)word";
   "Config","mips_ConfigRegister";
   "Config1","mips_ConfigRegister1";
   "Config2","mips_ConfigRegister2";
   "Config3","mips_ConfigRegister3";
   "Config6","mips_ConfigRegister6";
   "Context","mips_Context";
   "Count","(32)word";
   "Debug","(32)word";
   "EPC","(64)word";
   "EntryHi","mips_EntryHi";
   "EntryLo0","mips_EntryLo";
   "EntryLo1","mips_EntryLo";
   "ErrCtl","(32)word";
   "ErrorEPC","(64)word";
   "HWREna","mips_HWREna";
   "Index","mips_Index";
   "LLAddr","(64)word";
   "PRId","(32)word";
   "PageMask","mips_PageMask";
   "Random","mips_Random";
   "Status","mips_StatusRegister";
   "UsrLocal","(64)word";
   "Wired","mips_Wired";
   "XContext","mips_XContext"];;

let mips_FCSR_FIELDS = define_record "mips_FCSR"
  ["ABS2008","bool";
   "CauseE","bool";
   "CauseI","bool";
   "CauseO","bool";
   "CauseU","bool";
   "CauseV","bool";
   "CauseZ","bool";
   "EnableI","bool";
   "EnableO","bool";
   "EnableU","bool";
   "EnableV","bool";
   "EnableZ","bool";
   "FCC","(8)word";
   "FS","bool";
   "FlagI","bool";
   "FlagO","bool";
   "FlagU","bool";
   "FlagV","bool";
   "FlagZ","bool";
   "NAN2008","bool";
   "RM","(2)word";
   "fcsr'rst","(3)word"];;

let mips_FIR_FIELDS = define_record "mips_FIR"
  ["ASE","bool";
   "D","bool";
   "F64","bool";
   "L","bool";
   "PS","bool";
   "PrID","(8)word";
   "Rev","(8)word";
   "S","bool";
   "W","bool";
   "fir'rst","(9)word"];;

let mips_Branch_INDUCT,mips_Branch_RECURSION =
  define_datatype
  "mips_Branch = mips_BEQ ((5)word#(5)word#(16)word)
     | mips_BEQL ((5)word#(5)word#(16)word) | mips_BGEZ ((5)word#(16)word)
     | mips_BGEZAL ((5)word#(16)word) | mips_BGEZALL ((5)word#(16)word)
     | mips_BGEZL ((5)word#(16)word) | mips_BGTZ ((5)word#(16)word)
     | mips_BGTZL ((5)word#(16)word) | mips_BLEZ ((5)word#(16)word)
     | mips_BLEZL ((5)word#(16)word) | mips_BLTZ ((5)word#(16)word)
     | mips_BLTZAL ((5)word#(16)word) | mips_BLTZALL ((5)word#(16)word)
     | mips_BLTZL ((5)word#(16)word) | mips_BNE ((5)word#(5)word#(16)word)
     | mips_BNEL ((5)word#(5)word#(16)word) | mips_J ((26)word)
     | mips_JAL ((26)word) | mips_JALR ((5)word#(5)word)
     | mips_JR ((5)word)";;

let mips_CP_INDUCT,mips_CP_RECURSION =
  define_datatype
  "mips_CP = mips_DMFC0 ((5)word#(5)word#(3)word)
     | mips_DMTC0 ((5)word#(5)word#(3)word)
     | mips_MFC0 ((5)word#(5)word#(3)word)
     | mips_MTC0 ((5)word#(5)word#(3)word)";;

let mips_Store_INDUCT,mips_Store_RECURSION =
  define_datatype
  "mips_Store = mips_SB ((5)word#(5)word#(16)word)
     | mips_SC ((5)word#(5)word#(16)word)
     | mips_SCD ((5)word#(5)word#(16)word)
     | mips_SD ((5)word#(5)word#(16)word)
     | mips_SDL ((5)word#(5)word#(16)word)
     | mips_SDR ((5)word#(5)word#(16)word)
     | mips_SH ((5)word#(5)word#(16)word)
     | mips_SW ((5)word#(5)word#(16)word)
     | mips_SWL ((5)word#(5)word#(16)word)
     | mips_SWR ((5)word#(5)word#(16)word)";;

let mips_Load_INDUCT,mips_Load_RECURSION =
  define_datatype
  "mips_Load = mips_LB ((5)word#(5)word#(16)word)
     | mips_LBU ((5)word#(5)word#(16)word)
     | mips_LD ((5)word#(5)word#(16)word)
     | mips_LDL ((5)word#(5)word#(16)word)
     | mips_LDR ((5)word#(5)word#(16)word)
     | mips_LH ((5)word#(5)word#(16)word)
     | mips_LHU ((5)word#(5)word#(16)word)
     | mips_LL ((5)word#(5)word#(16)word)
     | mips_LLD ((5)word#(5)word#(16)word)
     | mips_LW ((5)word#(5)word#(16)word)
     | mips_LWL ((5)word#(5)word#(16)word)
     | mips_LWR ((5)word#(5)word#(16)word)
     | mips_LWU ((5)word#(5)word#(16)word)";;

let mips_Trap_INDUCT,mips_Trap_RECURSION =
  define_datatype
  "mips_Trap = mips_TEQ ((5)word#(5)word) | mips_TEQI ((5)word#(16)word)
     | mips_TGE ((5)word#(5)word) | mips_TGEI ((5)word#(16)word)
     | mips_TGEIU ((5)word#(16)word) | mips_TGEU ((5)word#(5)word)
     | mips_TLT ((5)word#(5)word) | mips_TLTI ((5)word#(16)word)
     | mips_TLTIU ((5)word#(16)word) | mips_TLTU ((5)word#(5)word)
     | mips_TNE ((5)word#(5)word) | mips_TNEI ((5)word#(16)word)";;

let mips_Shift_INDUCT,mips_Shift_RECURSION =
  define_datatype
  "mips_Shift = mips_DSLL ((5)word#(5)word#(5)word)
     | mips_DSLL32 ((5)word#(5)word#(5)word)
     | mips_DSLLV ((5)word#(5)word#(5)word)
     | mips_DSRA ((5)word#(5)word#(5)word)
     | mips_DSRA32 ((5)word#(5)word#(5)word)
     | mips_DSRAV ((5)word#(5)word#(5)word)
     | mips_DSRL ((5)word#(5)word#(5)word)
     | mips_DSRL32 ((5)word#(5)word#(5)word)
     | mips_DSRLV ((5)word#(5)word#(5)word)
     | mips_SLL ((5)word#(5)word#(5)word)
     | mips_SLLV ((5)word#(5)word#(5)word)
     | mips_SRA ((5)word#(5)word#(5)word)
     | mips_SRAV ((5)word#(5)word#(5)word)
     | mips_SRL ((5)word#(5)word#(5)word)
     | mips_SRLV ((5)word#(5)word#(5)word)";;

let mips_MultDiv_INDUCT,mips_MultDiv_RECURSION =
  define_datatype
  "mips_MultDiv = mips_DDIV ((5)word#(5)word) | mips_DDIVU ((5)word#(5)word)
     | mips_DIV ((5)word#(5)word) | mips_DIVU ((5)word#(5)word)
     | mips_DMULT ((5)word#(5)word) | mips_DMULTU ((5)word#(5)word)
     | mips_MADD ((5)word#(5)word) | mips_MADDU ((5)word#(5)word)
     | mips_MFHI ((5)word) | mips_MFLO ((5)word)
     | mips_MSUB ((5)word#(5)word) | mips_MSUBU ((5)word#(5)word)
     | mips_MTHI ((5)word) | mips_MTLO ((5)word)
     | mips_MUL ((5)word#(5)word#(5)word) | mips_MULT ((5)word#(5)word)
     | mips_MULTU ((5)word#(5)word)";;

let mips_ArithR_INDUCT,mips_ArithR_RECURSION =
  define_datatype
  "mips_ArithR = mips_ADD ((5)word#(5)word#(5)word)
     | mips_ADDU ((5)word#(5)word#(5)word)
     | mips_AND ((5)word#(5)word#(5)word)
     | mips_DADD ((5)word#(5)word#(5)word)
     | mips_DADDU ((5)word#(5)word#(5)word)
     | mips_DSUB ((5)word#(5)word#(5)word)
     | mips_DSUBU ((5)word#(5)word#(5)word)
     | mips_MOVN ((5)word#(5)word#(5)word)
     | mips_MOVZ ((5)word#(5)word#(5)word)
     | mips_NOR ((5)word#(5)word#(5)word)
     | mips_OR ((5)word#(5)word#(5)word)
     | mips_SLT ((5)word#(5)word#(5)word)
     | mips_SLTU ((5)word#(5)word#(5)word)
     | mips_SUB ((5)word#(5)word#(5)word)
     | mips_SUBU ((5)word#(5)word#(5)word)
     | mips_XOR ((5)word#(5)word#(5)word)";;

let mips_ArithI_INDUCT,mips_ArithI_RECURSION =
  define_datatype
  "mips_ArithI = mips_ADDI ((5)word#(5)word#(16)word)
     | mips_ADDIU ((5)word#(5)word#(16)word)
     | mips_ANDI ((5)word#(5)word#(16)word)
     | mips_DADDI ((5)word#(5)word#(16)word)
     | mips_DADDIU ((5)word#(5)word#(16)word) | mips_LUI ((5)word#(16)word)
     | mips_ORI ((5)word#(5)word#(16)word)
     | mips_SLTI ((5)word#(5)word#(16)word)
     | mips_SLTIU ((5)word#(5)word#(16)word)
     | mips_XORI ((5)word#(5)word#(16)word)";;

let mips_COP1_INDUCT,mips_COP1_RECURSION =
  define_datatype
  "mips_COP1 = mips_ABS_D ((5)word#(5)word) | mips_ABS_S ((5)word#(5)word)
     | mips_ADD_D ((5)word#(5)word#(5)word)
     | mips_ADD_S ((5)word#(5)word#(5)word) | mips_BC1F ((16)word#(3)word)
     | mips_BC1FL ((16)word#(3)word) | mips_BC1T ((16)word#(3)word)
     | mips_BC1TL ((16)word#(3)word) | mips_CEIL_L_D ((5)word#(5)word)
     | mips_CEIL_L_S ((5)word#(5)word) | mips_CEIL_W_D ((5)word#(5)word)
     | mips_CEIL_W_S ((5)word#(5)word) | mips_CFC1 ((5)word#(5)word)
     | mips_CTC1 ((5)word#(5)word) | mips_CVT_D_L ((5)word#(5)word)
     | mips_CVT_D_S ((5)word#(5)word) | mips_CVT_D_W ((5)word#(5)word)
     | mips_CVT_L_D ((5)word#(5)word) | mips_CVT_L_S ((5)word#(5)word)
     | mips_CVT_S_D ((5)word#(5)word) | mips_CVT_S_L ((5)word#(5)word)
     | mips_CVT_S_W ((5)word#(5)word) | mips_CVT_W_D ((5)word#(5)word)
     | mips_CVT_W_S ((5)word#(5)word)
     | mips_C_cond_D ((5)word#(5)word#(3)word#(3)word)
     | mips_C_cond_S ((5)word#(5)word#(3)word#(3)word)
     | mips_DIV_D ((5)word#(5)word#(5)word)
     | mips_DIV_S ((5)word#(5)word#(5)word) | mips_DMFC1 ((5)word#(5)word)
     | mips_DMTC1 ((5)word#(5)word) | mips_FLOOR_L_D ((5)word#(5)word)
     | mips_FLOOR_L_S ((5)word#(5)word) | mips_FLOOR_W_D ((5)word#(5)word)
     | mips_FLOOR_W_S ((5)word#(5)word)
     | mips_LDC1 ((5)word#(16)word#(5)word)
     | mips_LDXC1 ((5)word#(5)word#(5)word)
     | mips_LWC1 ((5)word#(16)word#(5)word)
     | mips_LWXC1 ((5)word#(5)word#(5)word)
     | mips_MADD_D ((5)word#(5)word#(5)word#(5)word)
     | mips_MADD_S ((5)word#(5)word#(5)word#(5)word)
     | mips_MFC1 ((5)word#(5)word) | mips_MOVF ((5)word#(5)word#(3)word)
     | mips_MOVF_D ((5)word#(5)word#(3)word)
     | mips_MOVF_S ((5)word#(5)word#(3)word)
     | mips_MOVN_D ((5)word#(5)word#(5)word)
     | mips_MOVN_S ((5)word#(5)word#(5)word)
     | mips_MOVT ((5)word#(5)word#(3)word)
     | mips_MOVT_D ((5)word#(5)word#(3)word)
     | mips_MOVT_S ((5)word#(5)word#(3)word)
     | mips_MOVZ_D ((5)word#(5)word#(5)word)
     | mips_MOVZ_S ((5)word#(5)word#(5)word) | mips_MOV_D ((5)word#(5)word)
     | mips_MOV_S ((5)word#(5)word)
     | mips_MSUB_D ((5)word#(5)word#(5)word#(5)word)
     | mips_MSUB_S ((5)word#(5)word#(5)word#(5)word)
     | mips_MTC1 ((5)word#(5)word) | mips_MUL_D ((5)word#(5)word#(5)word)
     | mips_MUL_S ((5)word#(5)word#(5)word) | mips_NEG_D ((5)word#(5)word)
     | mips_NEG_S ((5)word#(5)word) | mips_ROUND_L_D ((5)word#(5)word)
     | mips_ROUND_L_S ((5)word#(5)word) | mips_ROUND_W_D ((5)word#(5)word)
     | mips_ROUND_W_S ((5)word#(5)word)
     | mips_SDC1 ((5)word#(16)word#(5)word)
     | mips_SDXC1 ((5)word#(5)word#(5)word) | mips_SQRT_D ((5)word#(5)word)
     | mips_SQRT_S ((5)word#(5)word) | mips_SUB_D ((5)word#(5)word#(5)word)
     | mips_SUB_S ((5)word#(5)word#(5)word)
     | mips_SWC1 ((5)word#(16)word#(5)word)
     | mips_SWXC1 ((5)word#(5)word#(5)word)
     | mips_TRUNC_L_D ((5)word#(5)word) | mips_TRUNC_L_S ((5)word#(5)word)
     | mips_TRUNC_W_D ((5)word#(5)word) | mips_TRUNC_W_S ((5)word#(5)word)
     | mips_UnknownFPInstruction";;

let mips_instruction_INDUCT,mips_instruction_RECURSION =
  define_datatype
  "mips_instruction = mips_ArithI mips_ArithI | mips_ArithR mips_ArithR
     | mips_BREAK | mips_Branch mips_Branch
     | mips_CACHE ((5)word#(5)word#(16)word) | mips_COP1 mips_COP1
     | mips_CP mips_CP | mips_ERET | mips_Load mips_Load
     | mips_MultDiv mips_MultDiv | mips_RDHWR ((5)word#(5)word)
     | mips_ReservedInstruction | mips_SYNC ((5)word) | mips_SYSCALL
     | mips_Shift mips_Shift | mips_Store mips_Store | mips_TLBP
     | mips_TLBR | mips_TLBWI | mips_TLBWR | mips_Trap mips_Trap
     | mips_Unpredictable | mips_WAIT";;

let mips_exception_INDUCT,mips_exception_RECURSION =
  define_datatype
  "mips_exception = mips_NoException | mips_UNPREDICTABLE ((char)list)";;

let mips_state_FIELDS = define_record "mips_state"
  ["BranchDelay","(((64)word)option)option";
   "BranchTo","(bool#(64)word)option";
   "CP0","mips_CP0";
   "FGR","(5)word->(64)word";
   "LLbit","(bool)option";
   "MEM","(64)word->(8)word";
   "PC","(64)word";
   "exception","mips_exception";
   "exceptionSignalled","bool";
   "fcsr","mips_FCSR";
   "fir","mips_FIR";
   "gpr","(5)word->(64)word";
   "hi","((64)word)option";
   "lo","((64)word)option"];;

(* the encoder and the step function are the ML of the model, which the port
   does not have: they have no value *)
(* HOL4 mips: Encode *)
cake_declare "mips_Encode" `:mips_instruction->(32)word`;;

(* HOL4 mips_step: NextStateMIPS *)
cake_declare "mips_NextStateMIPS" `:mips_state->(mips_state)option`;;
