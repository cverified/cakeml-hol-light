(* ======================================================== *)
(*  riscv: the RISC-V machine model.
    HOL4's examples/l3-machine-code/riscv/model/riscvScript.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* ======================================================== *)

let riscv_rawInstType_INDUCT,riscv_rawInstType_RECURSION =
  define_datatype
  "riscv_rawInstType = riscv_Half ((16)word) | riscv_Word ((32)word)";;

let riscv_ExceptionType_INDUCT,riscv_ExceptionType_RECURSION =
  define_datatype
  "riscv_ExceptionType = riscv_Fetch_Misaligned | riscv_Fetch_Fault
     | riscv_Illegal_Instr | riscv_Breakpoint | riscv_Load_Fault
     | riscv_AMO_Misaligned | riscv_Store_AMO_Fault | riscv_UMode_Env_Call
     | riscv_SMode_Env_Call | riscv_HMode_Env_Call | riscv_MMode_Env_Call";;

let riscv_mcpuid_FIELDS = define_record "riscv_mcpuid"
  ["ArchBase","(2)word";
   "I","bool";
   "M","bool";
   "S","bool";
   "U","bool";
   "mcpuid'rst","(58)word"];;

let riscv_mimpid_FIELDS = define_record "riscv_mimpid"
  ["RVImpl","(48)word";
   "RVSource","(16)word"];;

let riscv_mstatus_FIELDS = define_record "riscv_mstatus"
  ["MFS","(2)word";
   "MIE","bool";
   "MIE1","bool";
   "MIE2","bool";
   "MIE3","bool";
   "MMPRV","bool";
   "MPRV","(2)word";
   "MPRV1","(2)word";
   "MPRV2","(2)word";
   "MPRV3","(2)word";
   "MSD","bool";
   "MXS","(2)word";
   "VM","(5)word";
   "mstatus'rst","(41)word"];;

let riscv_mtdeleg_FIELDS = define_record "riscv_mtdeleg"
  ["Exc_deleg","(16)word";
   "Intr_deleg","(48)word"];;

let riscv_mip_FIELDS = define_record "riscv_mip"
  ["HSIP","bool";
   "HTIP","bool";
   "MSIP","bool";
   "MTIP","bool";
   "SSIP","bool";
   "STIP","bool";
   "mip'rst","(58)word"];;

let riscv_mie_FIELDS = define_record "riscv_mie"
  ["HSIE","bool";
   "HTIE","bool";
   "MSIE","bool";
   "MTIE","bool";
   "SSIE","bool";
   "STIE","bool";
   "mie'rst","(58)word"];;

let riscv_mcause_FIELDS = define_record "riscv_mcause"
  ["EC","(4)word";
   "Int","bool";
   "mcause'rst","(59)word"];;

let riscv_MachineCSR_FIELDS = define_record "riscv_MachineCSR"
  ["mbadaddr","(64)word";
   "mbase","(64)word";
   "mbound","(64)word";
   "mcause","riscv_mcause";
   "mcpuid","riscv_mcpuid";
   "mdbase","(64)word";
   "mdbound","(64)word";
   "mepc","(64)word";
   "mfromhost","(64)word";
   "mhartid","(64)word";
   "mibase","(64)word";
   "mibound","(64)word";
   "mie","riscv_mie";
   "mimpid","riscv_mimpid";
   "mip","riscv_mip";
   "mscratch","(64)word";
   "mstatus","riscv_mstatus";
   "mtdeleg","riscv_mtdeleg";
   "mtime_delta","(64)word";
   "mtimecmp","(64)word";
   "mtohost","(64)word";
   "mtvec","(64)word"];;

let riscv_HypervisorCSR_FIELDS = define_record "riscv_HypervisorCSR"
  ["hbadaddr","(64)word";
   "hcause","riscv_mcause";
   "hepc","(64)word";
   "hscratch","(64)word";
   "hstatus","riscv_mstatus";
   "htdeleg","riscv_mtdeleg";
   "htime_delta","(64)word";
   "htimecmp","(64)word";
   "htvec","(64)word"];;

let riscv_SupervisorCSR_FIELDS = define_record "riscv_SupervisorCSR"
  ["sasid","(64)word";
   "sbadaddr","(64)word";
   "scause","riscv_mcause";
   "sepc","(64)word";
   "sptbr","(64)word";
   "sscratch","(64)word";
   "stime_delta","(64)word";
   "stimecmp","(64)word";
   "stvec","(64)word"];;

let riscv_FPCSR_FIELDS = define_record "riscv_FPCSR"
  ["DZ","bool";
   "FRM","(3)word";
   "NV","bool";
   "NX","bool";
   "OF","bool";
   "UF","bool";
   "fpcsr'rst","(24)word"];;

let riscv_UserCSR_FIELDS = define_record "riscv_UserCSR"
  ["cycle_delta","(64)word";
   "fpcsr","riscv_FPCSR";
   "instret_delta","(64)word";
   "time_delta","(64)word"];;

let riscv_SynchronousTrap_FIELDS = define_record "riscv_SynchronousTrap"
  ["badaddr","((64)word)option";
   "trap","riscv_ExceptionType"];;

let riscv_TransferControl_INDUCT,riscv_TransferControl_RECURSION =
  define_datatype
  "riscv_TransferControl = riscv_BranchTo ((64)word) | riscv_Ereturn
     | riscv_Mrts | riscv_Trap riscv_SynchronousTrap";;

let riscv_StateDelta_FIELDS = define_record "riscv_StateDelta"
  ["addr","((64)word)option";
   "data1","((64)word)option";
   "data2","((64)word)option";
   "exc_taken","bool";
   "fetch_exc","bool";
   "fp_data","((64)word)option";
   "pc","(64)word";
   "rinstr","riscv_rawInstType";
   "st_width","((32)word)option"];;

let riscv_SV_PTE_FIELDS = define_record "riscv_SV_PTE"
  ["PTE_D","bool";
   "PTE_PPNi","(38)word";
   "PTE_R","bool";
   "PTE_SW","(3)word";
   "PTE_T","(4)word";
   "PTE_V","bool";
   "sv_pte'rst","(16)word"];;

let riscv_TLBEntry_FIELDS = define_record "riscv_TLBEntry"
  ["age","(64)word";
   "asid","(6)word";
   "global","bool";
   "pAddr","(64)word";
   "pte","riscv_SV_PTE";
   "pteAddr","(64)word";
   "vAddr","(64)word";
   "vAddrMask","(64)word";
   "vMatchMask","(64)word"];;

let riscv_Internal_INDUCT,riscv_Internal_RECURSION =
  define_datatype
  "riscv_Internal = riscv_FETCH_FAULT ((64)word)
     | riscv_FETCH_MISALIGNED ((64)word)";;

let riscv_System_INDUCT,riscv_System_RECURSION =
  define_datatype
  "riscv_System = riscv_CSRRC ((5)word#(5)word#(12)word)
     | riscv_CSRRCI ((5)word#(5)word#(12)word)
     | riscv_CSRRS ((5)word#(5)word#(12)word)
     | riscv_CSRRSI ((5)word#(5)word#(12)word)
     | riscv_CSRRW ((5)word#(5)word#(12)word)
     | riscv_CSRRWI ((5)word#(5)word#(12)word) | riscv_EBREAK | riscv_ECALL
     | riscv_ERET | riscv_MRTS | riscv_SFENCE_VM ((5)word) | riscv_WFI";;

let riscv_FConv_INDUCT,riscv_FConv_RECURSION =
  define_datatype
  "riscv_FConv = riscv_FCLASS_D ((5)word#(5)word)
     | riscv_FCLASS_S ((5)word#(5)word)
     | riscv_FCVT_D_L ((5)word#(5)word#(3)word)
     | riscv_FCVT_D_LU ((5)word#(5)word#(3)word)
     | riscv_FCVT_D_S ((5)word#(5)word#(3)word)
     | riscv_FCVT_D_W ((5)word#(5)word#(3)word)
     | riscv_FCVT_D_WU ((5)word#(5)word#(3)word)
     | riscv_FCVT_LU_D ((5)word#(5)word#(3)word)
     | riscv_FCVT_LU_S ((5)word#(5)word#(3)word)
     | riscv_FCVT_L_D ((5)word#(5)word#(3)word)
     | riscv_FCVT_L_S ((5)word#(5)word#(3)word)
     | riscv_FCVT_S_D ((5)word#(5)word#(3)word)
     | riscv_FCVT_S_L ((5)word#(5)word#(3)word)
     | riscv_FCVT_S_LU ((5)word#(5)word#(3)word)
     | riscv_FCVT_S_W ((5)word#(5)word#(3)word)
     | riscv_FCVT_S_WU ((5)word#(5)word#(3)word)
     | riscv_FCVT_WU_D ((5)word#(5)word#(3)word)
     | riscv_FCVT_WU_S ((5)word#(5)word#(3)word)
     | riscv_FCVT_W_D ((5)word#(5)word#(3)word)
     | riscv_FCVT_W_S ((5)word#(5)word#(3)word)
     | riscv_FMV_D_X ((5)word#(5)word) | riscv_FMV_S_X ((5)word#(5)word)
     | riscv_FMV_X_D ((5)word#(5)word) | riscv_FMV_X_S ((5)word#(5)word)
     | riscv_FSGNJN_D ((5)word#(5)word#(5)word)
     | riscv_FSGNJN_S ((5)word#(5)word#(5)word)
     | riscv_FSGNJX_D ((5)word#(5)word#(5)word)
     | riscv_FSGNJX_S ((5)word#(5)word#(5)word)
     | riscv_FSGNJ_D ((5)word#(5)word#(5)word)
     | riscv_FSGNJ_S ((5)word#(5)word#(5)word)";;

let riscv_FArith_INDUCT,riscv_FArith_RECURSION =
  define_datatype
  "riscv_FArith = riscv_FADD_D ((5)word#(5)word#(5)word#(3)word)
     | riscv_FADD_S ((5)word#(5)word#(5)word#(3)word)
     | riscv_FDIV_D ((5)word#(5)word#(5)word#(3)word)
     | riscv_FDIV_S ((5)word#(5)word#(5)word#(3)word)
     | riscv_FEQ_D ((5)word#(5)word#(5)word)
     | riscv_FEQ_S ((5)word#(5)word#(5)word)
     | riscv_FLE_D ((5)word#(5)word#(5)word)
     | riscv_FLE_S ((5)word#(5)word#(5)word)
     | riscv_FLT_D ((5)word#(5)word#(5)word)
     | riscv_FLT_S ((5)word#(5)word#(5)word)
     | riscv_FMADD_D ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FMADD_S ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FMAX_D ((5)word#(5)word#(5)word)
     | riscv_FMAX_S ((5)word#(5)word#(5)word)
     | riscv_FMIN_D ((5)word#(5)word#(5)word)
     | riscv_FMIN_S ((5)word#(5)word#(5)word)
     | riscv_FMSUB_D ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FMSUB_S ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FMUL_D ((5)word#(5)word#(5)word#(3)word)
     | riscv_FMUL_S ((5)word#(5)word#(5)word#(3)word)
     | riscv_FNMADD_D ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FNMADD_S ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FNMSUB_D ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FNMSUB_S ((5)word#(5)word#(5)word#(5)word#(3)word)
     | riscv_FSQRT_D ((5)word#(5)word#(3)word)
     | riscv_FSQRT_S ((5)word#(5)word#(3)word)
     | riscv_FSUB_D ((5)word#(5)word#(5)word#(3)word)
     | riscv_FSUB_S ((5)word#(5)word#(5)word#(3)word)";;

let riscv_FPStore_INDUCT,riscv_FPStore_RECURSION =
  define_datatype
  "riscv_FPStore = riscv_FSD ((5)word#(5)word#(12)word)
     | riscv_FSW ((5)word#(5)word#(12)word)";;

let riscv_FPLoad_INDUCT,riscv_FPLoad_RECURSION =
  define_datatype
  "riscv_FPLoad = riscv_FLD ((5)word#(5)word#(12)word)
     | riscv_FLW ((5)word#(5)word#(12)word)";;

let riscv_AMO_INDUCT,riscv_AMO_RECURSION =
  define_datatype
  "riscv_AMO = riscv_AMOADD_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOADD_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOAND_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOAND_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMAXU_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMAXU_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMAX_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMAX_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMINU_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMINU_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMIN_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOMIN_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOOR_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOOR_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOSWAP_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOSWAP_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOXOR_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_AMOXOR_W ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_LR_D ((1)word#(1)word#(5)word#(5)word)
     | riscv_LR_W ((1)word#(1)word#(5)word#(5)word)
     | riscv_SC_D ((1)word#(1)word#(5)word#(5)word#(5)word)
     | riscv_SC_W ((1)word#(1)word#(5)word#(5)word#(5)word)";;

let riscv_Store_INDUCT,riscv_Store_RECURSION =
  define_datatype
  "riscv_Store = riscv_SB ((5)word#(5)word#(12)word)
     | riscv_SD ((5)word#(5)word#(12)word)
     | riscv_SH ((5)word#(5)word#(12)word)
     | riscv_SW ((5)word#(5)word#(12)word)";;

let riscv_Load_INDUCT,riscv_Load_RECURSION =
  define_datatype
  "riscv_Load = riscv_LB ((5)word#(5)word#(12)word)
     | riscv_LBU ((5)word#(5)word#(12)word)
     | riscv_LD ((5)word#(5)word#(12)word)
     | riscv_LH ((5)word#(5)word#(12)word)
     | riscv_LHU ((5)word#(5)word#(12)word)
     | riscv_LW ((5)word#(5)word#(12)word)
     | riscv_LWU ((5)word#(5)word#(12)word)";;

let riscv_Branch_INDUCT,riscv_Branch_RECURSION =
  define_datatype
  "riscv_Branch = riscv_BEQ ((5)word#(5)word#(12)word)
     | riscv_BGE ((5)word#(5)word#(12)word)
     | riscv_BGEU ((5)word#(5)word#(12)word)
     | riscv_BLT ((5)word#(5)word#(12)word)
     | riscv_BLTU ((5)word#(5)word#(12)word)
     | riscv_BNE ((5)word#(5)word#(12)word) | riscv_JAL ((5)word#(20)word)
     | riscv_JALR ((5)word#(5)word#(12)word)";;

let riscv_MulDiv_INDUCT,riscv_MulDiv_RECURSION =
  define_datatype
  "riscv_MulDiv = riscv_DIV ((5)word#(5)word#(5)word)
     | riscv_DIVU ((5)word#(5)word#(5)word)
     | riscv_DIVUW ((5)word#(5)word#(5)word)
     | riscv_DIVW ((5)word#(5)word#(5)word)
     | riscv_MUL ((5)word#(5)word#(5)word)
     | riscv_MULH ((5)word#(5)word#(5)word)
     | riscv_MULHSU ((5)word#(5)word#(5)word)
     | riscv_MULHU ((5)word#(5)word#(5)word)
     | riscv_MULW ((5)word#(5)word#(5)word)
     | riscv_REM ((5)word#(5)word#(5)word)
     | riscv_REMU ((5)word#(5)word#(5)word)
     | riscv_REMUW ((5)word#(5)word#(5)word)
     | riscv_REMW ((5)word#(5)word#(5)word)";;

let riscv_Shift_INDUCT,riscv_Shift_RECURSION =
  define_datatype
  "riscv_Shift = riscv_SLL ((5)word#(5)word#(5)word)
     | riscv_SLLI ((5)word#(5)word#(6)word)
     | riscv_SLLIW ((5)word#(5)word#(5)word)
     | riscv_SLLW ((5)word#(5)word#(5)word)
     | riscv_SRA ((5)word#(5)word#(5)word)
     | riscv_SRAI ((5)word#(5)word#(6)word)
     | riscv_SRAIW ((5)word#(5)word#(5)word)
     | riscv_SRAW ((5)word#(5)word#(5)word)
     | riscv_SRL ((5)word#(5)word#(5)word)
     | riscv_SRLI ((5)word#(5)word#(6)word)
     | riscv_SRLIW ((5)word#(5)word#(5)word)
     | riscv_SRLW ((5)word#(5)word#(5)word)";;

let riscv_ArithR_INDUCT,riscv_ArithR_RECURSION =
  define_datatype
  "riscv_ArithR = riscv_ADD ((5)word#(5)word#(5)word)
     | riscv_ADDW ((5)word#(5)word#(5)word)
     | riscv_AND ((5)word#(5)word#(5)word)
     | riscv_OR ((5)word#(5)word#(5)word)
     | riscv_SLT ((5)word#(5)word#(5)word)
     | riscv_SLTU ((5)word#(5)word#(5)word)
     | riscv_SUB ((5)word#(5)word#(5)word)
     | riscv_SUBW ((5)word#(5)word#(5)word)
     | riscv_XOR ((5)word#(5)word#(5)word)";;

let riscv_ArithI_INDUCT,riscv_ArithI_RECURSION =
  define_datatype
  "riscv_ArithI = riscv_ADDI ((5)word#(5)word#(12)word)
     | riscv_ADDIW ((5)word#(5)word#(12)word)
     | riscv_ANDI ((5)word#(5)word#(12)word)
     | riscv_AUIPC ((5)word#(20)word) | riscv_LUI ((5)word#(20)word)
     | riscv_ORI ((5)word#(5)word#(12)word)
     | riscv_SLTI ((5)word#(5)word#(12)word)
     | riscv_SLTIU ((5)word#(5)word#(12)word)
     | riscv_XORI ((5)word#(5)word#(12)word)";;

let riscv_instruction_INDUCT,riscv_instruction_RECURSION =
  define_datatype
  "riscv_instruction = riscv_AMO riscv_AMO | riscv_ArithI riscv_ArithI
     | riscv_ArithR riscv_ArithR | riscv_Branch riscv_Branch
     | riscv_FArith riscv_FArith | riscv_FConv riscv_FConv
     | riscv_FENCE ((5)word#(5)word#(4)word#(4)word)
     | riscv_FENCE_I ((5)word#(5)word#(12)word) | riscv_FPLoad riscv_FPLoad
     | riscv_FPStore riscv_FPStore | riscv_Internal riscv_Internal
     | riscv_Load riscv_Load | riscv_MulDiv riscv_MulDiv
     | riscv_Shift riscv_Shift | riscv_Store riscv_Store
     | riscv_System riscv_System | riscv_UnknownInstruction";;

let riscv_exception_INDUCT,riscv_exception_RECURSION =
  define_datatype
  "riscv_exception = riscv_INTERNAL_ERROR ((char)list) | riscv_NoException
     | riscv_UNDEFINED ((char)list)";;

let riscv_state_FIELDS = define_record "riscv_state"
  ["MEM8","(64)word->(8)word";
   "c_ExitCode","(8)word->(64)word";
   "c_HCSR","(8)word->riscv_HypervisorCSR";
   "c_MCSR","(8)word->riscv_MachineCSR";
   "c_NextFetch","(8)word->(riscv_TransferControl)option";
   "c_PC","(8)word->(64)word";
   "c_ReserveLoad","(8)word->((64)word)option";
   "c_SCSR","(8)word->riscv_SupervisorCSR";
   "c_Skip","(8)word->(64)word";
   "c_UCSR","(8)word->riscv_UserCSR";
   "c_cycles","(8)word->(64)word";
   "c_fpr","(8)word->(5)word->(64)word";
   "c_gpr","(8)word->(5)word->(64)word";
   "c_instret","(8)word->(64)word";
   "c_tlb","(8)word->(4)word->(riscv_TLBEntry)option";
   "c_update","(8)word->riscv_StateDelta";
   "clock","(64)word";
   "done","bool";
   "exception","riscv_exception";
   "log","(num#(char)list)list";
   "procID","(8)word";
   "totalCore","num"];;

(* the encoder and the step function are the ML of the model, which the port
   does not have: they have no value *)
(* HOL4 riscv: Encode *)
cake_declare "riscv_Encode" `:riscv_instruction->(32)word`;;

(* HOL4 riscv_step: NextRISCV *)
cake_declare "riscv_NextRISCV" `:riscv_state->(riscv_state)option`;;
