(* ======================================================== *)
(*  x64: the x86-64 machine model.
    HOL4's examples/l3-machine-code/x64/model/x64Script.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* ======================================================== *)

let x64_Zreg_INDUCT,x64_Zreg_RECURSION =
  define_datatype
  "x64_Zreg = x64_RAX | x64_RCX | x64_RDX | x64_RBX | x64_RSP | x64_RBP
     | x64_RSI | x64_RDI | x64_zR8 | x64_zR9 | x64_zR10 | x64_zR11
     | x64_zR12 | x64_zR13 | x64_zR14 | x64_zR15";;

let x64_MXCSR_FIELDS = define_record "x64_MXCSR"
  ["DAZ","bool";
   "DE","bool";
   "DM","bool";
   "FZ","bool";
   "IE","bool";
   "IM","bool";
   "OE","bool";
   "OM","bool";
   "PE","bool";
   "PM","bool";
   "RC","(2)word";
   "Reserved","(16)word";
   "UE","bool";
   "UM","bool";
   "ZE","bool";
   "ZM","bool"];;

let x64_Zeflags_INDUCT,x64_Zeflags_RECURSION =
  define_datatype
  "x64_Zeflags = x64_Z_CF | x64_Z_PF | x64_Z_AF | x64_Z_ZF | x64_Z_SF
     | x64_Z_OF";;

let x64_Zsize_INDUCT,x64_Zsize_RECURSION =
  define_datatype
  "x64_Zsize = x64_Z16 | x64_Z32 | x64_Z64 | x64_Z8 bool";;

let x64_Zbase_INDUCT,x64_Zbase_RECURSION =
  define_datatype
  "x64_Zbase = x64_ZnoBase | x64_ZregBase x64_Zreg | x64_ZripBase";;

let x64_Zrm_INDUCT,x64_Zrm_RECURSION =
  define_datatype
  "x64_Zrm = x64_Zm (((2)word#x64_Zreg)option#x64_Zbase#(64)word)
     | x64_Zr x64_Zreg";;

let x64_Zdest_src_INDUCT,x64_Zdest_src_RECURSION =
  define_datatype
  "x64_Zdest_src = x64_Zr_rm (x64_Zreg#x64_Zrm)
     | x64_Zrm_i (x64_Zrm#(64)word) | x64_Zrm_r (x64_Zrm#x64_Zreg)";;

let x64_Zimm_rm_INDUCT,x64_Zimm_rm_RECURSION =
  define_datatype
  "x64_Zimm_rm = x64_Zimm ((64)word) | x64_Zrm x64_Zrm";;

let x64_Zmonop_name_INDUCT,x64_Zmonop_name_RECURSION =
  define_datatype
  "x64_Zmonop_name = x64_Zdec | x64_Zinc | x64_Znot | x64_Zneg";;

let x64_Zbinop_name_INDUCT,x64_Zbinop_name_RECURSION =
  define_datatype
  "x64_Zbinop_name = x64_Zadd | x64_Zor | x64_Zadc | x64_Zsbb | x64_Zand
     | x64_Zsub | x64_Zxor | x64_Zcmp | x64_Zrol | x64_Zror | x64_Zrcl
     | x64_Zrcr | x64_Zshl | x64_Zshr | x64_Ztest | x64_Zsar";;

let x64_Zbit_test_name_INDUCT,x64_Zbit_test_name_RECURSION =
  define_datatype
  "x64_Zbit_test_name = x64_Zbt | x64_Zbts | x64_Zbtr | x64_Zbtc";;

let x64_Zcond_INDUCT,x64_Zcond_RECURSION =
  define_datatype
  "x64_Zcond = x64_Z_O | x64_Z_NO | x64_Z_B | x64_Z_NB | x64_Z_E | x64_Z_NE
     | x64_Z_NA | x64_Z_A | x64_Z_S | x64_Z_NS | x64_Z_P | x64_Z_NP
     | x64_Z_L | x64_Z_NL | x64_Z_NG | x64_Z_G | x64_Z_ALWAYS";;

let x64_sse_binop_INDUCT,x64_sse_binop_RECURSION =
  define_datatype
  "x64_sse_binop = x64_sse_add | x64_sse_sub | x64_sse_mul | x64_sse_div
     | x64_sse_max | x64_sse_min";;

let x64_sse_logic_INDUCT,x64_sse_logic_RECURSION =
  define_datatype
  "x64_sse_logic = x64_sse_and | x64_sse_andn | x64_sse_or | x64_sse_xor";;

let x64_sse_compare_INDUCT,x64_sse_compare_RECURSION =
  define_datatype
  "x64_sse_compare = x64_sse_eq_oq | x64_sse_lt_os | x64_sse_le_os
     | x64_sse_unord_q | x64_sse_neq_uq | x64_sse_nlt_us | x64_sse_nle_us
     | x64_sse_ord_q";;

let x64_xmm_mem_INDUCT,x64_xmm_mem_RECURSION =
  define_datatype
  "x64_xmm_mem = x64_xmm_mem (((2)word#x64_Zreg)option#x64_Zbase#(64)word)
     | x64_xmm_reg ((3)word)";;

let x64_SSE_INDUCT,x64_SSE_RECURSION =
  define_datatype
  "x64_SSE = x64_CMPPD (x64_sse_compare#(3)word#x64_xmm_mem)
     | x64_CMPPS (x64_sse_compare#(3)word#x64_xmm_mem)
     | x64_CMPSD (x64_sse_compare#(3)word#x64_xmm_mem)
     | x64_CMPSS (x64_sse_compare#(3)word#x64_xmm_mem)
     | x64_COMISD ((3)word#x64_xmm_mem) | x64_COMISS ((3)word#x64_xmm_mem)
     | x64_CVTDQ2PD ((3)word#x64_xmm_mem)
     | x64_CVTDQ2PS ((3)word#x64_xmm_mem)
     | x64_CVTPD2DQ (bool#(3)word#x64_xmm_mem)
     | x64_CVTPD2PS ((3)word#x64_xmm_mem)
     | x64_CVTPS2DQ (bool#(3)word#x64_xmm_mem)
     | x64_CVTPS2PD ((3)word#x64_xmm_mem)
     | x64_CVTSD2SI (bool#bool#x64_Zreg#x64_xmm_mem)
     | x64_CVTSD2SS ((3)word#x64_xmm_mem)
     | x64_CVTSI2SD (bool#(3)word#x64_Zrm)
     | x64_CVTSI2SS (bool#(3)word#x64_Zrm)
     | x64_CVTSS2SD ((3)word#x64_xmm_mem)
     | x64_CVTSS2SI (bool#bool#x64_Zreg#x64_xmm_mem)
     | x64_MOVAP_D_S (bool#x64_xmm_mem#x64_xmm_mem)
     | x64_MOVQ (x64_xmm_mem#x64_xmm_mem)
     | x64_MOVSD (x64_xmm_mem#x64_xmm_mem)
     | x64_MOVSS (x64_xmm_mem#x64_xmm_mem)
     | x64_MOVUP_D_S (bool#x64_xmm_mem#x64_xmm_mem)
     | x64_MOV_D_Q (bool#bool#(3)word#x64_Zrm)
     | x64_PCMPEQQ ((3)word#x64_xmm_mem) | x64_PSLLDQ ((3)word#(8)word)
     | x64_PSLLD_imm ((3)word#(8)word) | x64_PSLLQ_imm ((3)word#(8)word)
     | x64_PSLLW_imm ((3)word#(8)word) | x64_PSRAD_imm ((3)word#(8)word)
     | x64_PSRAW_imm ((3)word#(8)word) | x64_PSRLDQ ((3)word#(8)word)
     | x64_PSRLD_imm ((3)word#(8)word) | x64_PSRLQ_imm ((3)word#(8)word)
     | x64_PSRLW_imm ((3)word#(8)word) | x64_SQRTPD ((3)word#x64_xmm_mem)
     | x64_SQRTPS ((3)word#x64_xmm_mem) | x64_SQRTSD ((3)word#x64_xmm_mem)
     | x64_SQRTSS ((3)word#x64_xmm_mem)
     | x64_bin_PD (x64_sse_binop#(3)word#x64_xmm_mem)
     | x64_bin_PS (x64_sse_binop#(3)word#x64_xmm_mem)
     | x64_bin_SD (x64_sse_binop#(3)word#x64_xmm_mem)
     | x64_bin_SS (x64_sse_binop#(3)word#x64_xmm_mem)
     | x64_logic_PD (x64_sse_logic#(3)word#x64_xmm_mem)
     | x64_logic_PS (x64_sse_logic#(3)word#x64_xmm_mem)";;

let x64_instruction_INDUCT,x64_instruction_RECURSION =
  define_datatype
  "x64_instruction = x64_SSE x64_SSE
     | x64_Zbinop (x64_Zbinop_name#x64_Zsize#x64_Zdest_src)
     | x64_Zbit_test (x64_Zbit_test_name#x64_Zsize#x64_Zdest_src)
     | x64_Zcall x64_Zimm_rm | x64_Zclc | x64_Zcmc
     | x64_Zcmpxchg (x64_Zsize#x64_Zrm#x64_Zreg)
     | x64_Zdiv (x64_Zsize#x64_Zrm) | x64_Zidiv (x64_Zsize#x64_Zrm)
     | x64_Zimul (x64_Zsize#x64_Zrm)
     | x64_Zimul2 (x64_Zsize#x64_Zreg#x64_Zrm)
     | x64_Zimul3 (x64_Zsize#x64_Zreg#x64_Zrm#(64)word)
     | x64_Zjcc (x64_Zcond#(64)word) | x64_Zjmp x64_Zrm
     | x64_Zlea (x64_Zsize#x64_Zdest_src) | x64_Zleave
     | x64_Zloop (x64_Zcond#(64)word)
     | x64_Zmonop (x64_Zmonop_name#x64_Zsize#x64_Zrm)
     | x64_Zmov (x64_Zcond#x64_Zsize#x64_Zdest_src)
     | x64_Zmovsx (x64_Zsize#x64_Zdest_src#x64_Zsize)
     | x64_Zmovzx (x64_Zsize#x64_Zdest_src#x64_Zsize)
     | x64_Zmul (x64_Zsize#x64_Zrm) | x64_Znop num | x64_Zpop x64_Zrm
     | x64_Zpush x64_Zimm_rm | x64_Zret ((64)word)
     | x64_Zset (x64_Zcond#bool#x64_Zrm) | x64_Zstc
     | x64_Zxadd (x64_Zsize#x64_Zrm#x64_Zreg)
     | x64_Zxchg (x64_Zsize#x64_Zrm#x64_Zreg)";;

let x64_Zinst_INDUCT,x64_Zinst_RECURSION =
  define_datatype
  "x64_Zinst = x64_Zdec_fail ((char)list)
     | x64_Zfull_inst (((8)word)list#x64_instruction#(((8)word)list)option)";;

let x64_exception_INDUCT,x64_exception_RECURSION =
  define_datatype
  "x64_exception = x64_BadFlagAccess ((char)list) | x64_FAILURE ((char)list)
     | x64_INTERRUPT_EXCEPTION ((8)word) | x64_NoException";;

let x64_state_FIELDS = define_record "x64_state"
  ["EFLAGS","x64_Zeflags->(bool)option";
   "MEM","(64)word->(8)word";
   "MXCSR","x64_MXCSR";
   "REG","x64_Zreg->(64)word";
   "RIP","(64)word";
   "XMM_REG","(3)word->(128)word";
   "exception","x64_exception"];;

(* the numbers of the registers and of the operations: L3 makes a type of
   constants by its numbers *)
(* HOL4 x64: Zreg2num num2Zreg Zbinop_name2num Zcond2num *)
let x64_Zreg2num_def = define_cases
  `(x64_Zreg2num x64_RAX = 0) /\ (x64_Zreg2num x64_RCX = 1) /\
   (x64_Zreg2num x64_RDX = 2) /\ (x64_Zreg2num x64_RBX = 3) /\
   (x64_Zreg2num x64_RSP = 4) /\ (x64_Zreg2num x64_RBP = 5) /\
   (x64_Zreg2num x64_RSI = 6) /\ (x64_Zreg2num x64_RDI = 7) /\
   (x64_Zreg2num x64_zR8 = 8) /\ (x64_Zreg2num x64_zR9 = 9) /\
   (x64_Zreg2num x64_zR10 = 10) /\ (x64_Zreg2num x64_zR11 = 11) /\
   (x64_Zreg2num x64_zR12 = 12) /\ (x64_Zreg2num x64_zR13 = 13) /\
   (x64_Zreg2num x64_zR14 = 14) /\ (x64_Zreg2num x64_zR15 = 15)`;;

let x64_num2Zreg_def = new_definition
  `x64_num2Zreg n = @r. x64_Zreg2num r = n`;;

let x64_Zbinop_name2num_def = define_cases
  `(x64_Zbinop_name2num x64_Zadd = 0) /\ (x64_Zbinop_name2num x64_Zor = 1) /\
   (x64_Zbinop_name2num x64_Zadc = 2) /\ (x64_Zbinop_name2num x64_Zsbb = 3) /\
   (x64_Zbinop_name2num x64_Zand = 4) /\ (x64_Zbinop_name2num x64_Zsub = 5) /\
   (x64_Zbinop_name2num x64_Zxor = 6) /\ (x64_Zbinop_name2num x64_Zcmp = 7) /\
   (x64_Zbinop_name2num x64_Zrol = 8) /\ (x64_Zbinop_name2num x64_Zror = 9) /\
   (x64_Zbinop_name2num x64_Zrcl = 10) /\
   (x64_Zbinop_name2num x64_Zrcr = 11) /\
   (x64_Zbinop_name2num x64_Zshl = 12) /\
   (x64_Zbinop_name2num x64_Zshr = 13) /\
   (x64_Zbinop_name2num x64_Ztest = 14) /\
   (x64_Zbinop_name2num x64_Zsar = 15)`;;

let x64_Zcond2num_def = define_cases
  `(x64_Zcond2num x64_Z_O = 0) /\
   (x64_Zcond2num x64_Z_NO = 1) /\
   (x64_Zcond2num x64_Z_B = 2) /\
   (x64_Zcond2num x64_Z_NB = 3) /\
   (x64_Zcond2num x64_Z_E = 4) /\
   (x64_Zcond2num x64_Z_NE = 5) /\
   (x64_Zcond2num x64_Z_NA = 6) /\
   (x64_Zcond2num x64_Z_A = 7) /\
   (x64_Zcond2num x64_Z_S = 8) /\
   (x64_Zcond2num x64_Z_NS = 9) /\
   (x64_Zcond2num x64_Z_P = 10) /\
   (x64_Zcond2num x64_Z_NP = 11) /\
   (x64_Zcond2num x64_Z_L = 12) /\
   (x64_Zcond2num x64_Z_NL = 13) /\
   (x64_Zcond2num x64_Z_NG = 14) /\
   (x64_Zcond2num x64_Z_G = 15) /\
   (x64_Zcond2num x64_Z_ALWAYS = 16)`;;

(* HOL4 x64: RexReg is_rax e_imm32 *)
let x64_RexReg_def = new_definition
  `x64_RexReg (b,r:(3)word) = x64_num2Zreg ((if b then 8 else 0) + w2n r)`;;

let x64_is_rax_def = new_definition
  `x64_is_rax rm <=> rm = x64_Zr x64_RAX`;;

let x64_e_imm32_def = new_definition
  `x64_e_imm32 (imm:(64)word) =
     if n2w 18446744071562067968 <= imm /\ imm <= n2w 2147483647 then
       [(7 >< 0) imm; (15 >< 8) imm; (23 >< 16) imm; (31 >< 24) imm]
     else []:(8 word)list`;;

(* the encoder and the step function are the ML of the model, which the port
   does not have: they have no value *)
(* HOL4 x64: encode *)
cake_declare "x64_model_encode" `:x64_instruction->(8 word)list`;;

(* HOL4 x64_step: NextStateX64 *)
cake_declare "x64_NextStateX64" `:x64_state->(x64_state)option`;;

(* HOL4 x64_step: read_mem16 read_mem32 read_mem64 RegNot4 RegNot4or5 *)
let x64_read_mem16_def = new_definition
  `x64_read_mem16 (m:(64)word->(8)word) a =
     (m (a + n2w 1) @@ m a):(16)word`;;

let x64_read_mem32_def = new_definition
  `x64_read_mem32 (m:(64)word->(8)word) a =
     ((m (a + n2w 3) @@ m (a + n2w 2)):(16)word @@
      (m (a + n2w 1) @@ m a):(16)word):(32)word`;;

let x64_read_mem64_def = new_definition
  `x64_read_mem64 (m:(64)word->(8)word) a =
     (x64_read_mem32 m (a + n2w 4) @@ x64_read_mem32 m a):(64)word`;;

let x64_RegNot4_def = new_definition
  `x64_RegNot4 (r:(4)word) =
     if (2 >< 0) r = (n2w 4:(3)word) then n2w 0 else r`;;

let x64_RegNot4or5_def = new_definition
  `x64_RegNot4or5 (r:(4)word) =
     if (2 >< 0) r = (n2w 4:(3)word) \/ (2 >< 0) r = (n2w 5:(3)word)
     then n2w 0 else r`;;
