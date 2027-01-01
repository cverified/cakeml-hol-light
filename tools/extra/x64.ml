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
