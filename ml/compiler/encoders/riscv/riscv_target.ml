(* ======================================================== *)
(*  riscv_target: ported from HOL4's
    compiler/encoders/riscv/riscv_targetScript.sml  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for RISC-V.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "lib/alignment.ml";;
needs "lib/riscv.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "riscv_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: riscv_step *)

(* HOL4 riscv_targetScript.sml:10: ML code, not ported *)

let riscv_next_def = new_definition
  `riscv_next s = THE (riscv_NextRISCV s)`;;

(* --- Valid RISC-V states --- *)

(* We assume virtual memory is turned off and a 64-bit architecture (RV64I) *)
let riscv_ok_def = new_definition
  `riscv_ok ms <=>
   (riscv_mstatus_VM (riscv_MachineCSR_mstatus (riscv_state_c_MCSR ms
     (riscv_state_procID ms))) = (n2w 0)) /\
   (riscv_mcpuid_ArchBase (riscv_MachineCSR_mcpuid (riscv_state_c_MCSR ms
     (riscv_state_procID ms))) = (n2w 2)) /\
   (riscv_state_c_NextFetch ms (riscv_state_procID ms) = NONE) /\
   (riscv_state_exception ms = riscv_NoException) /\ alignment_aligned 2
     (riscv_state_c_PC ms (riscv_state_procID ms))`;;

(* --- Encode ASM instructions to RISC-V bytes. --- *)

let riscv_encode_fail_def = new_definition
  `riscv_encode_fail = [riscv_ArithI (riscv_ADDI ((n2w 0),(n2w 0),(n2w 0)))]`;;

let riscv_encode_def = new_definition
  `riscv_encode i =
   let w = riscv_Encode i in
     [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]:word8 list`;;

let riscv_bop_r_def = define_cases
  `(riscv_bop_r asm_Add = riscv_ADD) /\
   (riscv_bop_r asm_Sub = riscv_SUB) /\
   (riscv_bop_r asm_And = riscv_AND) /\
   (riscv_bop_r asm_Or = riscv_OR) /\
   (riscv_bop_r asm_Xor = riscv_XOR)`;;

let riscv_bop_i_def = define_cases
  `(riscv_bop_i asm_Add = riscv_ADDI) /\
   (riscv_bop_i asm_And = riscv_ANDI) /\
   (riscv_bop_i asm_Or = riscv_ORI) /\
   (riscv_bop_i asm_Xor = riscv_XORI)`;;

let riscv_sh_def = define_cases
  `(riscv_sh Lsl = riscv_SLLI) /\
   (riscv_sh Lsr = riscv_SRLI) /\
   (riscv_sh Asr = riscv_SRAI)`;;

let riscv_shv_def = define_cases
  `(riscv_shv Lsl = riscv_SLL) /\
   (riscv_shv Lsr = riscv_SRL) /\
   (riscv_shv Asr = riscv_SRA)`;;

let riscv_memop_def = define_cases
  `(riscv_memop asm_Load = INL riscv_LD) /\
   (riscv_memop asm_Load32 = INL riscv_LWU) /\
   (riscv_memop asm_Load16 = INL riscv_LHU) /\
   (riscv_memop asm_Load8 = INL riscv_LBU) /\
   (riscv_memop asm_Store = INR riscv_SD) /\
   (riscv_memop asm_Store32 = INR riscv_SW) /\
   (riscv_memop asm_Store16 = INR riscv_SH) /\
   (riscv_memop asm_Store8 = INR riscv_SB)`;;

let riscv_const32_def = new_definition
  `riscv_const32 r (i:word32) =
   if FAPPLY i 11 then
     [riscv_ArithI (riscv_LUI (r,word_not ((31 >< 12) i)));
      riscv_ArithI (riscv_XORI (r,r,(11 >< 0) i))]
   else [riscv_ArithI (riscv_LUI (r,(31 >< 12) i));
      riscv_ArithI (riscv_ADDI (r,r,(11 >< 0) i))]`;;

(* HOL4 riscv_targetScript.sml:87-92: the ML values that the definitions
   below antiquote *)

(* HOL4 riscv_targetScript.sml:94: the overload temp_reg, which the port
   expands *)

let riscv_ast_def = new_definition
  `riscv_ast x1 =
     match x1 with
       asm_Inst asm_Skip -> [riscv_ArithI (riscv_ADDI ((n2w 0),(n2w 0),(n2w
         0)))]
     | asm_Inst (asm_Const r (i:word64)) ->
         let imm12 = (11 >< 0) i in
         if i = sw2sw imm12 then
           [riscv_ArithI (riscv_ORI (n2w r,(n2w 0),imm12))]
         else if ((63 >< 32) i = ((n2w 0):word32)) /\ ~(FAPPLY i 31) \/
                 ((63 >< 32) i = --((n2w 1):word32)) /\ FAPPLY i 31 then
           riscv_const32 (n2w r) ((31 >< 0) i)
         else if FAPPLY i 31 then APPEND (APPEND (riscv_const32 ((n2w
           31):word5) ((31 >< 0) i))
           (riscv_const32 (n2w r) (word_not ((63 >< 32) i))))
           [riscv_Shift (riscv_SLLI (n2w r,n2w r,(n2w 32)));
            riscv_ArithR (riscv_XOR (n2w r,n2w r,((n2w 31):word5)))]
         else APPEND (APPEND (riscv_const32 ((n2w 31):word5) ((31 >< 0) i))
           (riscv_const32 (n2w r) ((63 >< 32) i)))
           [riscv_Shift (riscv_SLLI (n2w r,n2w r,(n2w 32)));
            riscv_ArithR (riscv_OR (n2w r,n2w r,((n2w 31):word5)))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
        [riscv_ArithR (riscv_bop_r bop (n2w r1,n2w r2,n2w r3))]
     | asm_Inst (asm_Arith (asm_Binop asm_Sub r1 r2 (asm_Imm i))) ->
        [riscv_ArithI (riscv_ADDI (n2w r1,n2w r2,--(w2w i)))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Imm i))) ->
        [riscv_ArithI (riscv_bop_i bop (n2w r1,n2w r2,w2w i))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Imm i))) ->
        let n = w2n i in
        if sh = Ror then
          [riscv_Shift (riscv_SRLI (((n2w 31):word5),n2w r2,n2w n));
           riscv_Shift (riscv_SLLI (n2w r1,n2w r2,n2w (64 - n)));
           riscv_ArithR (riscv_OR (n2w r1,n2w r1,((n2w 31):word5)))]
        else [riscv_Shift (riscv_sh sh (n2w r1,n2w r2,n2w n))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Reg r))) ->
        if sh = Ror then
          [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w 0),(n2w 64)));
           riscv_ArithR (riscv_SUB (((n2w 31):word5),((n2w 31):word5),n2w
             r));
           riscv_Shift (riscv_SLL (((n2w 31):word5),n2w r2,((n2w
             31):word5)));
           riscv_Shift (riscv_SRL (n2w r1,n2w r2,n2w r));
           riscv_ArithR (riscv_OR (n2w r1,n2w r1,((n2w 31):word5)))]
        else [riscv_Shift (riscv_shv sh (n2w r1,n2w r2,n2w r))]
     | asm_Inst (asm_Arith (asm_Div r1 r2 r3)) ->
        [riscv_MulDiv (riscv_DIV (n2w r1,n2w r2,n2w r3))]
     | asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 r4)) ->
        [riscv_MulDiv (riscv_MULHU (n2w r1,n2w r3,n2w r4));
         riscv_MulDiv (riscv_MUL (n2w r2,n2w r3,n2w r4))]
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ _)) -> riscv_encode_fail
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
        [riscv_ArithR (riscv_SLTU (((n2w 31):word5),(n2w 0),n2w r4));
         riscv_ArithR (riscv_ADD (n2w r1,n2w r2,n2w r3));
         riscv_ArithR (riscv_SLTU (n2w r4,n2w r1,n2w r3));
         riscv_ArithR (riscv_ADD (n2w r1,n2w r1,((n2w 31):word5)));
         riscv_ArithR (riscv_SLTU (((n2w 31):word5),n2w r1,((n2w
           31):word5)));
         riscv_ArithR (riscv_OR (n2w r4,n2w r4,((n2w 31):word5)))]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)) ->
        [riscv_ArithR (riscv_XOR (((n2w 31):word5),n2w r2,n2w r3));
         riscv_ArithI (riscv_XORI (((n2w 31):word5),((n2w 31):word5),--(n2w
           1)));
         riscv_ArithR (riscv_ADD (n2w r1,n2w r2,n2w r3));
         riscv_ArithR (riscv_XOR (n2w r4,n2w r3,n2w r1));
         riscv_ArithR (riscv_AND (n2w r4,((n2w 31):word5),n2w r4));
         riscv_Shift (riscv_SRLI (n2w r4,n2w r4,(n2w 63)))]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) ->
        [riscv_ArithR (riscv_XOR (((n2w 31):word5),n2w r2,n2w r3));
         riscv_ArithR (riscv_SUB (n2w r1,n2w r2,n2w r3));
         riscv_ArithR (riscv_XOR (n2w r4,n2w r3,n2w r1));
         riscv_ArithI (riscv_XORI (n2w r4,n2w r4,--(n2w 1)));
         riscv_ArithR (riscv_AND (n2w r4,((n2w 31):word5),n2w r4));
         riscv_Shift (riscv_SRLI (n2w r4,n2w r4,(n2w 63)))]
     | asm_Inst (asm_Mem mop r1 (Addr r2 a)) ->
         (match riscv_memop mop with
            INL f -> [riscv_Load (f (n2w r1,n2w r2,w2w a))]
          | INR f -> [riscv_Store (f (n2w r2,n2w r1,w2w a))])
     | asm_Inst (asm_FP _) -> riscv_encode_fail
     | asm_Jump a ->
         if (sw2sw (word_L:21 word):word64) <= a /\ a <= (sw2sw (word_H:21
           word):word64) then
            [riscv_Branch (riscv_JAL ((n2w 0),w2w (a >>> 1)))]
         else let imm12 = (11 >< 0) a:word12 in
            [riscv_ArithI (riscv_AUIPC (((n2w 31):word5),(31 >< 12) (a -
              sw2sw imm12)));
             riscv_Branch (riscv_JALR ((n2w 0),((n2w 31):word5),(11 >< 0)
               a))]
     | asm_JumpCmp c r1 (asm_Reg r2) a ->
         (if --(n2w 0xFFC) <= a /\ a <= (n2w 0xFFF) then
           let off12 = w2w (a >>> 1) in
           match c with
              asm_Equal -> [riscv_Branch (riscv_BEQ (n2w r1,n2w r2,off12))]
            | asm_Less -> [riscv_Branch (riscv_BLT (n2w r1,n2w r2,off12))]
            | asm_Lower -> [riscv_Branch (riscv_BLTU (n2w r1,n2w r2,off12))]
            | asm_Test -> [riscv_ArithR (riscv_AND (((n2w 31):word5),n2w
              r1,n2w r2));
                        riscv_Branch (riscv_BEQ (((n2w 31):word5),(n2w
                          0),off12 - (n2w 2)))]
            | asm_NotEqual -> [riscv_Branch (riscv_BNE (n2w r1,n2w
              r2,off12))]
            | asm_NotLess -> [riscv_Branch (riscv_BGE (n2w r1,n2w
              r2,off12))]
            | asm_NotLower -> [riscv_Branch (riscv_BGEU (n2w r1,n2w
              r2,off12))]
            | asm_NotTest -> [riscv_ArithR (riscv_AND (((n2w 31):word5),n2w
              r1,n2w r2));
                           riscv_Branch (riscv_BNE (((n2w 31):word5),(n2w
                             0),off12 - (n2w 2)))]
         else let off20 = w2w (a >>> 1) - (n2w 2) in
           match c with
              asm_Equal -> [riscv_Branch (riscv_BNE (n2w r1,n2w r2,(n2w
                4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Less -> [riscv_Branch (riscv_BGE (n2w r1,n2w r2,(n2w 4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Lower -> [riscv_Branch (riscv_BGEU (n2w r1,n2w r2,(n2w
              4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Test -> [riscv_ArithR (riscv_AND (((n2w 31):word5),n2w
              r1,n2w r2));
                        riscv_Branch (riscv_BNE (((n2w 31):word5),(n2w
                          0),(n2w 4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20 - (n2w 2)))]
            | asm_NotEqual -> [riscv_Branch (riscv_BEQ (n2w r1,n2w r2,(n2w
              4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotLess -> [riscv_Branch (riscv_BLT (n2w r1,n2w r2,(n2w
              4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotLower -> [riscv_Branch (riscv_BLTU (n2w r1,n2w r2,(n2w
              4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotTest -> [riscv_ArithR (riscv_AND (((n2w 31):word5),n2w
              r1,n2w r2));
                           riscv_Branch (riscv_BEQ (((n2w 31):word5),(n2w
                             0),(n2w 4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20 - (n2w
                             2)))])
     | asm_JumpCmp c r (asm_Imm i) a ->
         (if --(n2w 0xFFC) <= a /\ a <= (n2w 0xFFF) then
           let off12 = w2w (a >>> 1) - (n2w 2) in
           match c with
              asm_Equal -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
                0),w2w i));
                        riscv_Branch (riscv_BEQ (n2w r,((n2w
                          31):word5),off12))]
            | asm_Less -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                        riscv_Branch (riscv_BLT (n2w r,((n2w
                          31):word5),off12))]
            | asm_Lower -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                        riscv_Branch (riscv_BLTU (n2w r,((n2w
                          31):word5),off12))]
            | asm_Test -> [riscv_ArithI (riscv_ANDI (((n2w 31):word5),n2w
              r,w2w i));
                        riscv_Branch (riscv_BEQ (((n2w 31):word5),(n2w
                          0),off12))]
            | asm_NotEqual -> [riscv_ArithI (riscv_ORI (((n2w
              31):word5),(n2w 0),w2w i));
                           riscv_Branch (riscv_BNE (n2w r,((n2w
                             31):word5),off12))]
            | asm_NotLess -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                           riscv_Branch (riscv_BGE (n2w r,((n2w
                             31):word5),off12))]
            | asm_NotLower -> [riscv_ArithI (riscv_ORI (((n2w
              31):word5),(n2w 0),w2w i));
                           riscv_Branch (riscv_BGEU (n2w r,((n2w
                             31):word5),off12))]
            | asm_NotTest -> [riscv_ArithI (riscv_ANDI (((n2w 31):word5),n2w
              r,w2w i));
                           riscv_Branch (riscv_BNE (((n2w 31):word5),(n2w
                             0),off12))]
         else let off20 = w2w (a >>> 1) - (n2w 4) in
           match c with
              asm_Equal -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
                0),w2w i));
                        riscv_Branch (riscv_BNE (n2w r,((n2w 31):word5),(n2w
                          4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Less -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                        riscv_Branch (riscv_BGE (n2w r,((n2w 31):word5),(n2w
                          4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Lower -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                        riscv_Branch (riscv_BGEU (n2w r,((n2w
                          31):word5),(n2w 4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_Test -> [riscv_ArithI (riscv_ANDI (((n2w 31):word5),n2w
              r,w2w i));
                        riscv_Branch (riscv_BNE (((n2w 31):word5),(n2w
                          0),(n2w 4)));
                        riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotEqual -> [riscv_ArithI (riscv_ORI (((n2w
              31):word5),(n2w 0),w2w i));
                           riscv_Branch (riscv_BEQ (n2w r,((n2w
                             31):word5),(n2w 4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotLess -> [riscv_ArithI (riscv_ORI (((n2w 31):word5),(n2w
              0),w2w i));
                           riscv_Branch (riscv_BLT (n2w r,((n2w
                             31):word5),(n2w 4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotLower -> [riscv_ArithI (riscv_ORI (((n2w
              31):word5),(n2w 0),w2w i));
                           riscv_Branch (riscv_BLTU (n2w r,((n2w
                             31):word5),(n2w 4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))]
            | asm_NotTest -> [riscv_ArithI (riscv_ANDI (((n2w 31):word5),n2w
              r,w2w i));
                           riscv_Branch (riscv_BEQ (((n2w 31):word5),(n2w
                             0),(n2w 4)));
                           riscv_Branch (riscv_JAL ((n2w 0),off20))])
     | asm_Call a ->
         if (sw2sw (word_L:21 word):word64) <= a /\ a <= (sw2sw (word_H:21
           word):word64) then
            [riscv_Branch (riscv_JAL ((n2w 1),w2w (a >>> 1)))]
         else let imm12 = (11 >< 0) a:word12 in
            [riscv_ArithI (riscv_AUIPC ((n2w 1),(31 >< 12) (a - sw2sw
              imm12)));
             riscv_Branch (riscv_JALR ((n2w 1),(n2w 1),(11 >< 0) a))]
     | asm_JumpReg r -> [riscv_Branch (riscv_JALR ((n2w 0),n2w r,(n2w 0)))]
     | asm_Loc r i ->
         let imm12 = (11 >< 0) i in
         [riscv_ArithI (riscv_AUIPC (n2w r,(31 >< 12) (i - sw2sw imm12)));
          riscv_ArithI (riscv_ADDI (n2w r,n2w r,imm12))]`;;

let riscv_enc_def = new_definition
  `riscv_enc = (\l. LIST_BIND l riscv_encode) o riscv_ast`;;

(* --- Configuration for RISC-V --- *)

let riscv_config_def = new_definition
  `riscv_config =
   mk_asm_config RISC_V riscv_enc F 2 (SOME 1) [0; 2; 3; 4; 31] 32 0 F (\b
     i. (if b = INL asm_Sub then (sw2sw (word_L:word12):word64) < i else (sw2sw
     (word_L:word12):word64) <= i) /\
                          i <= (sw2sw (word_H:word12):word64)) ((sw2sw
                            (word_L:word12):word64),(sw2sw
                            (word_H:word12):word64)) ((sw2sw
                            (word_L:word12):word64),(sw2sw
                            (word_H:word12):word64)) ((sw2sw
                            (word_L:word12):word64),(sw2sw
                            (word_H:word12):word64)) ((sw2sw
                            (word_L:word32):word64),(n2w 0x7FFFF7FF)) ((sw2sw
                            (word_L:21 word):word64) + (n2w 8),(sw2sw
                            (word_H:21 word):word64) + (n2w 4)) ((sw2sw
                            (word_L:word32):word64),(n2w 0x7FFFF7FF))
   // calling conventions: https://riscv.org/specifications/, p109
   // 0 - hardwired zero
   // 2 - stack pointer
   // 3 - global pointer
   // 4 - thread pointer
   // 31 - used by encoder above`;;

let riscv_proj_def = new_definition
  `riscv_proj d s =
   (riscv_mstatus_VM (riscv_MachineCSR_mstatus (riscv_state_c_MCSR s
     (riscv_state_procID s))),riscv_mcpuid_ArchBase (riscv_MachineCSR_mcpuid
    (riscv_state_c_MCSR s (riscv_state_procID s))),riscv_state_c_NextFetch
    s (riscv_state_procID s),riscv_state_exception
    s,riscv_state_c_gpr
    s (riscv_state_procID s),
    fun2set (riscv_state_MEM8 s,d),riscv_state_c_PC
    s (riscv_state_procID s))`;;

let riscv_target_def = new_definition
  `riscv_target =
   mk_target riscv_config riscv_next (\s. riscv_state_c_PC s
     (riscv_state_procID s)) (\s. riscv_state_c_gpr s (riscv_state_procID s)
     o n2w) ARB riscv_state_MEM8 riscv_ok riscv_proj`;;

(* HOL4 riscv_targetScript.sml:329: ML code, not ported *)

(* HOL4 riscv_targetScript.sml:331-332: a theorem that HOL4 states as the
   value of an ML expression: riscv_config *)
(* HOL4 riscv_targetScript.sml:333-334: a theorem that HOL4 states as the
   value of an ML expression: riscv_asm_ok *)

(* and the interface *)
let _ = unhide_overloads ();;
