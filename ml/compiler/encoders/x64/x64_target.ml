(* ======================================================== *)
(*  x64_target: ported from HOL4's
    compiler/encoders/x64/x64_targetScript.sml  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for x64.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "compiler/encoders/asm/asmSem.ml";;
needs "lib/set_sep.ml";;
needs "lib/x64.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "x64_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: x64_step *)

(* HOL4 x64_targetScript.sml:10: ML code, not ported *)

(* --- The next-state function --- *)

let x64_next_def = new_definition
  `x64_next = THE o x64_NextStateX64`;;

(* --- Valid x64 states --- *)

(* All floating-point exceptions are masked; don't flush to zero and denormals
   are not treated as zero. Rounding mode is TiesToEven *)

let x64_ok_def = new_definition
  `x64_ok ms = (~(x64_MXCSR_FZ (x64_state_MXCSR ms)) /\ x64_MXCSR_PM
  (x64_state_MXCSR ms) /\ x64_MXCSR_UM (x64_state_MXCSR ms) /\ x64_MXCSR_OM
  (x64_state_MXCSR ms) /\ x64_MXCSR_ZM (x64_state_MXCSR
                 ms) /\ x64_MXCSR_DM (x64_state_MXCSR ms) /\ x64_MXCSR_IM
                   (x64_state_MXCSR ms) /\ ~(x64_MXCSR_DAZ (x64_state_MXCSR
                   ms)) /\
                 (x64_MXCSR_RC (x64_state_MXCSR ms) = (n2w 0))
                   /\ (x64_state_exception ms = x64_NoException))`;;

(* --- Encode ASM instructions to x86-64 bytes. --- *)

let total_num2Zreg_def = new_definition
  `total_num2Zreg n = if n < 16 then x64_num2Zreg n else x64_RAX`;;

(* HOL4 x64_targetScript.sml:35: the overload reg, which the port expands *)
(* HOL4 x64_targetScript.sml:36: the overload xr, which the port expands *)

(* HOL4 x64_targetScript.sml:38-40: the overload ld, which the port expands *)

(* HOL4 x64_targetScript.sml:42-44: the overload st, which the port expands *)

let x64_bop_def = define_cases
  `(x64_bop asm_Add = x64_Zadd) /\
   (x64_bop asm_Sub = x64_Zsub) /\
   (x64_bop asm_And = x64_Zand) /\
   (x64_bop asm_Or = x64_Zor) /\
   (x64_bop asm_Xor = x64_Zxor)`;;

let x64_sh_def = define_cases
  `(x64_sh Lsl = x64_Zshl) /\
   (x64_sh Lsr = x64_Zshr) /\
   (x64_sh Asr = x64_Zsar) /\
   (x64_sh Ror = x64_Zror)`;;

let x64_cmp_def = define_cases
  `(x64_cmp asm_Less = x64_Z_L) /\
   (x64_cmp asm_Lower = x64_Z_B) /\
   (x64_cmp asm_Equal = x64_Z_E) /\
   (x64_cmp asm_Test = x64_Z_E) /\
   (x64_cmp asm_NotLess = x64_Z_NL) /\
   (x64_cmp asm_NotLower = x64_Z_NB) /\
   (x64_cmp asm_NotEqual = x64_Z_NE) /\
   (x64_cmp asm_NotTest = x64_Z_NE)`;;

let x64_ast_def = new_definition
  `x64_ast x1 =
     match x1 with
       asm_Inst asm_Skip -> [x64_Znop (1)]
     | asm_Inst (asm_Const r i) ->
         let sz = (if (63 >< 31) i = ((n2w 0):33 word) then x64_Z32 else
           x64_Z64) in
           if i = (n2w 0) then
             [x64_Zbinop (x64_Zxor,(x64_Z32,x64_Zrm_r ((\r. x64_Zr
               (total_num2Zreg r)) r,total_num2Zreg r)))]
           else [x64_Zmov (x64_Z_ALWAYS,sz,x64_Zrm_i ((\r. x64_Zr
             (total_num2Zreg r)) r,i))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
         let a = (x64_Z64,x64_Zrm_r ((\r. x64_Zr (total_num2Zreg r))
           r1,total_num2Zreg r3)) in
           [if (bop = asm_Or) /\ (r2 = r3) then
              x64_Zmov (x64_Z_ALWAYS,a)
            else x64_Zbinop (x64_bop bop,a)]
     | asm_Inst (asm_Arith (asm_Binop bop r _ (asm_Imm i))) ->
         [if (bop = asm_Xor) /\ (i = --(n2w 1)) then
            x64_Zmonop (x64_Znot,x64_Z64,(\r. x64_Zr (total_num2Zreg r)) r)
          else x64_Zbinop (x64_bop bop,x64_Z64,x64_Zrm_i ((\r. x64_Zr
            (total_num2Zreg r)) r,i))]
     | asm_Inst (asm_Arith (asm_Shift sh r _ (asm_Imm i))) ->
         [x64_Zbinop (x64_sh sh,x64_Z64,x64_Zrm_i ((\r. x64_Zr
           (total_num2Zreg r)) r,i))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 _ (asm_Reg r2))) ->
         [x64_Zbinop (x64_sh sh,x64_Z64,x64_Zrm_r ((\r. x64_Zr
           (total_num2Zreg r)) r1,total_num2Zreg r2))]
     | asm_Inst (asm_Arith (asm_Div _ _ _)) -> []
     | asm_Inst (asm_Arith (asm_LongMul _ _ _ r)) -> [x64_Zmul (x64_Z64,(\r.
       x64_Zr (total_num2Zreg r)) r)]
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ r)) -> [x64_Zdiv
       (x64_Z64,(\r. x64_Zr (total_num2Zreg r)) r)]
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
         [x64_Zbinop (x64_Zcmp,x64_Z64,x64_Zrm_i ((\r. x64_Zr
           (total_num2Zreg r)) r4,(n2w 1)));
          x64_Zcmc;
          x64_Zbinop (x64_Zadc,x64_Z64,x64_Zrm_r ((\r. x64_Zr
            (total_num2Zreg r)) r1,total_num2Zreg r3));
          x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
            (total_num2Zreg r)) r4,(n2w 0)));
          x64_Zset (x64_Z_B,T,(\r. x64_Zr (total_num2Zreg r)) r4)]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 _ r2 r3)) ->
         [x64_Zbinop (x64_Zadd,x64_Z64,x64_Zrm_r ((\r. x64_Zr
           (total_num2Zreg r)) r1,total_num2Zreg r2));
          x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
            (total_num2Zreg r)) r3,(n2w 0)));
          x64_Zset (x64_Z_O,T,(\r. x64_Zr (total_num2Zreg r)) r3)]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 _ r2 r3)) ->
         [x64_Zbinop (x64_Zsub,x64_Z64,x64_Zrm_r ((\r. x64_Zr
           (total_num2Zreg r)) r1,total_num2Zreg r2));
          x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
            (total_num2Zreg r)) r3,(n2w 0)));
          x64_Zset (x64_Z_O,T,(\r. x64_Zr (total_num2Zreg r)) r3)]
     | asm_Inst (asm_Mem asm_Load r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z64,(\r1 r2 a.
          x64_Zr_rm (total_num2Zreg r1,x64_Zm (NONE,x64_ZregBase
            (total_num2Zreg r2),a))) r1 r2 a)]
     | asm_Inst (asm_Mem asm_Load32 r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z32,(\r1 r2 a.
          x64_Zr_rm (total_num2Zreg r1,x64_Zm (NONE,x64_ZregBase
            (total_num2Zreg r2),a))) r1 r2 a)]
     | asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 a)) ->
         [x64_Zmovzx (x64_Z16,(\r1 r2 a.
          x64_Zr_rm (total_num2Zreg r1,x64_Zm (NONE,x64_ZregBase
            (total_num2Zreg r2),a))) r1 r2 a,x64_Z64)]
     | asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 a)) ->
         [x64_Zmovzx (x64_Z8 T,(\r1 r2 a.
          x64_Zr_rm (total_num2Zreg r1,x64_Zm (NONE,x64_ZregBase
            (total_num2Zreg r2),a))) r1 r2 a,x64_Z64)]
     | asm_Inst (asm_Mem asm_Store r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z64,(\r1 r2 a.
          x64_Zrm_r (x64_Zm (NONE,x64_ZregBase (total_num2Zreg
            r2),a),total_num2Zreg r1)) r1 r2 a)]
     | asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z32,(\r1 r2 a.
          x64_Zrm_r (x64_Zm (NONE,x64_ZregBase (total_num2Zreg
            r2),a),total_num2Zreg r1)) r1 r2 a)]
     | asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z16,(\r1 r2 a.
          x64_Zrm_r (x64_Zm (NONE,x64_ZregBase (total_num2Zreg
            r2),a),total_num2Zreg r1)) r1 r2 a)]
     | asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 a)) ->
         [x64_Zmov (x64_Z_ALWAYS,x64_Z8 (3 < r1),(\r1 r2 a.
          x64_Zrm_r (x64_Zm (NONE,x64_ZregBase (total_num2Zreg
            r2),a),total_num2Zreg r1)) r1 r2 a)]
     //
     | asm_Inst (asm_FP (FPLess n d1 d2)) ->
        [x64_SSE (x64_COMISD (n2w d1,(\r. x64_xmm_reg (n2w r)) d2));
         x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
           (total_num2Zreg r)) n,(n2w 0)));
         x64_Zjcc (x64_Z_P,(n2w 4));
         x64_Zset (x64_Z_B,T,(\r. x64_Zr (total_num2Zreg r)) n)]
     | asm_Inst (asm_FP (FPLessEqual n d1 d2)) ->
        [x64_SSE (x64_COMISD (n2w d1,(\r. x64_xmm_reg (n2w r)) d2));
         x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
           (total_num2Zreg r)) n,(n2w 0)));
         x64_Zjcc (x64_Z_P,(n2w 4));
         x64_Zset (x64_Z_NA,T,(\r. x64_Zr (total_num2Zreg r)) n)]
     | asm_Inst (asm_FP (FPEqual n d1 d2)) ->
        [x64_SSE (x64_COMISD (n2w d1,(\r. x64_xmm_reg (n2w r)) d2));
         x64_Zmov (x64_Z_ALWAYS,x64_Z32,x64_Zrm_i ((\r. x64_Zr
           (total_num2Zreg r)) n,(n2w 0)));
         x64_Zjcc (x64_Z_P,(n2w 4));
         x64_Zset (x64_Z_E,T,(\r. x64_Zr (total_num2Zreg r)) n)]
     | asm_Inst (asm_FP (FPMov d1 d2)) -> [x64_SSE (x64_MOVSD ((\r.
       x64_xmm_reg (n2w r)) d1,(\r. x64_xmm_reg (n2w r)) d2))]
     | asm_Inst (asm_FP (FPAbs d1 d2)) ->
        [x64_SSE (x64_PCMPEQQ (n2w d1,(\r. x64_xmm_reg (n2w r)) d1));
         x64_SSE (x64_PSRLQ_imm (n2w d1,(n2w 1)));
         x64_SSE (x64_logic_PD (x64_sse_and,n2w d1,(\r. x64_xmm_reg (n2w r))
           d2))]
     | asm_Inst (asm_FP (FPNeg d1 d2)) ->
        [x64_SSE (x64_PCMPEQQ (n2w d1,(\r. x64_xmm_reg (n2w r)) d1));
         x64_SSE (x64_PSLLQ_imm (n2w d1,(n2w 63)));
         x64_SSE (x64_logic_PD (x64_sse_xor,n2w d1,(\r. x64_xmm_reg (n2w r))
           d2))]
     | asm_Inst (asm_FP (FPSqrt d1 d2)) -> [x64_SSE (x64_SQRTSD (n2w d1,(\r.
       x64_xmm_reg (n2w r)) d2))]
     | asm_Inst (asm_FP (FPAdd d1 _ d2)) ->
        [x64_SSE (x64_bin_SD (x64_sse_add,n2w d1,(\r. x64_xmm_reg (n2w r))
          d2))]
     | asm_Inst (asm_FP (FPSub d1 _ d2)) ->
        [x64_SSE (x64_bin_SD (x64_sse_sub,n2w d1,(\r. x64_xmm_reg (n2w r))
          d2))]
     | asm_Inst (asm_FP (FPMul d1 _ d2)) ->
        [x64_SSE (x64_bin_SD (x64_sse_mul,n2w d1,(\r. x64_xmm_reg (n2w r))
          d2))]
     | asm_Inst (asm_FP (FPDiv d1 _ d2)) ->
        [x64_SSE (x64_bin_SD (x64_sse_div,n2w d1,(\r. x64_xmm_reg (n2w r))
          d2))]
     | asm_Inst (asm_FP (FPFma _ _ _)) ->
       [x64_Znop (1)]
     | asm_Inst (asm_FP (FPMovToReg r1 r2 d)) ->
        [x64_SSE (x64_MOV_D_Q (F,T,n2w d,(\r. x64_Zr (total_num2Zreg r))
          r1))]
     | asm_Inst (asm_FP (FPMovFromReg d r1 r2)) ->
        [x64_SSE (x64_MOV_D_Q (T,T,n2w d,(\r. x64_Zr (total_num2Zreg r))
          r1))]
     | asm_Inst (asm_FP (FPToInt d1 d2)) ->
        [x64_SSE (x64_CVTPD2DQ (F,n2w d1,(\r. x64_xmm_reg (n2w r)) d2));
         x64_SSE (x64_PSLLDQ (n2w d1,(n2w 12)));
         x64_SSE (x64_PSRLDQ (n2w d1,(n2w 12)))]
     | asm_Inst (asm_FP (FPFromInt d1 d2)) ->
        [x64_SSE (x64_CVTDQ2PD (n2w d1,(\r. x64_xmm_reg (n2w r)) d2))]
     //
     | asm_Jump a -> [x64_Zjcc (x64_Z_ALWAYS,a - (n2w 5))]
     | asm_JumpCmp cmp r1 (asm_Reg r2) a ->
         [x64_Zbinop ((if is_test cmp then x64_Ztest else x64_Zcmp),x64_Z64,
                  x64_Zrm_r ((\r. x64_Zr (total_num2Zreg r))
                    r1,total_num2Zreg r2));
          x64_Zjcc (x64_cmp cmp,a - (n2w 9))]
     | asm_JumpCmp cmp r (asm_Imm i) a ->
         let width =
           (if ~(is_test cmp) /\ (n2w 0xFFFFFFFFFFFFFF80) <= i /\ i <= (n2w
             0x7F) then
              (n2w 10)
           else if r = 0 then
              (n2w 12)
           else (n2w 13)) in
           [x64_Zbinop ((if is_test cmp then x64_Ztest else
             x64_Zcmp),x64_Z64,x64_Zrm_i ((\r. x64_Zr (total_num2Zreg r))
             r,i));
            x64_Zjcc (x64_cmp cmp,a - width)]
     | asm_Call _ -> []
     | asm_JumpReg r -> [x64_Zjmp ((\r. x64_Zr (total_num2Zreg r)) r)]
     | asm_Loc r i ->
         [x64_Zlea (x64_Z64,x64_Zr_rm (total_num2Zreg r,x64_Zm
           (NONE,(x64_ZripBase,i - (n2w 7)))))]`;;

(* Avoid x64$encode when encoding jcc because it can produce short jumps. *)
let x64_encode_def = new_definition
  `x64_encode i =
     match i with
       x64_Zjcc (cond',imm) ->
        if cond' = x64_Z_ALWAYS then CONS (n2w 0xE9) (x64_e_imm32 imm)
        else if cond' = x64_Z_P then
           // short branch for floating-point compares
           x64_model_encode (x64_Zjcc (cond',imm))
        else APPEND [(n2w 0x0F); (n2w 0x80) || n2w (x64_Zcond2num cond')]
          (x64_e_imm32 imm)
     | i -> x64_model_encode i`;;

let x64_dec_fail_def = new_definition
  `x64_dec_fail = ([(n2w 0)]:word8 list)`;;

let x64_enc_def = new_definition
  `x64_enc i =
   match LIST_BIND (x64_ast i) x64_encode with
      [] -> x64_dec_fail
    | l -> l`;;

(* --- Configuration for x86-64 --- *)

(* HOL4 x64_targetScript.sml:225-227: the ML values that the definitions
   below antiquote *)

let x64_config_def = new_definition
  `x64_config =
   mk_asm_config x86_64 x64_enc F 0 NONE [4; 5] 16 8 T (\b i. (sw2sw
     (word_L:word32):word64) <= i /\ i <= (sw2sw (word_H:word32):word64))
     ((sw2sw (word_L:word32):word64),(sw2sw (word_H:word32):word64)) ((sw2sw
     (word_L:word32):word64),(sw2sw (word_H:word32):word64)) ((sw2sw
     (word_L:word32):word64),(sw2sw (word_H:word32):word64)) ((sw2sw
     (word_L:word32):word64) + (n2w 13),(sw2sw (word_H:word32):word64) +
     (n2w 5)) ((sw2sw (word_L:word32):word64) + (n2w 13),(sw2sw
     (word_H:word32):word64) + (n2w 5)) ((sw2sw (word_L:word32):word64) +
     (n2w 7),(sw2sw (word_H:word32):word64) + (n2w 7))`;;

let x64_proj_def = new_definition
  `x64_proj d s =
   (x64_state_RIP s,x64_state_REG s,x64_state_XMM_REG s,fun2set
     (x64_state_MEM s,d),x64_state_EFLAGS s,x64_state_MXCSR
     s,x64_state_exception
    s)`;;

let x64_target_def = new_definition
  `x64_target =
   mk_target x64_config x64_next x64_state_RIP (\s. x64_state_REG s o
     x64_num2Zreg) (\s n. (63 >< 0) (x64_state_XMM_REG s (n2w n)))
     x64_state_MEM x64_ok x64_proj`;;

(* HOL4 x64_targetScript.sml:269-270: ML code, not ported *)

(* HOL4 x64_targetScript.sml:272: a theorem that HOL4 states as the value of
   an ML expression: x64_config *)
(* HOL4 x64_targetScript.sml:273: a theorem that HOL4 states as the value of
   an ML expression: x64_asm_ok *)

(* and the interface *)
let _ = unhide_overloads ();;
