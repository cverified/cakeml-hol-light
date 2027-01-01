(* ======================================================== *)
(*  mips_target: ported from HOL4's
    compiler/encoders/mips/mips_targetScript.sml
    A definition theory, with 18 definitions and 3 theorems.  Needed
    by compiler.ml, mipsProg.ml and mips_config.ml.  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for MIPS.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "lib/alignment.ml";;
needs "lib/mips.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "mips_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: mips_step *)

(* --- The next-state function --- *)

(* --------------------------------------------------------------------------
   Simplifying Assumption for MIPS Branch-Delay Slot
   -------------------------------------------------
   NOTE: The next-state function defined below merges branches with their
   following instruction. This temporal abstraction artificially prevents us
   from considering side-effect events (exceptions) occurring between these two
   instructions. As such, we are assuming that this case is handled correctly
   and we don't attempt to model or verify this behaviour.
   -------------------------------------------------------------------------- *)

let mips_next_def = new_definition
  `mips_next s =
   (let s' = THE (mips_NextStateMIPS s) in
     if IS_SOME (mips_state_BranchDelay s') then THE (mips_NextStateMIPS
       s') else s')`;;

(* --- Valid MIPS states --- *)

let mips_ok_def = new_definition
  `mips_ok ms <=> mips_ConfigRegister_BE (mips_CP0_Config (mips_state_CP0
   ms)) /\ ~(mips_StatusRegister_RE (mips_CP0_Status (mips_state_CP0 ms)))
     /\ mips_StatusRegister_CU1 (mips_CP0_Status (mips_state_CP0
   ms)) /\ mips_FCSR_ABS2008 (mips_state_fcsr ms) /\ ~(mips_FCSR_FS
     (mips_state_fcsr ms)) /\ (mips_FCSR_RM (mips_state_fcsr ms) = (n2w 0)) /\
   (mips_state_BranchDelay ms = NONE) /\ (mips_state_BranchTo ms = NONE) /\
   ~(mips_state_exceptionSignalled ms) /\ (mips_state_exception ms =
     mips_NoException) /\ alignment_aligned 2 (mips_state_PC ms)`;;

(* --- Encode ASM instructions to MIPS bytes. --- *)

(* HOL4 mips_targetScript.sml:40: the ML values that the definitions below
   antiquote *)

let mips_encode_fail_def = new_definition
  `mips_encode_fail = [(mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]`;;

let mips_encode_def = new_definition
  `mips_encode i =
   let w = mips_Encode i in
     [(31 >< 24) w; (23 >< 16) w; (15 >< 8) w; (7 >< 0) w]:word8 list`;;

let mips_bop_r_def = define_cases
  `(mips_bop_r asm_Add = mips_DADDU) /\
   (mips_bop_r asm_Sub = mips_DSUBU) /\
   (mips_bop_r asm_And = mips_AND) /\
   (mips_bop_r asm_Or = mips_OR) /\
   (mips_bop_r asm_Xor = mips_XOR)`;;

let mips_bop_i_def = define_cases
  `(mips_bop_i asm_Add = mips_DADDIU) /\
   (mips_bop_i asm_And = mips_ANDI) /\
   (mips_bop_i asm_Or = mips_ORI) /\
   (mips_bop_i asm_Xor = mips_XORI)`;;

let mips_sh_def = new_definition
  `mips_sh x1 =
     match x1 with
       Lsl -> mips_DSLL
     | Lsr -> mips_DSRL
     | Asr -> mips_DSRA
     | _ -> mips_DSRA`;;

let mips_sh32_def = new_definition
  `mips_sh32 x1' =
     match x1' with
       Lsl -> mips_DSLL32
     | Lsr -> mips_DSRL32
     | Asr -> mips_DSRA32
     | _ -> mips_DSRA32`;;

let mips_shv_def = new_definition
  `mips_shv x1'' =
     match x1'' with
       Lsl -> mips_DSLLV
     | Lsr -> mips_DSRLV
     | Asr -> mips_DSRAV
     | _ -> mips_DSRAV`;;

let mips_memop_def = define_cases
  `(mips_memop asm_Load = INL mips_LD) /\
   (mips_memop asm_Load32 = INL mips_LWU) /\
   (mips_memop asm_Load16 = INL mips_LHU) /\
   (mips_memop asm_Load8 = INL mips_LBU) /\
   (mips_memop asm_Store = INR mips_SD) /\
   (mips_memop asm_Store32 = INR mips_SW) /\
   (mips_memop asm_Store16 = INR mips_SH) /\
   (mips_memop asm_Store8 = INR mips_SB)`;;

let mips_cmp_def = define_cases
  `(mips_cmp asm_Equal = (NONE,mips_BEQ)) /\
   (mips_cmp asm_Less = (SOME (mips_SLT,mips_SLTI),mips_BNE)) /\
   (mips_cmp asm_Lower = (SOME (mips_SLTU,mips_SLTIU),mips_BNE)) /\
   (mips_cmp asm_Test = (SOME (mips_AND,mips_ANDI),mips_BEQ)) /\
   (mips_cmp asm_NotEqual = (NONE,mips_BNE)) /\
   (mips_cmp asm_NotLess = (SOME (mips_SLT,mips_SLTI),mips_BEQ)) /\
   (mips_cmp asm_NotLower = (SOME (mips_SLTU,mips_SLTIU),mips_BEQ)) /\
   (mips_cmp asm_NotTest = (SOME (mips_AND,mips_ANDI),mips_BNE))`;;

let mips_fp_cmp_def = new_definition
  `mips_fp_cmp c n d1 d2 =
     [mips_COP1 (mips_C_cond_D (n2w d1,n2w d2,c,(n2w 0)));
      mips_ArithI (mips_ORI ((n2w 0),n2w n,(n2w 1)));
      mips_COP1 (mips_MOVF (n2w n,(n2w 0),(n2w 0)))]`;;

(* HOL4 mips_targetScript.sml:117-124: the ML values that the definitions
   below antiquote *)

(* HOL4 mips_targetScript.sml:126: the overload temp_reg, which the port
   expands *)
(* HOL4 mips_targetScript.sml:127: the overload temp_reg2, which the port
   expands *)

let mips_ast_def = new_definition
  `mips_ast x1 =
     match x1 with
       asm_Inst asm_Skip -> [(mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w
         0))))]
     | asm_Inst (asm_Const r (i:word64)) ->
         let top = ((63 >< 32) i:word32) and middle = ((31 >< 16) i:word16)
           and bottom = ((15 >< 0) i:word16) in
            if (top = (n2w 0)) /\ (middle = (n2w 0)) then
               [mips_ArithI (mips_ORI ((n2w 0),n2w r,bottom))]
            else if (top = --(n2w 1)) /\ (middle = --(n2w 1)) /\ FAPPLY
              bottom 15 then
               [mips_ArithI (mips_ADDIU ((n2w 0),n2w r,bottom))]
            else if (top = (n2w 0)) /\ ~(FAPPLY middle 15) \/ (top = --(n2w
              1)) /\ FAPPLY middle 15 then
               [mips_ArithI (mips_LUI (n2w r,middle));
                mips_ArithI (mips_XORI (n2w r,n2w r,bottom))]
            else [mips_ArithI (mips_LUI (n2w r,(31 >< 16) top));
                mips_ArithI (mips_ORI (n2w r,n2w r,(15 >< 0) top));
                mips_Shift (mips_DSLL (n2w r,n2w r,(n2w 16)));
                mips_ArithI (mips_ORI (n2w r,n2w r,middle));
                mips_Shift (mips_DSLL (n2w r,n2w r,(n2w 16)));
                mips_ArithI (mips_ORI (n2w r,n2w r,bottom))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
          [mips_ArithR (mips_bop_r bop (n2w r2,n2w r3,n2w r1))]
     | asm_Inst (asm_Arith (asm_Binop asm_Sub r1 r2 (asm_Imm i))) ->
          [mips_ArithI (mips_DADDIU (n2w r2,n2w r1,--(w2w i)))]
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Imm i))) ->
          if (bop = asm_Xor) /\ (i = --(n2w 1)) then
            [mips_ArithR (mips_NOR (n2w r2,(n2w 0),n2w r1))]
          else [mips_ArithI (mips_bop_i bop (n2w r2,n2w r1,w2w i))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Imm i))) ->
          let n = w2n i in
          if sh = Ror then
            if n < 32 then
              [mips_Shift (mips_DSRL (n2w r2,((n2w 1):word5),n2w n));
               mips_Shift (mips_DSLL32 (n2w r2,n2w r1,n2w (32 - n)));
               mips_ArithR (mips_OR (n2w r1,((n2w 1):word5),n2w r1))]
            else if n = 32 then
              [mips_Shift (mips_DSRL32 (n2w r2,((n2w 1):word5),(n2w 0)));
               mips_Shift (mips_DSLL32 (n2w r2,n2w r1,(n2w 0)));
               mips_ArithR (mips_OR (n2w r1,((n2w 1):word5),n2w r1))]
            else [mips_Shift (mips_DSRL32 (n2w r2,((n2w 1):word5),n2w (n -
              32)));
               mips_Shift (mips_DSLL (n2w r2,n2w r1,n2w (64 - n)));
               mips_ArithR (mips_OR (n2w r1,((n2w 1):word5),n2w r1))]
          else let (f,n) = (if n < 32 then (mips_sh,n) else (mips_sh32,n -
            32)) in
              [mips_Shift (f sh (n2w r2,n2w r1,n2w n))]
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Reg r))) ->
          if sh = Ror then
              [mips_ArithI (mips_ORI ((n2w 0),((n2w 30):word5),(n2w 64)));
               mips_ArithR (mips_DSUBU (((n2w 30):word5),n2w r,((n2w
                 30):word5)));
               mips_Shift (mips_DSRLV (n2w r,n2w r2,((n2w 1):word5)));
               mips_Shift (mips_DSLLV (((n2w 30):word5),n2w r2,n2w r1));
               mips_ArithR (mips_OR (n2w r1,((n2w 1):word5),n2w r1))]
          else [mips_Shift (mips_shv sh (n2w r,n2w r2,n2w r1))]
     | asm_Inst (asm_Arith (asm_Div r1 r2 r3)) ->
          [mips_MultDiv (mips_DDIV (n2w r2,n2w r3));
           mips_MultDiv (mips_MFLO (n2w r1))]
     | asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 r4)) ->
          [mips_MultDiv (mips_DMULTU (n2w r3,n2w r4));
           mips_MultDiv (mips_MFHI (n2w r1));
           mips_MultDiv (mips_MFLO (n2w r2))]
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ _)) -> mips_encode_fail
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
          [mips_ArithR (mips_SLTU ((n2w 0),n2w r4,((n2w 1):word5)));
           mips_ArithR (mips_DADDU (n2w r2,n2w r3,n2w r1));
           mips_ArithR (mips_SLTU (n2w r1,n2w r3,n2w r4));
           mips_ArithR (mips_DADDU (n2w r1,((n2w 1):word5),n2w r1));
           mips_ArithR (mips_SLTU (n2w r1,((n2w 1):word5),((n2w 1):word5)));
           mips_ArithR (mips_OR (n2w r4,((n2w 1):word5),n2w r4))]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)) ->
          [mips_ArithR (mips_XOR (n2w r2,n2w r3,((n2w 1):word5)));
           mips_ArithR (mips_NOR (((n2w 1):word5),(n2w 0),((n2w 1):word5)));
           mips_ArithR (mips_DADDU (n2w r2,n2w r3,n2w r1));
           mips_ArithR (mips_XOR (n2w r3,n2w r1,n2w r4));
           mips_ArithR (mips_AND (((n2w 1):word5),n2w r4,n2w r4));
           mips_Shift (mips_DSRL32 (n2w r4,n2w r4,(n2w 31)))]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) ->
          [mips_ArithR (mips_XOR (n2w r2,n2w r3,((n2w 1):word5)));
           mips_ArithR (mips_DSUBU (n2w r2,n2w r3,n2w r1));
           mips_ArithR (mips_XOR (n2w r3,n2w r1,n2w r4));
           mips_ArithR (mips_NOR (n2w r4,(n2w 0),n2w r4));
           mips_ArithR (mips_AND (((n2w 1):word5),n2w r4,n2w r4));
           mips_Shift (mips_DSRL32 (n2w r4,n2w r4,(n2w 31)))]
     | asm_Inst (asm_Mem mop r1 (Addr r2 a)) ->
          (match mips_memop mop with
             INL f -> [mips_Load (f (n2w r2,n2w r1,w2w a))]
           | INR f -> [mips_Store (f (n2w r2,n2w r1,w2w a))])
     | asm_Inst (asm_FP (FPLess n d1 d2)) -> mips_fp_cmp (n2w 4) n d1 d2
     | asm_Inst (asm_FP (FPLessEqual n d1 d2)) -> mips_fp_cmp (n2w 6) n d1
       d2
     | asm_Inst (asm_FP (FPEqual n d1 d2)) -> mips_fp_cmp (n2w 2) n d1 d2
     | asm_Inst (asm_FP (FPMov d1 d2)) -> [mips_COP1 (mips_MOV_D (n2w d1,n2w
       d2))]
     | asm_Inst (asm_FP (FPAbs d1 d2)) -> [mips_COP1 (mips_ABS_D (n2w d1,n2w
       d2))]
     | asm_Inst (asm_FP (FPNeg d1 d2)) -> [mips_COP1 (mips_NEG_D (n2w d1,n2w
       d2))]
     | asm_Inst (asm_FP (FPSqrt d1 d2)) -> [mips_COP1 (mips_SQRT_D (n2w
       d1,n2w d2))]
     | asm_Inst (asm_FP (FPAdd d1 d2 d3)) ->
          [mips_COP1 (mips_ADD_D (n2w d1,n2w d2,n2w d3))]
     | asm_Inst (asm_FP (FPSub d1 d2 d3)) ->
          [mips_COP1 (mips_SUB_D (n2w d1,n2w d2,n2w d3))]
     | asm_Inst (asm_FP (FPMul d1 d2 d3)) ->
          [mips_COP1 (mips_MUL_D (n2w d1,n2w d2,n2w d3))]
     | asm_Inst (asm_FP (FPDiv d1 d2 d3)) ->
          [mips_COP1 (mips_DIV_D (n2w d1,n2w d2,n2w d3))]
     | asm_Inst (asm_FP (FPFma d1 d2 d3)) -> [(mips_Shift (mips_SLL ((n2w
       0),(n2w 0),(n2w 0))))]
     | asm_Inst (asm_FP (FPMovToReg r _ d)) -> [mips_COP1 (mips_DMFC1 (n2w
       r,n2w d))]
     | asm_Inst (asm_FP (FPMovFromReg d r _)) ->
          [mips_COP1 (mips_DMTC1 (n2w r,n2w d))]
     | asm_Inst (asm_FP (FPToInt d1 d2)) ->
          [mips_COP1 (mips_CVT_L_D (n2w d1,n2w d2))]
     | asm_Inst (asm_FP (FPFromInt d1 d2)) ->
          [mips_COP1 (mips_CVT_D_L (n2w d1,n2w d2))]
     | asm_Inst (asm_FP _) -> mips_encode_fail
     | asm_Jump a ->
          if (sw2sw (word_L:18 word):word64) + (n2w 4) <= a /\ a <= (sw2sw
            (word_H:18 word):word64) + (n2w 4) then
            [mips_Branch (mips_BEQ ((n2w 0),(n2w 0),w2w (a >>> 2) - (n2w
              1))); (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
          else let b = a - (n2w 12) in
            [mips_ArithI (mips_ORI ((n2w 31),((n2w 30):word5),(n2w 0)));
             // tmp2 := LR
             mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
             // LR := pc + 12
             mips_ArithI (mips_LUI (((n2w 1):word5),(31 >< 16) b));
             mips_ArithI (mips_ORI (((n2w 1):word5),((n2w 1):word5),(15 ><
               0) b));
             // tmp := a - 12
             mips_ArithR (mips_DADDU ((n2w 31),((n2w 1):word5),((n2w
               1):word5)));
             // tmp := pc + a
             mips_Branch (mips_JR ((n2w 1):word5));
             // pc := tmp
             mips_ArithI (mips_ORI (((n2w 30):word5),(n2w 31),(n2w 0)))]
     // LR := tmp2
     | asm_JumpCmp c r1 (asm_Reg r2) a ->
          (let b = w2w (a >>> 2) - (n2w 2) in
            match mips_cmp c with
               (SOME (f1,_),f2) ->
                  [mips_ArithR (f1 (n2w r1,n2w r2,((n2w 1):word5)));
                   mips_Branch (f2 (((n2w 1):word5),(n2w 0),b));
                   (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
             | (NONE,f) -> [mips_Branch (f (n2w r1,n2w r2,b + (n2w 1)));
               (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))])
     | asm_JumpCmp c r (asm_Imm i) a ->
          (let b = w2w (a >>> 2) - (n2w 2) in
            match mips_cmp c with
               (SOME (_,f1),f2) ->
                  [mips_ArithI (f1 (n2w r,((n2w 1):word5),w2w i));
                   mips_Branch (f2 (((n2w 1):word5),(n2w 0),b));
                   (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
             | (NONE,f) ->
                  [mips_ArithI (mips_DADDIU ((n2w 0),((n2w 1):word5),w2w
                    i));
                   mips_Branch (f (n2w r,((n2w 1):word5),b));
                   (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))])
     | asm_Call a ->
          if (sw2sw (word_L:18 word):word64) + (n2w 4) <= a /\ a <= (sw2sw
            (word_H:18 word):word64) + (n2w 4) then
            [mips_Branch (mips_BGEZAL ((n2w 0),w2w (a >>> 2) - (n2w 1)));
              (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
          else let b = a - (n2w 8) in
            [mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
             // LR := pc + 8
             mips_ArithI (mips_LUI (((n2w 1):word5),(31 >< 16) b));
             mips_ArithI (mips_ORI (((n2w 1):word5),((n2w 1):word5),(15 ><
               0) b));
             // tmp := a - 8
             mips_ArithR (mips_DADDU ((n2w 31),((n2w 1):word5),((n2w
               1):word5)));
             // tmp := pc + a
             mips_Branch (mips_JALR (((n2w 1):word5),(n2w 31)));
             (mips_Shift (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
     // pc := tmp
     // LR := pc
     | asm_JumpReg r -> [mips_Branch (mips_JR (n2w r)); (mips_Shift
       (mips_SLL ((n2w 0),(n2w 0),(n2w 0))))]
     | asm_Loc r i ->
          if r = 31 then
             if (sw2sw (word_L:word16):word64) + (n2w 8) <= i /\ i <= (sw2sw
               (word_H:word16):word64) + (n2w 8) then
               [mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
                // LR := pc + 8
                mips_ArithI (mips_DADDIU ((n2w 31),n2w r,w2w (i - (n2w
                  8))))]
             else
              // r := LR - 8 + i
              let b = i - (n2w 8) in
               [mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
                // LR := pc + 8
                mips_ArithI (mips_LUI (((n2w 1):word5),(31 >< 16) b));
                mips_ArithI (mips_ORI (((n2w 1):word5),((n2w 1):word5),(15
                  >< 0) b));
                // tmp := i - 8
                mips_ArithR (mips_DADDU (((n2w 1):word5),(n2w 31),n2w r))]
          else
           // r := tmp + LR
           if (sw2sw (word_L:word16):word64) + (n2w 12) <= i /\ i <= (sw2sw
             (word_H:word16):word64) + (n2w 12) then
             [mips_ArithI (mips_ORI ((n2w 31),((n2w 1):word5),(n2w 0)));
              // tmp := LR
              mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
              // LR := pc + 12
              mips_ArithI (mips_DADDIU ((n2w 31),n2w r,w2w (i - (n2w 12))));
              // r := LR - 12 + i
              mips_ArithI (mips_ORI (((n2w 1):word5),(n2w 31),(n2w 0)))]
          else
           // LR := tmp
           let b = i - (n2w 12) in
             [mips_ArithI (mips_ORI ((n2w 31),((n2w 1):word5),(n2w 0)));
              // tmp := LR
              mips_Branch (mips_BLTZAL ((n2w 0),(n2w 0)));
              // LR := pc + 12
              mips_ArithI (mips_LUI (n2w r,(31 >< 16) b));
              mips_ArithI (mips_ORI (n2w r,n2w r,(15 >< 0) b));
              // r := i - 12
              mips_ArithR (mips_DADDU (n2w r,(n2w 31),n2w r));
              // r := pc + i
              mips_ArithI (mips_ORI (((n2w 1):word5),(n2w 31),(n2w 0)))]`;;
(* LR := tmp    *)

let mips_enc_def = new_definition
  `mips_enc = (\l. LIST_BIND l mips_encode) o mips_ast`;;

(* --- Configuration for MIPS --- *)

let mips_config_def = new_definition
  `mips_config =
   mk_asm_config MIPS mips_enc T 2 (SOME 31) [0; 1; 25; 26; 27; 28; 29; 30]
     32 0 F
       (\b i. if b IN {INL asm_And,INL asm_Or,INL asm_Xor,INR asm_Test,INR
         asm_NotTest} then
                (n2w 0) <= i /\ i <= (w2w (word_T:word16):word64)
              else (if b = INL asm_Sub then (sw2sw (word_L:word16):word64) <
                i else (sw2sw (word_L:word16):word64) <= i) /\
                   i <= (sw2sw (word_H:word16):word64)) ((sw2sw
                     (word_L:word16):word64),(sw2sw (word_H:word16):word64))
                     ((sw2sw (word_L:word16):word64),(sw2sw
                     (word_H:word16):word64)) ((sw2sw
                     (word_L:word16):word64),(sw2sw (word_H:word16):word64))
                     ((sw2sw (word_L:32 word):word64) + (n2w 12),(sw2sw
                     (word_H:32 word):word64) + (n2w 8)) ((sw2sw (word_L:18
                     word):word64) + (n2w 8),(sw2sw (word_H:18 word):word64) +
                     (n2w 4)) ((sw2sw (word_L:32 word):word64) + (n2w
                     12),(sw2sw (word_H:32 word):word64) + (n2w 8))
   // 32`;;

let mips_proj_def = new_definition
  `mips_proj d s =
   (mips_CP0_Config (mips_state_CP0 s),mips_StatusRegister_RE
     (mips_CP0_Status (mips_state_CP0 s)),mips_StatusRegister_CU1
     (mips_CP0_Status (mips_state_CP0
    s)),mips_FCSR_ABS2008 (mips_state_fcsr s),mips_FCSR_FS (mips_state_fcsr
      s),mips_FCSR_RM (mips_state_fcsr s),mips_FCSR_FCC (mips_state_fcsr
      s),mips_state_exceptionSignalled
    s,mips_state_BranchDelay s,mips_state_BranchTo s,mips_state_exception
      s,mips_state_gpr s,mips_state_lo
    s,mips_state_hi s,mips_state_FGR s,fun2set (mips_state_MEM
      s,d),mips_state_PC s)`;;

let mips_target_def = new_definition
  `mips_target =
   mk_target mips_config mips_next mips_state_PC (\s. mips_state_gpr s o
     n2w) (\s. mips_state_FGR s o n2w) mips_state_MEM mips_ok mips_proj`;;

let mips_reg_ok_def = new_definition
  `mips_reg_ok n = ~(MEM n (asm_config_avoid_regs mips_config))`;;

let mips_reg_ok = GSYM (SIMP_RULE [mips_config_def] mips_reg_ok_def);;

(* HOL4 mips_targetScript.sml:367-368: ML code, not ported *)

(* HOL4 mips_targetScript.sml:370-371: HOL4 computes this statement *)
let mips_config = prove
 (`asm_config_ISA mips_config = MIPS /\ asm_config_encode mips_config =
  mips_enc /\ (asm_config_big_endian mips_config <=> T)
  /\ asm_config_code_alignment mips_config = 2 /\ asm_config_link_reg
  mips_config = SOME 31 /\ asm_config_avoid_regs mips_config = [0; 1; 25; 26;
  27; 28; 29; 30] /\ asm_config_reg_count mips_config = 32
  /\ asm_config_fp_reg_count mips_config = 0 /\ (asm_config_two_reg_arith
  mips_config <=> F) /\ asm_config_valid_imm mips_config =
  (\(b:asm_binop+cmp) (i:64 word). (if b IN INL asm_And INSERT INL asm_Or
  INSERT INL asm_Xor INSERT INR asm_Test INSERT INR asm_NotTest INSERT EMPTY
  then n2w 0 <= i /\ i <= n2w 65535 else (if b = INL asm_Sub then n2w
  18446744073709518848 < i else n2w 18446744073709518848 <= i) /\ i <= n2w
  32767)) /\ asm_config_addr_offset mips_config = (n2w
  18446744073709518848,n2w 32767) /\ asm_config_hw_offset mips_config = (n2w
  18446744073709518848,n2w 32767) /\ asm_config_byte_offset mips_config =
  (n2w 18446744073709518848,n2w 32767) /\ asm_config_jump_offset mips_config
  = (n2w 18446744071562067980,n2w 2147483655) /\ asm_config_cjump_offset
  mips_config = (n2w 18446744073709420552,n2w 131075)
  /\ asm_config_loc_offset mips_config = (n2w 18446744071562067980,n2w
  2147483655)`,
  CHEAT_TAC);;
(* HOL4 mips_targetScript.sml:372-373: HOL4 computes this statement *)
let mips_asm_ok = prove
 (`(asm_ok (asm_Inst asm_Skip) mips_config <=> T) /\ (asm_ok (asm_Inst
  (asm_Const (r:num) (w:64 word))) mips_config <=> r < 32 /\ mips_reg_ok r)
  /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop (b:asm_binop) (r1:num) (r2:num)
  (asm_Reg (r3:num))))) mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 <
  32 /\ mips_reg_ok r2) /\ r3 < 32 /\ mips_reg_ok r3) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_Binop b r1 r2 (asm_Imm w)))) mips_config <=> (r1 < 32
  /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ (b = asm_Xor /\ w =
  --(n2w 1) \/ (if b = asm_And \/ b = asm_Or \/ b = asm_Xor then n2w 0 <= w
  /\ w <= n2w 65535 else (if b = asm_Sub then n2w 18446744073709518848 < w
  else n2w 18446744073709518848 <= w) /\ w <= n2w 32767))) /\ (asm_ok
  (asm_Inst (asm_Arith (asm_Shift (s:ast_shift) r1 r2 (n:64 asm_reg_imm))))
  mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2)
  /\ (match n with asm_Reg r -> r < 32 /\ mips_reg_ok r | asm_Imm i -> ((i:64
  word) = n2w 0 ==> s = Lsl) /\ w2n i < 64)) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_Div r1 r2 r3))) mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 <
  32 /\ mips_reg_ok r2) /\ r3 < 32 /\ mips_reg_ok r3) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_LongMul r1 r2 r3 (r4:num)))) mips_config <=> (r1 < 32
  /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ (r3 < 32
  /\ mips_reg_ok r3) /\ r4 < 32 /\ mips_reg_ok r4) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_LongDiv r1 r2 r3 r4 (r5:num)))) mips_config <=> F)
  /\ (asm_ok (asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4))) mips_config
  <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ (r3 < 32
  /\ mips_reg_ok r3) /\ (r4 < 32 /\ mips_reg_ok r4) /\ ~(r1 = r3) /\ ~(r1 =
  r4)) /\ (asm_ok (asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)))
  mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2)
  /\ (r3 < 32 /\ mips_reg_ok r3) /\ (r4 < 32 /\ mips_reg_ok r4) /\ ~(r1 =
  r3)) /\ (asm_ok (asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)))
  mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2)
  /\ (r3 < 32 /\ mips_reg_ok r3) /\ (r4 < 32 /\ mips_reg_ok r4) /\ ~(r1 =
  r3)) /\ (asm_ok (asm_Inst (asm_Mem asm_Load r1 (Addr r2 w))) mips_config
  <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w
  18446744073709518848 <= w /\ w <= n2w 32767) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Load8 r1 (Addr r2 w))) mips_config <=> (r1 < 32 /\ mips_reg_ok r1)
  /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w 18446744073709518848 <= w /\ w <= n2w
  32767) /\ (asm_ok (asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 w)))
  mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2)
  /\ n2w 18446744073709518848 <= w /\ w <= n2w 32767) /\ (asm_ok (asm_Inst
  (asm_Mem asm_Load32 r1 (Addr r2 w))) mips_config <=> (r1 < 32
  /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w
  18446744073709518848 <= w /\ w <= n2w 32767) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Store r1 (Addr r2 w))) mips_config <=> (r1 < 32 /\ mips_reg_ok r1)
  /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w 18446744073709518848 <= w /\ w <= n2w
  32767) /\ (asm_ok (asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 w)))
  mips_config <=> (r1 < 32 /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2)
  /\ n2w 18446744073709518848 <= w /\ w <= n2w 32767) /\ (asm_ok (asm_Inst
  (asm_Mem asm_Store16 r1 (Addr r2 w))) mips_config <=> (r1 < 32
  /\ mips_reg_ok r1) /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w
  18446744073709518848 <= w /\ w <= n2w 32767) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Store32 r1 (Addr r2 w))) mips_config <=> (r1 < 32 /\ mips_reg_ok r1)
  /\ (r2 < 32 /\ mips_reg_ok r2) /\ n2w 18446744073709518848 <= w /\ w <= n2w
  32767) /\ (asm_ok (asm_Inst (asm_FP (FPLess r (d1:num) (d2:num))))
  mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPLessEqual r d1 d2)))
  mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPEqual r d1 d2)))
  mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMov d1 d2))) mips_config
  <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMovToReg r1 r2 (d:num))))
  mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMovFromReg d r1 r2)))
  mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPToInt r d))) mips_config
  <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPFromInt d r))) mips_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPAbs d1 d2))) mips_config <=> F) /\ (asm_ok
  (asm_Inst (asm_FP (FPNeg d1 d2))) mips_config <=> F) /\ (asm_ok (asm_Inst
  (asm_FP (FPSqrt d1 d2))) mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP
  (FPAdd d1 d2 (d3:num)))) mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP
  (FPSub d1 d2 d3))) mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMul
  d1 d2 d3))) mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPDiv d1 d2
  d3))) mips_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPFma d1 d2 d3)))
  mips_config <=> F) /\ (asm_ok (asm_Jump w) mips_config <=> n2w
  18446744071562067980 <= w /\ w <= n2w 2147483655 /\ alignment_aligned 2 w)
  /\ (asm_ok (asm_JumpCmp (x:cmp) r1 (asm_Reg r2) w) mips_config <=> (n2w
  18446744073709420552 <= w /\ w <= n2w 131075 /\ alignment_aligned 2 w)
  /\ (r1 < 32 /\ mips_reg_ok r1) /\ r2 < 32 /\ mips_reg_ok r2) /\ (asm_ok
  (asm_JumpCmp x r1 (asm_Imm i) w) mips_config <=> (n2w 18446744073709420552
  <= w /\ w <= n2w 131075 /\ alignment_aligned 2 w) /\ (r1 < 32
  /\ mips_reg_ok r1) /\ (if x = asm_Test \/ x = asm_NotTest then n2w 0 <= i
  /\ i <= n2w 65535 else n2w 18446744073709518848 <= i /\ i <= n2w 32767))
  /\ (asm_ok (asm_Call (r6:64 word)) mips_config <=> mips_reg_ok 31 /\ n2w
  18446744071562067980 <= r6 /\ r6 <= n2w 2147483655 /\ alignment_aligned 2
  r6) /\ (asm_ok (asm_JumpReg r) mips_config <=> r < 32 /\ mips_reg_ok r)
  /\ (asm_ok (asm_Loc r w) mips_config <=> (r < 32 /\ mips_reg_ok r) /\ n2w
  18446744071562067980 <= w /\ w <= n2w 2147483655 /\ alignment_aligned 2 w)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
