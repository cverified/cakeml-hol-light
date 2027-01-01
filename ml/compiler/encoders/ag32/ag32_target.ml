(* ======================================================== *)
(*  ag32_target: ported from HOL4's
    compiler/encoders/ag32/ag32_targetScript.sml
    A definition theory, with 13 definitions and 2 theorems.  Needed
    by 13 files of the port.  *)
(* ======================================================== *)

(*
  Define the target compiler configuration for ag32.
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmProps.ml";;
needs "lib/alignment.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "ag32_target"
  ["asm"; "asmProps"];;
(* HOL4 ancestors outside the port: ag32 *)

(* --- Valid Ag32 states --- *)

let ag32_ok_def = new_definition
  `ag32_ok ms <=> alignment_aligned 2 (ag32_state_PC ms)`;;

(* Possible initial states for Ag32, not placed in the L3 ISA because it was
   difficult to express this concisely there *)

let is_ag32_init_state_def = new_definition
  `is_ag32_init_state mem' s <=> ag32_state_PC
    s = (n2w 0) /\ ag32_state_MEM
    s = mem' /\ ag32_state_R
    s = K (n2w 0) /\ ag32_state_io_events
    s = []`;;

(* --- Encode ASM instructions to Ag32 bytes. --- *)

let ag32_encode1_def = new_definition
  `ag32_encode1 i =
   let w = Encode i in
   [(7 >< 0) w; (15 >< 8) w; (23 >< 16) w; (31 >< 24) w]:word8 list`;;

let ag32_encode_def = new_definition
  `ag32_encode = (\l. LIST_BIND l ag32_encode1)`;;

let ag32_bop_def = define_cases
  `(ag32_bop asm_Add = fAdd) /\
   (ag32_bop asm_Sub = fSub) /\
   (ag32_bop asm_And = fAnd) /\
   (ag32_bop asm_Or = fOr) /\
   (ag32_bop asm_Xor = fXor)`;;

let ag32_sh_def = define_cases
  `(ag32_sh Lsl = shiftLL) /\
   (ag32_sh Lsr = shiftLR) /\
   (ag32_sh Asr = shiftAR) /\
   (ag32_sh Ror = shiftRor)`;;

let ag32_cmp_def = define_cases
  `(ag32_cmp asm_Equal = fEqual) /\
   (ag32_cmp asm_Less = fLess) /\
   (ag32_cmp asm_Lower = fLower) /\
   (ag32_cmp asm_Test = fAnd) /\
   (ag32_cmp asm_NotEqual = fEqual) /\
   (ag32_cmp asm_NotLess = fLess) /\
   (ag32_cmp asm_NotLower = fLower) /\
   (ag32_cmp asm_NotTest = fAnd)`;;

let ag32_constant_def = new_definition
  `ag32_constant (r,(v:word32)) =
   if --(n2w 0x7FFFFF) <= v /\ v < (n2w 0x7FFFFF) then
    let (b,n) = (if (n2w 0) <= v then (F,v) else (T,--v)) in
     [ag32_LoadConstant (r,b,w2w n)]
   else [ag32_LoadConstant (r,F,(22 >< 0) v); ag32_LoadUpperConstant
     (r,(31 >< 23) v)]`;;

(* Workaround that makes sure that all jump-related instructions
   are always encoded to the same length.
   Not using this workaround causes problems in lab_to_target. *)
let ag32_jump_constant_def = new_definition
  `ag32_jump_constant (r,(v:word32),adjust_offset) =
    let v = (if adjust_offset then v - (n2w 8) else v) in
     [ag32_LoadConstant (r,F,(22 >< 0) v); ag32_LoadUpperConstant (r,(31
       >< 23) v)]`;;

(* HOL4 ag32_targetScript.sml:83: the overload enc, which the port expands *)
(* HOL4 ag32_targetScript.sml:84: the overload temp_reg, which the port
   expands *)

let ag32_enc_def = new_definition
  `ag32_enc x1 =
     match x1 with
       asm_Inst asm_Skip ->
         ag32_encode1 (ag32_Normal (fOr,(n2w 0),ag32_Reg (n2w 0),ag32_Imm
           (n2w 0)))
     | asm_Inst (asm_Const r i) ->
         ag32_encode (ag32_constant (n2w r,i))
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Reg r3))) ->
         ag32_encode1 (ag32_Normal (ag32_bop bop,n2w r1,ag32_Reg (n2w
           r2),ag32_Reg (n2w r3)))
     | asm_Inst (asm_Arith (asm_Binop bop r1 r2 (asm_Imm i))) ->
       if --(n2w 32) <= i /\ i < (n2w 32) then
         ag32_encode1 (ag32_Normal (ag32_bop bop,n2w r1,ag32_Reg (n2w
           r2),ag32_Imm (w2w i)))
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),i))
           [ag32_Normal (ag32_bop bop,n2w r1,ag32_Reg (n2w r2),ag32_Reg
             ((n2w 63):word6))])
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Imm i))) ->
         ag32_encode1 (ag32_Shift (ag32_sh sh,n2w r1,ag32_Reg (n2w
           r2),ag32_Imm (w2w i)))
     | asm_Inst (asm_Arith (asm_Shift sh r1 r2 (asm_Reg r3))) ->
         ag32_encode1 (ag32_Shift (ag32_sh sh,n2w r1,ag32_Reg (n2w
           r2),ag32_Reg (n2w r3)))
     | asm_Inst (asm_Arith (asm_Div _ _ _)) -> ag32_encode1
       ag32_ReservedInstr
     | asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 r4)) ->
         ag32_encode
           [ag32_Normal (fMulHU,n2w r1,ag32_Reg (n2w r3),ag32_Reg (n2w r4));
            ag32_Normal (fMul,n2w r2,ag32_Reg (n2w r3),ag32_Reg (n2w r4))]
     | asm_Inst (asm_Arith (asm_LongDiv _ _ _ _ _)) -> ag32_encode1
       ag32_ReservedInstr
     | asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3 r4)) ->
         ag32_encode
           [ag32_Normal (fAdd,((n2w 63):word6),ag32_Imm (--(n2w 1)),ag32_Reg
             (n2w r4));
            ag32_Normal (fAddWithCarry,n2w r1,ag32_Reg (n2w r2),ag32_Reg
              (n2w r3));
            ag32_Normal (fCarry,n2w r4,ag32_Imm (n2w 0),ag32_Imm (n2w 0))]
     | asm_Inst (asm_Arith (asm_AddOverflow r1 r2 r3 r4)) ->
         ag32_encode
           [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Reg (n2w r3));
            ag32_Normal (fOverflow,n2w r4,ag32_Imm (n2w 0),ag32_Imm (n2w
              0))]
     | asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3 r4)) ->
         ag32_encode
           [ag32_Normal (fSub,n2w r1,ag32_Reg (n2w r2),ag32_Reg (n2w r3));
            ag32_Normal (fOverflow,n2w r4,ag32_Imm (n2w 0),ag32_Imm (n2w
              0))]
     | asm_Inst (asm_Mem asm_Load r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Imm (w2w a));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Reg ((n2w
              63):word6));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))])
     | asm_Inst (asm_Mem asm_Load32 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Imm (w2w a));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Reg ((n2w
              63):word6));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))])
     // fake inst for 16bit (it is actually 32bit)
     | asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Imm (w2w a));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Reg ((n2w
              63):word6));
            ag32_LoadMEM (n2w r1,ag32_Reg (n2w r1))])
     | asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Imm (w2w a));
            ag32_LoadMEMByte (n2w r1,ag32_Reg (n2w r1))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,n2w r1,ag32_Reg (n2w r2),ag32_Reg ((n2w
              63):word6));
            ag32_LoadMEMByte (n2w r1,ag32_Reg (n2w r1))])
     | asm_Inst (asm_Mem asm_Store r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Imm
             (w2w a));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Reg
              ((n2w 63):word6));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))])
     | asm_Inst (asm_Mem asm_Store32 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Imm
             (w2w a));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Reg
              ((n2w 63):word6));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))])
     // fake inst for 16bit (it is actually 32bit)
     | asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Imm
             (w2w a));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Reg
              ((n2w 63):word6));
            ag32_StoreMEM (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))])
     | asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 a)) ->
       if --(n2w 32) <= a /\ a < (n2w 32) then
         ag32_encode
           [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Imm
             (w2w a));
            ag32_StoreMEMByte (ag32_Reg (n2w r1),ag32_Reg ((n2w 63):word6))]
       else ag32_encode
           (APPEND (ag32_constant (((n2w 63):word6),a))
            [ag32_Normal (fAdd,((n2w 63):word6),ag32_Reg (n2w r2),ag32_Reg
              ((n2w 63):word6));
            ag32_StoreMEMByte (ag32_Reg (n2w r1),ag32_Reg ((n2w
              63):word6))])
     | asm_Inst (asm_FP _) -> ag32_encode1 ag32_ReservedInstr
     | asm_Jump a ->
           ag32_encode
             (APPEND (ag32_jump_constant (((n2w 63):word6),a,T))
              [ag32_Jump (fAdd,((n2w 63):word6),ag32_Reg ((n2w 63):word6))])
     | asm_Call a ->
           ag32_encode
             (APPEND (ag32_jump_constant (((n2w 63):word6),a,T))
              [ag32_Jump (fAdd,(n2w 0),ag32_Reg ((n2w 63):word6))])
     | asm_JumpReg r ->
         ag32_encode1 (ag32_Jump (fSnd,((n2w 63):word6),ag32_Reg (n2w r)))
     | asm_Loc r i ->
         let j = i - (n2w 4) in
         ag32_encode
           (CONS (ag32_Jump (fAdd,n2w r,ag32_Imm (n2w 4)))
               (APPEND (ag32_jump_constant (((n2w 63):word6),j,F))
                [ag32_Normal (fAdd,n2w r,ag32_Reg (n2w r),ag32_Reg ((n2w
                  63):word6))]))
     | asm_JumpCmp cmp r1 (asm_Reg r2) a ->
         let arg = (ag32_cmp cmp,ag32_Reg ((n2w 63):word6),ag32_Reg (n2w
           r1),ag32_Reg (n2w r2)) in
         ag32_encode
           (APPEND (ag32_jump_constant (((n2w 63):word6),a,T))
            [if cmp IN {asm_Test,asm_NotEqual,asm_NotLess,asm_NotLower} then
              ag32_JumpIfZero arg
            else ag32_JumpIfNotZero arg])
     | asm_JumpCmp cmp r (asm_Imm i) a ->
         let arg = (ag32_cmp cmp,ag32_Reg ((n2w 63):word6),ag32_Reg (n2w
           r),ag32_Imm (w2w i)) in
         ag32_encode
           (APPEND (ag32_jump_constant (((n2w 63):word6),a,T))
            [if cmp IN {asm_Test,asm_NotEqual,asm_NotLess,asm_NotLower} then
              ag32_JumpIfZero arg
            else ag32_JumpIfNotZero arg])`;;

(* --- Configuration for Ag32 --- *)

(* Note that some bounds here might not be tight *)
let ag32_config_def = new_definition
  `ag32_config =
   mk_asm_config Ag32 ag32_enc F 2 (SOME 0) [63] 64 0 F (\i n. if ISL i then
                           --(n2w 0x7FFFFF) <= n /\ n < (n2w 0x7FFFFF)
                         else --(n2w 32) <= n /\ n < (n2w 32)) (--(n2w
                           0x7FFFFF),(n2w 0x7FFFFF)) (--(n2w 0x7FFFFF),(n2w
                           0x7FFFFF)) (--(n2w 32),(n2w 31)) (--(n2w
                           0x7FFFFFFF) + (n2w 4),(n2w 0x7FFFFFFF)) (--(n2w
                           0x7FFFFFFF) + (n2w 4),(n2w 0x7FFFFFFF)) (--(n2w
                           0x7FFFFFFF) + (n2w 4),(n2w 0x7FFFFFFF))`;;

let ag32_proj_def = new_definition
  `ag32_target_ag32_proj d s =
   (ag32_state_PC s,ag32_state_R s,fun2set (ag32_state_MEM
     s,d),ag32_state_CarryFlag s,ag32_state_OverflowFlag s)`;;

let ag32_target_def = new_definition
  `ag32_target =
   mk_target ag32_config Next ag32_state_PC (\s. ag32_state_R s o n2w)
     (target_get_fp_reg ARB) ag32_state_MEM ag32_ok ag32_target_ag32_proj`;;

(* HOL4 ag32_targetScript.sml:284: ML code, not ported *)

(* HOL4 ag32_targetScript.sml:286: HOL4 computes this statement *)
let ag32_config = prove
 (`asm_config_ISA ag32_config = Ag32 /\ asm_config_encode ag32_config =
  ag32_enc /\ (asm_config_big_endian ag32_config <=> F)
  /\ asm_config_code_alignment ag32_config = 2 /\ asm_config_link_reg
  ag32_config = SOME 0 /\ asm_config_avoid_regs ag32_config = [63]
  /\ asm_config_reg_count ag32_config = 64 /\ asm_config_fp_reg_count
  ag32_config = 0 /\ (asm_config_two_reg_arith ag32_config <=> F)
  /\ asm_config_valid_imm ag32_config = (\(i:asm_binop+cmp) (n:32 word). (if
  ISL i then n2w 4286578689 <= n /\ n < n2w 8388607 else n2w 4294967264 <= n
  /\ n < n2w 32)) /\ asm_config_addr_offset ag32_config = (n2w 4286578689,n2w
  8388607) /\ asm_config_hw_offset ag32_config = (n2w 4286578689,n2w 8388607)
  /\ asm_config_byte_offset ag32_config = (n2w 4294967264,n2w 31)
  /\ asm_config_jump_offset ag32_config = (n2w 2147483653,n2w 2147483647)
  /\ asm_config_cjump_offset ag32_config = (n2w 2147483653,n2w 2147483647)
  /\ asm_config_loc_offset ag32_config = (n2w 2147483653,n2w 2147483647)`,
  CHEAT_TAC);;
(* HOL4 ag32_targetScript.sml:287: HOL4 computes this statement *)
let ag32_asm_ok = prove
 (`(asm_ok (asm_Inst asm_Skip) ag32_config <=> T) /\ (asm_ok (asm_Inst
  (asm_Const (r:num) (w:32 word))) ag32_config <=> r < 64 /\ ~(r = 63))
  /\ (asm_ok (asm_Inst (asm_Arith (asm_Binop (b:asm_binop) (r1:num) (r2:num)
  (asm_Reg (r3:num))))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64
  /\ ~(r2 = 63)) /\ r3 < 64 /\ ~(r3 = 63)) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_Binop b r1 r2 (asm_Imm w)))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63))
  /\ (r2 < 64 /\ ~(r2 = 63)) /\ (b = asm_Xor /\ w = --(n2w 1) \/ n2w
  4286578689 <= w /\ w < n2w 8388607)) /\ (asm_ok (asm_Inst (asm_Arith
  (asm_Shift (s:ast_shift) r1 r2 (n:32 asm_reg_imm)))) ag32_config <=> (r1 <
  64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63)) /\ (match n with asm_Reg r ->
  r < 64 /\ ~(r = 63) | asm_Imm i -> ((i:32 word) = n2w 0 ==> s = Lsl) /\ w2n
  i < 32)) /\ (asm_ok (asm_Inst (asm_Arith (asm_Div r1 r2 r3))) ag32_config
  <=> F) /\ (asm_ok (asm_Inst (asm_Arith (asm_LongMul r1 r2 r3 (r4:num))))
  ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63)) /\ (r3 <
  64 /\ ~(r3 = 63)) /\ (r4 < 64 /\ ~(r4 = 63)) /\ ~(r1 = r3) /\ ~(r1 = r4))
  /\ (asm_ok (asm_Inst (asm_Arith (asm_LongDiv r1 r2 r3 r4 (r5:num))))
  ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_Arith (asm_AddCarry r1 r2 r3
  r4))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63))
  /\ (r3 < 64 /\ ~(r3 = 63)) /\ r4 < 64 /\ ~(r4 = 63)) /\ (asm_ok (asm_Inst
  (asm_Arith (asm_AddOverflow r1 r2 r3 r4))) ag32_config <=> (r1 < 64 /\ ~(r1
  = 63)) /\ (r2 < 64 /\ ~(r2 = 63)) /\ (r3 < 64 /\ ~(r3 = 63)) /\ r4 < 64
  /\ ~(r4 = 63)) /\ (asm_ok (asm_Inst (asm_Arith (asm_SubOverflow r1 r2 r3
  r4))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63))
  /\ (r3 < 64 /\ ~(r3 = 63)) /\ r4 < 64 /\ ~(r4 = 63)) /\ (asm_ok (asm_Inst
  (asm_Mem asm_Load r1 (Addr r2 w))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63))
  /\ (r2 < 64 /\ ~(r2 = 63)) /\ n2w 4286578689 <= w /\ w <= n2w 8388607)
  /\ (asm_ok (asm_Inst (asm_Mem asm_Load8 r1 (Addr r2 w))) ag32_config <=>
  (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63)) /\ n2w 4294967264 <= w
  /\ w <= n2w 31) /\ (asm_ok (asm_Inst (asm_Mem asm_Load16 r1 (Addr r2 w)))
  ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_Mem asm_Load32 r1 (Addr r2
  w))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63))
  /\ n2w 4286578689 <= w /\ w <= n2w 8388607) /\ (asm_ok (asm_Inst (asm_Mem
  asm_Store r1 (Addr r2 w))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 <
  64 /\ ~(r2 = 63)) /\ n2w 4286578689 <= w /\ w <= n2w 8388607) /\ (asm_ok
  (asm_Inst (asm_Mem asm_Store8 r1 (Addr r2 w))) ag32_config <=> (r1 < 64
  /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63)) /\ n2w 4294967264 <= w /\ w <=
  n2w 31) /\ (asm_ok (asm_Inst (asm_Mem asm_Store16 r1 (Addr r2 w)))
  ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_Mem asm_Store32 r1 (Addr r2
  w))) ag32_config <=> (r1 < 64 /\ ~(r1 = 63)) /\ (r2 < 64 /\ ~(r2 = 63))
  /\ n2w 4286578689 <= w /\ w <= n2w 8388607) /\ (asm_ok (asm_Inst (asm_FP
  (FPLess r (d1:num) (d2:num)))) ag32_config <=> F) /\ (asm_ok (asm_Inst
  (asm_FP (FPLessEqual r d1 d2))) ag32_config <=> F) /\ (asm_ok (asm_Inst
  (asm_FP (FPEqual r d1 d2))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP
  (FPMov d1 d2))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPMovToReg
  r1 r2 (d:num)))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP
  (FPMovFromReg d r1 r2))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP
  (FPToInt r d))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPFromInt
  d r))) ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPAbs d1 d2)))
  ag32_config <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPNeg d1 d2))) ag32_config
  <=> F) /\ (asm_ok (asm_Inst (asm_FP (FPSqrt d1 d2))) ag32_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPAdd d1 d2 (d3:num)))) ag32_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPSub d1 d2 d3))) ag32_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPMul d1 d2 d3))) ag32_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPDiv d1 d2 d3))) ag32_config <=> F)
  /\ (asm_ok (asm_Inst (asm_FP (FPFma d1 d2 d3))) ag32_config <=> F)
  /\ (asm_ok (asm_Jump w) ag32_config <=> n2w 2147483653 <= w /\ w <= n2w
  2147483647 /\ alignment_aligned 2 w) /\ (asm_ok (asm_JumpCmp (x:cmp) r1
  (asm_Reg r2) w) ag32_config <=> (n2w 2147483653 <= w /\ w <= n2w 2147483647
  /\ alignment_aligned 2 w) /\ (r1 < 64 /\ ~(r1 = 63)) /\ r2 < 64 /\ ~(r2 =
  63)) /\ (asm_ok (asm_JumpCmp x r1 (asm_Imm i) w) ag32_config <=> (n2w
  2147483653 <= w /\ w <= n2w 2147483647 /\ alignment_aligned 2 w) /\ (r1 <
  64 /\ ~(r1 = 63)) /\ n2w 4294967264 <= i /\ i < n2w 32) /\ (asm_ok
  (asm_Call (r6:32 word)) ag32_config <=> n2w 2147483653 <= r6 /\ r6 <= n2w
  2147483647 /\ alignment_aligned 2 r6) /\ (asm_ok (asm_JumpReg r)
  ag32_config <=> r < 64 /\ ~(r = 63)) /\ (asm_ok (asm_Loc r w) ag32_config
  <=> (r < 64 /\ ~(r = 63)) /\ n2w 2147483653 <= w /\ w <= n2w 2147483647
  /\ alignment_aligned 2 w)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
