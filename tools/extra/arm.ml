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
