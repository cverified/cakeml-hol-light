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
