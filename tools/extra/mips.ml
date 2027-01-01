(* the encoder and the step function are the ML of the model, which the port
   does not have: they have no value *)
(* HOL4 mips: Encode *)
cake_declare "mips_Encode" `:mips_instruction->(32)word`;;

(* HOL4 mips_step: NextStateMIPS *)
cake_declare "mips_NextStateMIPS" `:mips_state->(mips_state)option`;;
