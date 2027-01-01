(* the encoder and the step function are the ML of the model, which the port
   does not have: they have no value *)
(* HOL4 riscv: Encode *)
cake_declare "riscv_Encode" `:riscv_instruction->(32)word`;;

(* HOL4 riscv_step: NextRISCV *)
cake_declare "riscv_NextRISCV" `:riscv_state->(riscv_state)option`;;
