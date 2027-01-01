(* ======================================================== *)
(*  asmProps: ported from HOL4's
    compiler/encoders/asm/asmPropsScript.sml
    A proof theory about asm.ml, with 9 definitions, 1 datatype and
    31 theorems.  Needed by 10 files of the port.  *)
(* ======================================================== *)

(*
  Proofs of general properties of the asm language
*)

needs "compiler/encoders/asm/asm.ml";;
needs "compiler/encoders/asm/asmSem.ml";;
needs "misc/misc.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "asmProps"
  ["asmSem"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["failed","pegexec_failed";
   "state_ok","candle_prover_inv_state_ok";
   "state_ok","evaluate_init_state_ok"];;

(* -- semantics is deterministic -- *)

let asm_deterministic = prove
 (`!c i s1 s2 s3. asm_step c s1 i s2 /\ asm_step c s1 i s3 ==> (s2 = s3)`,
  CHEAT_TAC);;

(* -- well-formedness of encoding -- *)

let offset_monotonic_def = new_definition
  `offset_monotonic enc c a1 a2 i1 i2 <=>
   asm_ok i1 c /\ asm_ok i2 c ==>
   ((n2w 0) <= a1 /\ (n2w 0) <= a2 /\ a1 <= a2 ==> LENGTH (enc i1) <= LENGTH
     (enc i2)) /\
   (a1 < (n2w 0) /\ a2 < (n2w 0) /\ a2 <= a1 ==> LENGTH (enc i1) <=
     LENGTH (enc i2))`;;

let enc_ok_def = new_definition
  `enc_ok (c:'a asm_config) <=>
     (
      // code alignment and length
      2 EXP asm_config_code_alignment c = LENGTH (asm_config_encode c
        (asm_Inst asm_Skip))) /\
     (!w. (LENGTH (asm_config_encode c w) MOD 2 EXP
       asm_config_code_alignment c = 0) /\ ~(LENGTH (asm_config_encode c w) =
       0)) /\
     (
      // label instantiation predictably affects length of code
      !w1 w2. offset_monotonic (asm_config_encode c) c w1 w2 (asm_Jump w1)
        (asm_Jump w2)) /\
     (!cmp r ri w1 w2.
        offset_monotonic (asm_config_encode c) c w1 w2
           (asm_JumpCmp cmp r ri w1) (asm_JumpCmp cmp r ri w2)) /\
     (!w1 w2. offset_monotonic (asm_config_encode c) c w1 w2 (asm_Call w1)
       (asm_Call w2)) /\
     (!w1 w2 r. offset_monotonic (asm_config_encode c) c w1 w2 (asm_Loc r
       w1) (asm_Loc r w2))`;;

(* -- correctness property to be proved for each backend -- *)

let target_FIELDS = define_record "target"
  ["config","'a asm_config";
   "next","'b->'b";
   "get_pc","'b->'a word";
   "get_reg","'b->num->'a word";
   "get_fp_reg","'b->num->word64";
   "get_byte","'b->'a word->word8";
   "state_ok","'b->bool";
   "proj","('a word->bool)->'b->'c"];;

let target_state_rel_def = new_definition
  `target_state_rel t s ms <=> target_state_ok
   t ms /\ (target_get_pc t ms = asm_state_pc s) /\
   (!a. a IN asm_state_mem_domain s ==> (target_get_byte t ms a =
     asm_state_mem s a)) /\
   (!i. i < asm_config_reg_count (target_config t) /\ ~(MEM i
     (asm_config_avoid_regs (target_config t))) ==>
        (target_get_reg t ms i = asm_state_regs s i)) /\
   (!i. i < asm_config_fp_reg_count (target_config t) ==>
     (target_get_fp_reg t ms i = asm_state_fp_regs s i))`;;

let target_ok_def = new_definition
  `target_ok t <=>
   enc_ok (target_config t) /\
   (!ms1 ms2 s.
     (target_proj t (asm_state_mem_domain s) ms1 = target_proj t
       (asm_state_mem_domain s) ms2) ==>
     (target_state_rel t s ms1 = target_state_rel t s ms2) /\
     (target_state_ok t ms1 = target_state_ok t ms2) /\
     (target_get_pc t ms1 = target_get_pc t ms2) /\
     (!a. a IN asm_state_mem_domain s ==> target_get_byte t ms1 a =
       target_get_byte t ms2 a))`;;

let interference_ok_def = new_definition
  `interference_ok env proj <=> (!(i:num) ms. proj (env i ms) = proj ms)`;;
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let all_pcs_def,all_pcs_ind = define_guess_cheat
  `all_pcs n a k =
     match n with
       0 -> {}
     | n -> a INSERT all_pcs (n - (2 EXP k)) (a + n2w (2 EXP k)) k`;;

let all_pcs_thm = prove
 (`all_pcs n a k = {a + n2w (i * (2 EXP k)) | i | i * (2 EXP k) < n}`,
  CHEAT_TAC);;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let asserts_def,asserts_ind = define_wf
  `MEASURE (\(x0,x1,x2,x3,x4). (\n. n) x0)`
  `(asserts 0 next' ms _ Q <=> Q (next' 0 ms)) /\
   (asserts (SUC n) next' ms P Q <=>
         (let ms' = next' (SUC n) ms in P ms' /\ asserts n next' ms' P
             Q))`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let asserts2_def,asserts2_ind = define_wf
  `MEASURE (\(x0,x1,x2,x3,x4). (\n. n) x0)`
  `(asserts2 n fi fc ms P =
    if n = 0 then T else P ms (fc ms) /\
      asserts2 (n - 1) fi fc (fi n (fc ms)) P)`;;

let encoder_correct_def = new_definition
  `encoder_correct t <=>
     target_ok t /\
     (!s1 i s2 ms.
       asm_step (target_config t) s1 i s2 /\ target_state_rel t s1 ms ==>
       (?n. !env.
             interference_ok (env:num->'b->'b) (target_proj t
               (asm_state_mem_domain s1)) ==>
             (let pcs = all_pcs (LENGTH (asm_config_encode (target_config t)
               i)) (asm_state_pc s1) in
             asserts n (\k s. env (n - k) (target_next t s)) ms
               (\ms'. target_state_ok t ms' /\
                      (!pc'. pc' IN pcs 0 ==> target_get_byte t ms' pc' =
                        target_get_byte t ms pc') /\ target_get_pc
                      t ms' IN pcs (asm_config_code_alignment (target_config
                        t)))
               (\ms'. target_state_rel t s2 ms') /\
             asserts2 (n + 1) (\k. env ((n + 1) - k)) (target_next t) ms
               (\ms1 ms2. !x. ~(x IN asm_state_mem_domain s1) ==>
                 target_get_byte t ms1 x = target_get_byte t ms2 x))))`;;

(* lemma for proofs *)

let bytes_in_memory_all_pcs = prove
 (`!xs pc'. bytes_in_memory pc' xs m d ==> all_pcs (LENGTH xs) pc' k SUBSET d`,
  CHEAT_TAC);;

let read_bytearray_IMP_bytes_in_memory = prove
 (`!p n m ba m' md.
   (n = LENGTH ba) /\
   (!k. k IN all_words p n ==> k IN md /\ (m k = SOME (m' k))) /\
   (read_bytearray (p:'a word) n m = SOME ba) ==>
   bytes_in_memory p ba m' md`,
  CHEAT_TAC);;

let sym_target_state_rel = prove
 (`!t s ms.
     target_state_rel t s ms <=> target_state_ok
     t ms /\ (asm_state_pc s = target_get_pc t ms) /\
     (!a. a IN asm_state_mem_domain s ==> (asm_state_mem s a =
       target_get_byte t ms a)) /\
     (!i. i < asm_config_reg_count (target_config t) /\ ~(MEM i
       (asm_config_avoid_regs (target_config t))) ==>
          (asm_state_regs s i = target_get_reg t ms i)) /\
     (!i. i < asm_config_fp_reg_count (target_config t) ==>
       (asm_state_fp_regs s i = target_get_fp_reg t ms i))`,
  CHEAT_TAC);;

(* HOL4 asmPropsScript.sml:195: a theorem that HOL4 states as the value of
   an ML expression: all_pcs *)

(* HOL4 asmPropsScript.sml:197-205: ML code, not ported *)
(* HOL4 asmPropsScript.sml:206-207: HOL4 computes this statement *)
let asserts_eval = prove
 (`(asserts 0 (target_next:num->'a->'a) (s:'a) (P:'a->bool) (Q:'a->bool) <=>
  Q (target_next 0 s)) /\ (asserts 1 target_next s P Q <=> (let ms' =
  target_next 1 s in P ms' /\ asserts 0 target_next ms' P Q)) /\ (asserts 2
  target_next s P Q <=> (let ms' = target_next 2 s in P ms' /\ asserts 1
  target_next ms' P Q)) /\ (asserts 3 target_next s P Q <=> (let ms' =
  target_next 3 s in P ms' /\ asserts 2 target_next ms' P Q)) /\ (asserts 4
  target_next s P Q <=> (let ms' = target_next 4 s in P ms' /\ asserts 3
  target_next ms' P Q)) /\ (asserts 5 target_next s P Q <=> (let ms' =
  target_next 5 s in P ms' /\ asserts 4 target_next ms' P Q)) /\ (asserts 6
  target_next s P Q <=> (let ms' = target_next 6 s in P ms' /\ asserts 5
  target_next ms' P Q)) /\ (asserts 7 target_next s P Q <=> (let ms' =
  target_next 7 s in P ms' /\ asserts 6 target_next ms' P Q)) /\ (asserts 8
  target_next s P Q <=> (let ms' = target_next 8 s in P ms' /\ asserts 7
  target_next ms' P Q)) /\ (asserts 9 target_next s P Q <=> (let ms' =
  target_next 9 s in P ms' /\ asserts 8 target_next ms' P Q)) /\ (asserts 10
  target_next s P Q <=> (let ms' = target_next 10 s in P ms' /\ asserts 9
  target_next ms' P Q)) /\ (asserts 11 target_next s P Q <=> (let ms' =
  target_next 11 s in P ms' /\ asserts 10 target_next ms' P Q)) /\ (asserts
  12 target_next s P Q <=> (let ms' = target_next 12 s in P ms' /\ asserts 11
  target_next ms' P Q)) /\ (asserts 13 target_next s P Q <=> (let ms' =
  target_next 13 s in P ms' /\ asserts 12 target_next ms' P Q)) /\ (asserts
  14 target_next s P Q <=> (let ms' = target_next 14 s in P ms' /\ asserts 13
  target_next ms' P Q)) /\ (asserts 15 target_next s P Q <=> (let ms' =
  target_next 15 s in P ms' /\ asserts 14 target_next ms' P Q)) /\ (asserts
  16 target_next s P Q <=> (let ms' = target_next 16 s in P ms' /\ asserts 15
  target_next ms' P Q)) /\ (asserts 17 target_next s P Q <=> (let ms' =
  target_next 17 s in P ms' /\ asserts 16 target_next ms' P Q)) /\ (asserts
  18 target_next s P Q <=> (let ms' = target_next 18 s in P ms' /\ asserts 17
  target_next ms' P Q)) /\ (asserts 19 target_next s P Q <=> (let ms' =
  target_next 19 s in P ms' /\ asserts 18 target_next ms' P Q))`,
  CHEAT_TAC);;

let asserts_IMP_FOLDR_COUNT_LIST = prove
 (`!n next' ms P Q. asserts n next' ms P Q ==>
      Q (ITLIST next' (COUNT_LIST n) (next' n ms))`,
  CHEAT_TAC);;

let asserts_IMP_FOLDR_COUNT_LIST_LESS = prove
 (`!k n next' ms P Q. asserts n next' ms P Q /\ k < n ==>
      P (ITLIST next' (REVERSE (list_of_seq ((-) n) (SUC k))) ms)`,
  CHEAT_TAC);;

let asserts_WEAKEN = prove
 (`!n next'' s P Q.
      (!k. k <= n ==>
        (next'' k = next' k) /\
        (P (ITLIST next'' (REVERSE (list_of_seq ((-) n) (SUC k))) s) ==>
         P' (ITLIST next'' (REVERSE (list_of_seq ((-) n) (SUC k))) s))) ==>
      asserts n next'' s P Q ==>
      asserts n next' s P' Q`,
  CHEAT_TAC);;

(* HOL4 asmPropsScript.sml:269-273: ML code, not ported *)
(* HOL4 asmPropsScript.sml:274-275: HOL4 computes this statement *)
let asserts2_eval = prove
 (`asserts2 0 (fi:num->'b->'a) (fc:'a->'b) (s:'a) (P:'a->'b->bool)
  /\ (asserts2 1 fi fc s P <=> P s (fc s) /\ asserts2 0 fi fc (fi 1 (fc s))
  P) /\ (asserts2 2 fi fc s P <=> P s (fc s) /\ asserts2 1 fi fc (fi 2 (fc
  s)) P) /\ (asserts2 3 fi fc s P <=> P s (fc s) /\ asserts2 2 fi fc (fi 3
  (fc s)) P) /\ (asserts2 4 fi fc s P <=> P s (fc s) /\ asserts2 3 fi fc (fi
  4 (fc s)) P) /\ (asserts2 5 fi fc s P <=> P s (fc s) /\ asserts2 4 fi fc
  (fi 5 (fc s)) P) /\ (asserts2 6 fi fc s P <=> P s (fc s) /\ asserts2 5 fi
  fc (fi 6 (fc s)) P) /\ (asserts2 7 fi fc s P <=> P s (fc s) /\ asserts2 6
  fi fc (fi 7 (fc s)) P) /\ (asserts2 8 fi fc s P <=> P s (fc s) /\ asserts2
  7 fi fc (fi 8 (fc s)) P) /\ (asserts2 9 fi fc s P <=> P s (fc s)
  /\ asserts2 8 fi fc (fi 9 (fc s)) P) /\ (asserts2 10 fi fc s P <=> P s (fc
  s) /\ asserts2 9 fi fc (fi 10 (fc s)) P) /\ (asserts2 11 fi fc s P <=> P s
  (fc s) /\ asserts2 10 fi fc (fi 11 (fc s)) P) /\ (asserts2 12 fi fc s P <=>
  P s (fc s) /\ asserts2 11 fi fc (fi 12 (fc s)) P) /\ (asserts2 13 fi fc s P
  <=> P s (fc s) /\ asserts2 12 fi fc (fi 13 (fc s)) P) /\ (asserts2 14 fi fc
  s P <=> P s (fc s) /\ asserts2 13 fi fc (fi 14 (fc s)) P) /\ (asserts2 15
  fi fc s P <=> P s (fc s) /\ asserts2 14 fi fc (fi 15 (fc s)) P)
  /\ (asserts2 16 fi fc s P <=> P s (fc s) /\ asserts2 15 fi fc (fi 16 (fc
  s)) P) /\ (asserts2 17 fi fc s P <=> P s (fc s) /\ asserts2 16 fi fc (fi 17
  (fc s)) P) /\ (asserts2 18 fi fc s P <=> P s (fc s) /\ asserts2 17 fi fc
  (fi 18 (fc s)) P) /\ (asserts2 19 fi fc s P <=> P s (fc s) /\ asserts2 18
  fi fc (fi 19 (fc s)) P) /\ (asserts2 20 fi fc s P <=> P s (fc s)
  /\ asserts2 19 fi fc (fi 20 (fc s)) P)`,
  CHEAT_TAC);;

let asserts2_change_interfer = prove
 (`asserts2 n fi fc ms P /\
   (!k. k <= n ==> fi k = fi2 k) ==>
   asserts2 n fi2 fc ms P`,
  CHEAT_TAC);;

let asserts2_first = prove
 (`1 <= n /\ asserts2 n fi fc ms P ==> P ms (fc ms)`,
  CHEAT_TAC);;

let asserts2_every = prove
 (`!n ms j.
   asserts2 n (\k. f) g ms P /\ j < n ==>
   P (ITER j (f o g) ms) (g (ITER j (f o g) ms))`,
  CHEAT_TAC);;

let upd_pc_simps = prove
 (`(asm_state_align (asmSem_upd_pc x s) = asm_state_align s) /\
   (asm_state_mem_domain (asmSem_upd_pc x s) = asm_state_mem_domain s) /\
   (asm_state_failed (asmSem_upd_pc x s) = asm_state_failed s) /\
   (asm_state_be (asmSem_upd_pc x s) = asm_state_be s) /\
   (asm_state_mem (asmSem_upd_pc x s) = asm_state_mem s) /\
   (asm_state_regs (asmSem_upd_pc x s) = asm_state_regs s) /\
   (asm_state_fp_regs (asmSem_upd_pc x s) = asm_state_fp_regs s) /\
   (asm_state_lr (asmSem_upd_pc x s) = asm_state_lr s) /\
   (asm_state_pc (asmSem_upd_pc x s) = x)`,
  CHEAT_TAC);;
add_simp upd_pc_simps;;

let asm_failed_ignore_new_pc = prove
 (`!i v w s. asm_state_failed (asmSem_asm i w s) <=> asm_state_failed
  (asmSem_asm i v s)`,
  CHEAT_TAC);;

let asm_mem_ignore_new_pc = prove
 (`!i v w s. asm_state_mem (asmSem_asm i w s) = asm_state_mem (asmSem_asm i v
  s)`,
  CHEAT_TAC);;

(* [local] *)
let SND_read_mem_word_consts = prove
 (`!n a s. (asm_state_be (SND (read_mem_word a n s)) = asm_state_be s) /\
             (asm_state_lr (SND (read_mem_word a n s)) = asm_state_lr s) /\
             (asm_state_align (SND (read_mem_word a n s)) = asm_state_align
               s) /\
             (asm_state_mem_domain (SND (read_mem_word a n s)) =
               asm_state_mem_domain s)`,
  CHEAT_TAC);;

(* [local] *)
let write_mem_word_consts = prove
 (`!n a w s. (asm_state_be (write_mem_word a n w s) = asm_state_be s) /\
               (asm_state_lr (write_mem_word a n w s) = asm_state_lr s) /\
               (asm_state_align (write_mem_word a n w s) = asm_state_align
                 s) /\
               (asm_state_mem_domain (write_mem_word a n w s) =
                 asm_state_mem_domain s)`,
  CHEAT_TAC);;

let binop_upd_consts = prove
 (`(asm_state_mem_domain (asmSem_binop_upd a b c d x) = asm_state_mem_domain x)
  /\
   (asm_state_align (asmSem_binop_upd a b c d x) = asm_state_align x) /\
   (asm_state_failed (asmSem_binop_upd a b c d x) = asm_state_failed x) /\
   (asm_state_mem (asmSem_binop_upd a b c d x) = asm_state_mem x) /\
   (asm_state_lr (asmSem_binop_upd a b c d x) = asm_state_lr x) /\
   (asm_state_be (asmSem_binop_upd a b c d x) = asm_state_be x)`,
  CHEAT_TAC);;
add_simp binop_upd_consts;;

let arith_upd_consts = prove
 (`(asm_state_mem_domain (asmSem_arith_upd a x) = asm_state_mem_domain x) /\
   (asm_state_align (asmSem_arith_upd a x) = asm_state_align x) /\
   (asm_state_mem (asmSem_arith_upd a x) = asm_state_mem x) /\
   (asm_state_lr (asmSem_arith_upd a x) = asm_state_lr x) /\
   (asm_state_be (asmSem_arith_upd a x) = asm_state_be x)`,
  CHEAT_TAC);;
add_simp arith_upd_consts;;

let fp_upd_consts = prove
 (`(asm_state_mem_domain (asmSem_fp_upd a x) = asm_state_mem_domain x) /\
   (asm_state_align (asmSem_fp_upd a x) = asm_state_align x) /\
   (asm_state_mem (asmSem_fp_upd a x) = asm_state_mem x) /\
   (asm_state_lr (asmSem_fp_upd a x) = asm_state_lr x) /\
   (asm_state_be (asmSem_fp_upd a x) = asm_state_be x)`,
  CHEAT_TAC);;
add_simp fp_upd_consts;;

let asm_consts = prove
 (`!i w s. (asm_state_be (asmSem_asm i w s) = asm_state_be s) /\
            (asm_state_lr (asmSem_asm i w s) = asm_state_lr s) /\
            (asm_state_align (asmSem_asm i w s) = asm_state_align s) /\
            (asm_state_mem_domain (asmSem_asm i w s) =
              asm_state_mem_domain s)`,
  CHEAT_TAC);;
add_simp asm_consts;;

let RTC_asm_step_consts = prove
 (`RTC (\s1 s2. ?i. asm_step c s1 i s2) s1 s2 ==> (asm_state_mem_domain s2 =
  asm_state_mem_domain s1) /\
    (asm_state_lr s2 = asm_state_lr s1) /\
    (asm_state_align s2 = asm_state_align s1) /\
    (asm_state_be s2 = asm_state_be s1)`,
  CHEAT_TAC);;

let read_mem_word_IMP_mem_eq = prove
 (`!a k s w s'. (read_mem_word a k s = (w,s')) ==> (asm_state_mem s' =
  asm_state_mem s)`,
  CHEAT_TAC);;

let write_mem_word_mem_domain = prove
 (`!k b a s. asm_state_mem_domain (write_mem_word b k a s) =
  asm_state_mem_domain s`,
  CHEAT_TAC);;

let write_mem_word_mem_eq = prove
 (`!k b a s x.
      ~(asm_state_failed (write_mem_word b k a s)) /\ ~(x IN
        asm_state_mem_domain s) ==>
      (asm_state_mem (write_mem_word b k a s) x = asm_state_mem s x)`,
  CHEAT_TAC);;

let mem_op_outside_mem_domain = prove
 (`!m n a s x. ~(x IN asm_state_mem_domain s) /\ ~(asm_state_failed
  (asmSem_mem_op m n a s)) ==>
               (asm_state_mem (asmSem_mem_op m n a s) x = asm_state_mem s
                 x)`,
  CHEAT_TAC);;

let inst_outside_mem_domain = prove
 (`!i. ~(x IN asm_state_mem_domain s) /\ ~(asm_state_failed (asmSem_inst i
  s)) ==> (asm_state_mem (asmSem_inst i s) x = asm_state_mem s x)`,
  CHEAT_TAC);;

let asm_outside_mem_domain = prove
 (`!i p s x. ~(x IN asm_state_mem_domain s) /\ ~(asm_state_failed (asmSem_asm
  i p s)) ==> (asm_state_mem (asmSem_asm i p s) x = asm_state_mem s x)`,
  CHEAT_TAC);;

let asm_step_outside_mem_domain = prove
 (`asm_step c s1 i s2 ==>
   (!x. ~(x IN asm_state_mem_domain s1) ==> (asm_state_mem s2 x =
     asm_state_mem s1 x))`,
  CHEAT_TAC);;

let RTC_asm_step_outside_mem_domain = prove
 (`!s1 s2.
   RTC (\s1 s2. ?i. asm_step c s1 i s2) s1 s2 ==> (!a. ~(a IN
     asm_state_mem_domain s1) ==> (asm_state_mem s2 a = asm_state_mem s1 a))`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
