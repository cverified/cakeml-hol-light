(* ======================================================== *)
(*  lab_filterProof: ported from HOL4's
    compiler/backend/proofs/lab_filterProofScript.sml
    A proof theory about lab_filter.ml, with 3 definitions and 22
    theorems.  Needed by lab_to_targetProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for lab_filter
*)

needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/labLang.ml";;
needs "compiler/backend/lab_filter.ml";;
needs "compiler/backend/semantics/labProps.ml";;
needs "compiler/backend/semantics/labSem.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "semantics/ffi/ffi.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "lab_filterProof"
  ["labProps"; "labSem"; "lab_filter"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code";
   "failed","pegexec_failed"];;

(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let adjust_pc_def,adjust_pc_ind = define_guess_cheat
  `adjust_pc p xs =
     if p = 0 then 0 else match xs with [] -> p
       | (CONS (Section n []) rest) -> adjust_pc p rest
       | (CONS (Section n (CONS l lines)) rest) ->
           if is_Label l then
             adjust_pc p (CONS (Section n lines) rest)
           else if not_skip l then
             adjust_pc (p - 1) (CONS (Section n lines) rest) + 1
           else adjust_pc (p - 1) (CONS (Section n lines) rest)`;;

(*All skips for the next k*)
let all_skips_def = new_definition
  `all_skips pc' code k <=>
   (!x y. ~(asm_fetch_aux (pc' + k) code = SOME (lab_Asm (Asmi (asm_Inst
     asm_Skip)) x y))) /\
   (!i. i < k ==>
     (?x y.
     asm_fetch_aux (pc' + i) code = SOME (lab_Asm (Asmi (asm_Inst
       asm_Skip)) x y)))`;;

(* [local] *)
let is_Label_not_skip = prove
 (`is_Label y ==> not_skip y`,
  CHEAT_TAC);;

(*
Proof plan:
1)
For any pc, code,
there exists a k such that
asmfetch (pc+k) code = asmfetch (adjust pc) (adjust code)
and
for all i < k
  asmfetch (pc+i) code = Skip

2)
for all i < k.
  asmfetch(pc+i) code = Skip
⇒
evaluate pc code with k for a clock = evaluate (pc+k) code

*)

(* 1)
There is probably a neater way to prove this*)
let asm_fetch_aux_eq = prove
 (`!pc' code.
   ?k.
     asm_fetch_aux (pc' + k) code = asm_fetch_aux (adjust_pc pc' code)
       (filter_skip code) /\
     all_skips pc' code k`,
  CHEAT_TAC);;
(*For any adjusted fetch, the original fetch is either equal or is a skip
This is probably the wrong direction*)
(* [local] *)
let asm_fetch_not_skip_adjust_pc = prove
 (`!pc' code inst'.
   (!x y. ~(asm_fetch_aux pc' code = SOME (lab_Asm (Asmi (asm_Inst
     asm_Skip)) x y))) ==>
   asm_fetch_aux pc' code = asm_fetch_aux (adjust_pc pc' code)
     (filter_skip code)`,
  CHEAT_TAC);;

(* [local] *)
let state_rw = prove
 (`labSem_state_clock_fupd (K (labSem_state_clock s))
     s = s /\ labSem_state_pc_fupd (K (labSem_state_pc s))
     s = s /\ labSem_state_clock_fupd (K (labSem_state_clock s + k'))
       (labSem_state_pc_fupd (K (labSem_state_pc s))
     s) = labSem_state_clock_fupd (K (labSem_state_clock s + k')) s`,
  CHEAT_TAC);;

(* 2) all_skips allow swapping pc for clock*)
(* [local] *)
let all_skips_evaluate = prove
 (`!k s.
   all_skips (labSem_state_pc s) (labSem_state_code s) k /\
   ~(labSem_state_failed s) ==>
   (!k'.
   labSem_evaluate (labSem_state_clock_fupd (K (labSem_state_clock s + k' +
     k)) s) =
   labSem_evaluate (labSem_state_clock_fupd (K (labSem_state_clock s +
     k')) (labSem_state_pc_fupd (K (labSem_state_pc s + k)) s)))`,
  CHEAT_TAC);;

let lab_filterProof_state_rel_def = new_definition
  `lab_filterProof_state_rel (s1:('a,'c,'ffi)labSem_state) t1 <=>
     (?s1compile.
      s1 = labSem_state_compile_fupd (K s1compile)
        (labSem_state_compile_oracle_fupd (K (\n. (\(a,b). (a,filter_skip b))
        (labSem_state_compile_oracle t1 n))) (labSem_state_pc_fupd (K
        (adjust_pc (labSem_state_pc t1) (labSem_state_code t1)))
        (labSem_state_code_fupd (K (filter_skip (labSem_state_code t1))) t1)))
        /\ labSem_state_compile
     t1 = (\c p. s1compile c (filter_skip p))) /\
     ~(labSem_state_failed t1)`;;

(* [local] *)
let adjust_pc_all_skips = prove
 (`!k pc' code.
   all_skips pc' code k ==>
   adjust_pc pc' code + 1 = adjust_pc (pc' + k + 1) code`,
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let asm_fetch_aux_eq2 = prove
 (cake_as_vars (fun () ->
    `asm_fetch_aux (adjust_pc pc code) (filter_skip code) = x ==>
     (?k.
     asm_fetch_aux (pc + k) code = x /\
     all_skips pc code k)`),
  CHEAT_TAC);;

(* HOL4 lab_filterProofScript.sml:261: ML code, not ported *)

(* [local] *)
let all_skips_evaluate_rw = prove
 (`all_skips (labSem_state_pc s) (labSem_state_code s) k
  /\ ~(labSem_state_failed s) /\ labSem_state_clock
   s = clk + k /\
   t = labSem_state_clock_fupd (K clk) (labSem_state_pc_fupd (K
     (labSem_state_pc s + k)) s) ==>
   labSem_evaluate s = labSem_evaluate t`,
  CHEAT_TAC);;

(*For all initial code there is some all_skips*)
(* [local] *)
let all_skips_initial_adjust = prove
 (`!code.
   ?k. all_skips 0 code k /\ adjust_pc k code = 0`,
  CHEAT_TAC);;

(*May need strengthening*)
(* [local] *)
let loc_to_pc_eq_NONE = prove
 (`!n1 n2 code.
   loc_to_pc n1 n2 (filter_skip code) = NONE ==>
   loc_to_pc n1 n2 code = NONE`,
  CHEAT_TAC);;

(* [local] *)
let loc_to_pc_eq_SOME = prove
 (`!n1 n2 code pc''.
   loc_to_pc n1 n2 (filter_skip code) = SOME pc'' ==>
   (?pc'.
   loc_to_pc n1 n2 code = SOME pc' /\
   adjust_pc pc' code = pc'')`,
  CHEAT_TAC);;

(* [local] *)
let next_label_filter_skip = prove
 (`!code.
   next_label code = next_label (filter_skip code)`,
  CHEAT_TAC);;

(* [local] *)
let all_skips_get_lab_after = prove
 (`!code k.
   all_skips 0 code k ==>
   get_lab_after k code =
   get_lab_after 0 (filter_skip code)`,
  CHEAT_TAC);;

(* [local] *)
let get_lab_after_adjust = prove
 (`!pc' code k.
   all_skips pc' code k ==>
   get_lab_after (pc' + k) code = get_lab_after (adjust_pc pc' code)
     (filter_skip code)`,
  CHEAT_TAC);;

(* [local] *)
let loc_to_pc_adjust_pc_append = prove
 (`!n1 n2 code pc' ls.
   loc_to_pc n1 n2 code = SOME pc' ==>
   adjust_pc pc' code = adjust_pc pc' (APPEND code ls)`,
  CHEAT_TAC);;

(* HOL4 lab_filterProofScript.sml:556-563: a proof *)

(* HOL4 lab_filterProofScript.sml:565-576: a proof *)

let share_mem_op_NONE_filter_correct = prove
 (`all_skips (labSem_state_pc t1) (labSem_state_code t1) k /\
   share_mem_op m r a
     (labSem_state_compile_oracle_fupd (K arb_oracle)
       (labSem_state_compile_fupd (K arb_compile) (labSem_state_code_fupd (K
       (filter_skip (labSem_state_code t1))) (labSem_state_pc_fupd (K
       (adjust_pc (labSem_state_pc t1) (labSem_state_code t1))) t1)))) = NONE
       ==>
   share_mem_op m r a (labSem_state_pc_fupd (K (k + labSem_state_pc t1))
     t1) = NONE`,
  CHEAT_TAC);;

(* HOL4 lab_filterProofScript.sml:594-602: a proof *)

(* HOL4 lab_filterProofScript.sml:604-612: a proof *)

let share_mem_op_FFI_return_filter_correct = prove
 (`(all_skips (labSem_state_pc t1) (labSem_state_code t1) k
  /\ ~(labSem_state_clock t1 = 0) /\ labSem_state_compile
   t1 = (\c p. s1compile c (filter_skip p)) /\ ~(labSem_state_failed t1) /\
   share_mem_op m r a
     (labSem_state_compile_oracle_fupd (K (\n. (\(a,b). (a,filter_skip b))
       (labSem_state_compile_oracle t1 n))) (labSem_state_compile_fupd (K
       s1compile) (labSem_state_code_fupd (K (filter_skip (labSem_state_code
       t1))) (labSem_state_pc_fupd (K (adjust_pc (labSem_state_pc t1)
       (labSem_state_code t1))) t1)))) = SOME (FFI_return f l,s)) ==>
   (?s2. !k'. share_mem_op m r a (labSem_state_pc_fupd (K (k +
     labSem_state_pc t1)) t1) =
     SOME (FFI_return f l,s2) /\
   lab_filterProof_state_rel s s2 /\ ~(labSem_state_failed s)
     /\ ~(labSem_state_failed s2) /\
   share_mem_op m r a (labSem_state_clock_fupd (K (k' + labSem_state_clock
     t1)) (labSem_state_pc_fupd (K (k + labSem_state_pc t1)) t1)) =
     SOME (FFI_return f l,labSem_state_clock_fupd (K (k' +
       labSem_state_clock s2)) s2))`,
  CHEAT_TAC);;

let share_mem_op_FFI_final_filter_correct = prove
 (`(all_skips (labSem_state_pc t1) (labSem_state_code t1) k
  /\ ~(labSem_state_clock t1 = 0) /\ labSem_state_compile
   t1 = (\c p. s1compile c (filter_skip p)) /\ ~(labSem_state_failed t1) /\
   share_mem_op m r a
     (labSem_state_compile_oracle_fupd (K (\n. (\(a,b). (a,filter_skip b))
       (labSem_state_compile_oracle t1 n))) (labSem_state_compile_fupd (K
       s1compile) (labSem_state_code_fupd (K (filter_skip (labSem_state_code
       t1))) (labSem_state_pc_fupd (K (adjust_pc (labSem_state_pc t1)
       (labSem_state_code t1))) t1)))) = SOME (FFI_final f,s)) ==>
   (?s2. share_mem_op m r a (labSem_state_pc_fupd (K (k + labSem_state_pc
     t1)) t1) = SOME (FFI_final f,s2) /\ labSem_state_ffi
   s = labSem_state_ffi s2)`,
  CHEAT_TAC);;

let filter_correct = prove
 (`!(s1:('a,'c,'ffi)labSem_state) t1 res s2.
      (labSem_evaluate s1 = (res,s2)) /\ lab_filterProof_state_rel s1 t1
        /\ ~(labSem_state_failed t1) ==>
      (?k t2.
        (labSem_evaluate (labSem_state_clock_fupd (K (labSem_state_clock s1
          + k)) t1) = (res,t2)) /\
        (labSem_state_ffi s2 = labSem_state_ffi t2))`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_IMP_sem_EQ_sem = prove
 (`!s t. lab_filterProof_state_rel s t ==> labSem_semantics s =
  labSem_semantics t`,
  CHEAT_TAC);;

let filter_skip_semantics = prove
 (`!s t. (labSem_state_pc t = 0) /\ ~(labSem_state_failed t) /\
   (?scompile.
     s = labSem_state_compile_fupd (K scompile)
       (labSem_state_compile_oracle_fupd (K ((\(a,b). (a,filter_skip b)) o
       labSem_state_compile_oracle t)) (labSem_state_code_fupd (K (filter_skip
       (labSem_state_code t))) t)) /\ labSem_state_compile
    t = (\c p. scompile c (filter_skip p))) /\
    ~(labSem_state_failed t) ==>
   labSem_semantics s = labSem_semantics t`,
  CHEAT_TAC);;

let sec_ends_with_label_filter_skip = prove
 (`!code.
   ALL sec_ends_with_label code ==>
   ALL sec_ends_with_label (filter_skip code)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
