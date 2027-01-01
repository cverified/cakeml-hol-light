(* ======================================================== *)
(*  backend_64_cv: ported from HOL4's
    cv_translator/backend_64_cvScript.sml
    A definition theory, with no definitions and 30 theorems.
    Needed by backend_arm8_cv.ml and backend_x64_cv.ml.  *)
(* ======================================================== *)

(*
  Translate arch-size-specific functions to cv equations.
*)

(* The following line is (and shall remain) the only difference between
   the 32-bit and 64-bit versions of this file. *)

needs "compiler/backend/backend.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/dataLang.ml";;
needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/labLang.ml";;
needs "compiler/backend/lab_to_target.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "cv_translator/backend_cv.ml";;
needs "cv_translator/to_data_cv.ml";;
needs "lib/byte.ml";;
needs "lib/cv_std.ml";;
needs "lib/sptree.ml";;
needs "semantics/ffi/ffi.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "backend_64_cv"
  ["backend"; "backend_cv"; "to_data_cv"];;

let _ = do_list hide_constant ["ABS"];;

(* HOL4 backend_64_cvScript.sml:13: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:15-16: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:18: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:20: the overload Num, which the port expands *)
(* HOL4 backend_64_cvScript.sml:21: the overload Pair, which the port
   expands *)

(* HOL4 backend_64_cvScript.sml:23-28: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:30: ML code, not ported *)
(* lab_to_target_upd_lab_len_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_lab_to_target_upd_lab_len_pre_def = new_specification
  ["backend_64_cv_lab_to_target_upd_lab_len_pre"] (prove
 (`?(lab_to_target_upd_lab_len_pre':num->(64 sec) list->bool). !(pos:num)
  (v:(64 sec) list). lab_to_target_upd_lab_len_pre' pos v`,
  CHEAT_TAC));;

(* lab_to_target_upd_lab_len_pre[cv_pre] *)
let backend_64_cv_lab_to_target_upd_lab_len_pre = prove
 (`!pos v. backend_64_cv_lab_to_target_upd_lab_len_pre pos v`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:37: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:39: ML code, not ported *)
(* lab_to_target_pad_section_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_lab_to_target_pad_section_pre_def = new_specification
  ["backend_64_cv_lab_to_target_pad_section_pre"] (prove
 (`?(lab_to_target_pad_section_pre':(8 word) list->(64 line) list->(64 line)
  list->bool). !(nop:(8 word) list) (v:(64 line) list) (aux:(64 line) list).
  lab_to_target_pad_section_pre' nop v aux`,
  CHEAT_TAC));;

(* lab_to_target_pad_section_pre[cv_pre,local] *)
let backend_64_cv_lab_to_target_pad_section_pre = prove
 (`!nop v aux. backend_64_cv_lab_to_target_pad_section_pre nop v aux`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:46: ML code, not ported *)

(* to_shmem_info_num[local] *)
let backend_64_cv_to_shmem_info_num = prove
 (`mk_shmem_info_num ep nb ar ao r ex = shmem_info_num ep nb ar ao r ex`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:60-61: ML code, not ported *)

(* lab_to_target_get_shmem_info_pre, which the next block uses, is made by
   ML code of the source; this is what HOL4 knows of it *)
let backend_64_cv_lab_to_target_get_shmem_info_pre_def =
  new_specification ["backend_64_cv_lab_to_target_get_shmem_info_pre"]
  (prove
 (`?(lab_to_target_get_shmem_info_pre':(64 sec) list->num->ffiname
  list->shmem_info_num list->bool). !(v:(64 sec) list) (pos:num)
  (ffi_names':ffiname list) (shmem_info:shmem_info_num list).
  lab_to_target_get_shmem_info_pre' v pos ffi_names' shmem_info`,
  CHEAT_TAC));;

(* lab_to_target_get_shmem_info_pre[cv_pre] *)
let backend_64_cv_lab_to_target_get_shmem_info_pre = prove
 (`!v pos ffi_names' shmem_info.
     backend_64_cv_lab_to_target_get_shmem_info_pre v pos ffi_names'
       shmem_info`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:71-72: HOL4 computes this statement *)
(* bytes_in_word_def[cv_inline] *)
let backend_64_cv_bytes_in_word_def = prove
 (`(bytes_in_word:64 word) = n2w 8`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:74-75: HOL4 computes this statement *)
(* shift_def[cv_inline] *)
let backend_64_cv_shift_def = prove
 (`backend_common_word_shift (:64) = 3`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:77-79: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:81-82: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:84: ML code, not ported *)
(* stack_to_lab_flatten_pre, which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let backend_64_cv_stack_to_lab_flatten_pre_def = new_specification
  ["backend_64_cv_stack_to_lab_flatten_pre"] (prove
 (`?(stack_to_lab_flatten_pre':bool->64 stack_prog->num->num->num list->num
  list->bool). !(t:bool) (p:64 stack_prog) (n:num) (m:num) (cs:num list)
  (bs:num list). stack_to_lab_flatten_pre' t p n m cs bs`,
  CHEAT_TAC));;

(* stack_to_lab_flatten_pre[cv_pre,local] *)
let backend_64_cv_stack_to_lab_flatten_pre = prove
 (`!t p n m cs bs. backend_64_cv_stack_to_lab_flatten_pre t p n m cs bs`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:91-122: a proof *)

(* HOL4 backend_64_cvScript.sml:124-152: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:154: ML code, not ported *)
(* stack_alloc_comp_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let backend_64_cv_stack_alloc_comp_pre_def = new_specification
  ["backend_64_cv_stack_alloc_comp_pre"] (prove
 (`?(stack_alloc_comp_pre':num->num->64 stack_prog->bool). !(n:num) (m:num)
  (p:64 stack_prog). stack_alloc_comp_pre' n m p`,
  CHEAT_TAC));;

(* stack_alloc_comp_pre[cv_pre,local] *)
let backend_64_cv_stack_alloc_comp_pre = prove
 (`!n m p. backend_64_cv_stack_alloc_comp_pre n m p`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:161-163: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:165-182: ML code, not ported *)

(* cv_DROP_lemma[local] *)
let backend_64_cv_cv_DROP_lemma = prove
 (`!n cv_xs. cv_size (cv_DROP (cv_Num n) cv_xs) <= cv_size cv_xs`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:193-199: a proof *)

(* HOL4 backend_64_cvScript.sml:201-220: ML code, not ported *)

(* cv_rep_if_lt[cv_rep] *)
let backend_64_cv_cv_rep_if_lt = prove
 (`cv_rep p1a c1a cv_Num m /\
   cv_rep p1b c1b cv_Num n /\
   cv_rep p2 c2 f t /\
   cv_rep p3 c3 f e ==>
   cv_rep (p1a /\ p1b /\ (m < n ==> p2) /\ (~(m < n) ==> p3))
          (cv_if (cv_sub c1b c1a) c2 c3) f (if m < n then t else e)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:234-236: a proof *)

(* HOL4 backend_64_cvScript.sml:238: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:240: ML code, not ported *)
(* wordLang_max_var_exp_pre and backend_cv_max_var_exp_list_pre, which the
   next block uses, are made by ML code of the source; this is what HOL4
   knows of it *)
let backend_64_cv_wordLang_max_var_exp_pre_def = new_specification
  ["backend_64_cv_wordLang_max_var_exp_pre";
  "backend_64_cv_backend_cv_max_var_exp_list_pre"] (prove
 (`?(wordLang_max_var_exp_pre':64 word_exp->bool)
  (backend_cv_max_var_exp_list_pre':(64 word_exp) list->bool). (!(v1:64
  word_exp). wordLang_max_var_exp_pre' v1) /\ (!(v:(64 word_exp) list).
  backend_cv_max_var_exp_list_pre' v)`,
  CHEAT_TAC));;

(* wordLang_max_var_exp_pre[cv_pre] *)
let backend_64_cv_wordLang_max_var_exp_pre = prove
 (`(!v. backend_64_cv_wordLang_max_var_exp_pre v) /\
   (!v. backend_64_cv_backend_cv_max_var_exp_list_pre v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:248: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:250: ML code, not ported *)
(* backend_cv_every_stack_var'_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_backend_cv_every_stack_var'_pre_def =
  new_specification ["backend_64_cv_backend_cv_every_stack_var'_pre"]
  (prove
 (`?(backend_cv_every_stack_var'_pre':num->64 word_prog->bool). !(v:64
  word_prog) (m:num). backend_cv_every_stack_var'_pre' m v`,
  CHEAT_TAC));;

(* backend_cv_every_stack_var'_pre[cv_pre] *)
let backend_64_cv_backend_cv_every_stack_var'_pre = prove
 (`!v m. backend_64_cv_backend_cv_every_stack_var'_pre m v`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:259-260: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:262: ML code, not ported *)
(* backend_cv_apply_colour_exp'_pre and
   backend_cv_apply_colour_exp'_list_pre, which the next block uses, are
   made by ML code of the source; this is what HOL4 knows of it *)
let backend_64_cv_backend_cv_apply_colour_exp'_pre_def =
  new_specification ["backend_64_cv_backend_cv_apply_colour_exp'_pre";
  "backend_64_cv_backend_cv_apply_colour_exp'_list_pre"] (prove
 (`?(backend_cv_apply_colour_exp'_pre':num spt->64 word_exp->bool)
  (backend_cv_apply_colour_exp'_list_pre':num spt->(64 word_exp) list->bool).
  (!(v1:64 word_exp) (colour:num spt). backend_cv_apply_colour_exp'_pre'
  colour v1) /\ (!(v:(64 word_exp) list) (colour:num spt).
  backend_cv_apply_colour_exp'_list_pre' colour v)`,
  CHEAT_TAC));;

(* backend_cv_apply_colour_exp'_pre[cv_pre] *)
let backend_64_cv_backend_cv_apply_colour_exp'_pre = prove
 (`(!v colour. backend_64_cv_backend_cv_apply_colour_exp'_pre colour v) /\
   (!v colour. backend_64_cv_backend_cv_apply_colour_exp'_list_pre colour
     v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:270: ML code, not ported *)
(* backend_cv_apply_colour'_pre, which the next block uses, is made by ML
   code of the source; no theorem of HOL4 is its definition *)
cake_declare "backend_64_cv_backend_cv_apply_colour'_pre"
  `:num spt->64 word_prog->bool`;;

(* apply_colour'_pre[cv_pre] *)
let backend_64_cv_apply_colour'_pre = prove
 (`!v colour. backend_64_cv_backend_cv_apply_colour'_pre colour v`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:279: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:281: ML code, not ported *)
(* word_alloc_get_reads_exp_pre and backend_cv_get_reads_exp_list_pre, which
   the next block uses, are made by ML code of the source; this is what HOL4
   knows of it *)
let backend_64_cv_word_alloc_get_reads_exp_pre_def = new_specification
  ["backend_64_cv_word_alloc_get_reads_exp_pre";
  "backend_64_cv_backend_cv_get_reads_exp_list_pre"] (prove
 (`?(word_alloc_get_reads_exp_pre':64 word_exp->bool)
  (backend_cv_get_reads_exp_list_pre':(64 word_exp) list->bool). (!(v1:64
  word_exp). word_alloc_get_reads_exp_pre' v1) /\ (!(v:(64 word_exp) list).
  backend_cv_get_reads_exp_list_pre' v)`,
  CHEAT_TAC));;

(* word_alloc_get_reads_exp_pre[cv_pre] *)
let backend_64_cv_word_alloc_get_reads_exp_pre = prove
 (`(!v. backend_64_cv_word_alloc_get_reads_exp_pre v) /\
   (!v. backend_64_cv_backend_cv_get_reads_exp_list_pre v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:289-291: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:293: ML code, not ported *)
(* word_alloc_remove_dead_pre, which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let backend_64_cv_word_alloc_remove_dead_pre_def = new_specification
  ["backend_64_cv_word_alloc_remove_dead_pre"] (prove
 (`?(word_alloc_remove_dead_pre':64 word_prog->1 spt->store_name list->(1
  spt#1 spt) list->bool). !(v:64 word_prog) (live:1 spt) (nlive:store_name
  list) (lt:(1 spt#1 spt) list). word_alloc_remove_dead_pre' v live nlive lt`,
  CHEAT_TAC));;

(* word_alloc_remove_dead_pre[cv_pre] *)
let backend_64_cv_word_alloc_remove_dead_pre = prove
 (`!v live nlive lt. backend_64_cv_word_alloc_remove_dead_pre v live nlive lt`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:300: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:302: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:304: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:306: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:308: ML code, not ported *)
(* word_inst_optimize_consts_pre, which the next block uses, is made by ML
   code of the source; no theorem of HOL4 is its definition *)
cake_declare "backend_64_cv_word_inst_optimize_consts_pre"
  `:asm_binop->(64 word_exp) list->bool`;;

(* optimize_consts_pre *)
let backend_64_cv_optimize_consts_pre = prove
 (`!op ls. ~(op = asm_Sub) ==> backend_64_cv_word_inst_optimize_consts_pre op
  ls`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:319: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:321: ML code, not ported *)
(* word_inst_pull_exp_pre and backend_cv_pull_exp_list_pre, which the next
   block uses, are made by ML code of the source; this is what HOL4 knows of
   it *)
let backend_64_cv_word_inst_pull_exp_pre_def = new_specification
  ["backend_64_cv_word_inst_pull_exp_pre";
  "backend_64_cv_backend_cv_pull_exp_list_pre"] (prove
 (`?(word_inst_pull_exp_pre':64 word_exp->bool)
  (backend_cv_pull_exp_list_pre':(64 word_exp) list->bool). (!(v1:64
  word_exp). word_inst_pull_exp_pre' v1) /\ (!(v:(64 word_exp) list).
  backend_cv_pull_exp_list_pre' v)`,
  CHEAT_TAC));;

(* word_inst_pull_exp_pre[cv_pre] *)
let backend_64_cv_word_inst_pull_exp_pre = prove
 (`(!v. backend_64_cv_word_inst_pull_exp_pre v) /\
   (!v. backend_64_cv_backend_cv_pull_exp_list_pre v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:331: ML code, not ported *)
(* word_inst_flatten_exp_pre and backend_cv_flatten_exp_list_pre, which the
   next block uses, are made by ML code of the source; this is what HOL4
   knows of it *)
let backend_64_cv_word_inst_flatten_exp_pre_def = new_specification
  ["backend_64_cv_word_inst_flatten_exp_pre";
  "backend_64_cv_backend_cv_flatten_exp_list_pre"] (prove
 (`?(word_inst_flatten_exp_pre':64 word_exp->bool)
  (backend_cv_flatten_exp_list_pre':(64 word_exp) list->bool). (!(v1:64
  word_exp). word_inst_flatten_exp_pre' v1) /\ (!(v:(64 word_exp) list).
  backend_cv_flatten_exp_list_pre' v)`,
  CHEAT_TAC));;

(* word_inst_flatten_exp_pre[cv_pre] *)
let backend_64_cv_word_inst_flatten_exp_pre = prove
 (`(!v. backend_64_cv_word_inst_flatten_exp_pre v) /\
   (!v. backend_64_cv_backend_cv_flatten_exp_list_pre v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:344: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:346: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:348-359: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:361-363: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:365: ML code, not ported *)
(* word_alloc_ssa_cc_trans_exp_pre and backend_cv_ssa_cc_trans_exp_list_pre,
   which the next block uses, are made by ML code of the source; this is
   what HOL4 knows of it *)
let backend_64_cv_word_alloc_ssa_cc_trans_exp_pre_def =
  new_specification ["backend_64_cv_word_alloc_ssa_cc_trans_exp_pre";
  "backend_64_cv_backend_cv_ssa_cc_trans_exp_list_pre"] (prove
 (`?(word_alloc_ssa_cc_trans_exp_pre':num spt->64 word_exp->bool)
  (backend_cv_ssa_cc_trans_exp_list_pre':num spt->(64 word_exp) list->bool).
  (!(v1:64 word_exp) (t:num spt). word_alloc_ssa_cc_trans_exp_pre' t v1)
  /\ (!(v:(64 word_exp) list) (t:num spt).
  backend_cv_ssa_cc_trans_exp_list_pre' t v)`,
  CHEAT_TAC));;

(* word_alloc_ssa_cc_trans_exp_pre[cv_pre,local] *)
let backend_64_cv_word_alloc_ssa_cc_trans_exp_pre = prove
 (`(!v t. backend_64_cv_word_alloc_ssa_cc_trans_exp_pre t v) /\
   (!v t. backend_64_cv_backend_cv_ssa_cc_trans_exp_list_pre t v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:373: ML code, not ported *)
(* word_alloc_ssa_cc_trans_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_word_alloc_ssa_cc_trans_pre_def = new_specification
  ["backend_64_cv_word_alloc_ssa_cc_trans_pre"] (prove
 (`?(word_alloc_ssa_cc_trans_pre':64 word_prog->num spt->num->(num spt#1
  spt#1 spt) list->bool). !(v:64 word_prog) (ssa:num spt) (na:num) (lt:(num
  spt#1 spt#1 spt) list). word_alloc_ssa_cc_trans_pre' v ssa na lt`,
  CHEAT_TAC));;

(* word_alloc_ssa_cc_trans_pre[cv_pre] *)
let backend_64_cv_word_alloc_ssa_cc_trans_pre = prove
 (`!v ssa na lt. backend_64_cv_word_alloc_ssa_cc_trans_pre v ssa na lt`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:380: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:382-387: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:389: ML code, not ported *)
(* word_simp_const_fp_exp_pre and backend_cv_const_fp_exp_list_pre, which
   the next block uses, are made by ML code of the source; this is what HOL4
   knows of it *)
let backend_64_cv_word_simp_const_fp_exp_pre_def = new_specification
  ["backend_64_cv_word_simp_const_fp_exp_pre";
  "backend_64_cv_backend_cv_const_fp_exp_list_pre"] (prove
 (`?(word_simp_const_fp_exp_pre':64 word_exp->(64 word) spt->bool)
  (backend_cv_const_fp_exp_list_pre':(64 word_exp) list->(64 word)
  spt->bool). (!(t1:64 word_exp) (v:(64 word) spt).
  word_simp_const_fp_exp_pre' t1 v) /\ (!(t:(64 word_exp) list) (v:(64 word)
  spt). backend_cv_const_fp_exp_list_pre' t v)`,
  CHEAT_TAC));;

(* word_simp_const_fp_exp_pre[cv_pre,local] *)
let backend_64_cv_word_simp_const_fp_exp_pre = prove
 (`(!t v. backend_64_cv_word_simp_const_fp_exp_pre t v) /\
   (!t v. backend_64_cv_backend_cv_const_fp_exp_list_pre t v)`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:397: ML code, not ported *)
(* word_simp_const_fp_loop_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_word_simp_const_fp_loop_pre_def = new_specification
  ["backend_64_cv_word_simp_const_fp_loop_pre"] (prove
 (`?(word_simp_const_fp_loop_pre':64 word_prog->(64 word) spt->bool). !(v:64
  word_prog) (cs:(64 word) spt). word_simp_const_fp_loop_pre' v cs`,
  CHEAT_TAC));;

(* word_simp_const_fp_loop_pre[cv_pre,local] *)
let backend_64_cv_word_simp_const_fp_loop_pre = prove
 (`!v cs. backend_64_cv_word_simp_const_fp_loop_pre v cs`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:404-411: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:413-453: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:455-456: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:458-460: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:462-465: a proof *)
(* multiword_n2mw_pre, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "backend_64_cv_multiword_n2mw_pre" `:num->bool`;;

(* multiword_2mw_pre[cv_pre] *)
let backend_64_cv_multiword_2mw_pre = prove
 (`!n. backend_64_cv_multiword_n2mw_pre n`,
  CHEAT_TAC);;

(* lemma[local] *)
let backend_64_cv_lemma = prove
 (`!i. num_of_int (abs i) = num_of_int i`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:479: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:481-493: ML code, not ported *)

(* cv_data_to_word_getWords, which the next block uses, is made by ML code
   of the source; this is what HOL4 knows of it *)
let backend_64_cv_cv_data_to_word_getWords_def = new_specification
  ["backend_64_cv_cv_data_to_word_getWords"] (prove
 (`?(cv_data_to_word_getWords':cv->cv->cv). !(cv_v:cv) (cv_aux:cv).
  cv_data_to_word_getWords' cv_v cv_aux = cv_if (cv_ispair cv_v) (cv_if
  (cv_ispair (cv_fst cv_v)) (cv_if (cv_lt (cv_Num 0) (cv_fst (cv_snd (cv_fst
  cv_v)))) (cv_Pair (cv_REVERSE cv_aux) (cv_Pair (cv_fst cv_v) (cv_snd
  cv_v))) (cv_if (cv_ispair (cv_snd (cv_fst cv_v)))
  (cv_data_to_word_getWords' (cv_snd cv_v) (cv_Pair (cv_Pair (cv_fst (cv_fst
  cv_v)) (cv_snd (cv_snd (cv_fst cv_v)))) cv_aux)) (cv_Num 0))) (cv_Num 0))
  (cv_Pair (cv_REVERSE cv_aux) (cv_Num 0))`,
  CHEAT_TAC));;

(* cv_getWords_lemma[local] *)
let backend_64_cv_cv_getWords_lemma = prove
 (`!g acc. cv_size (cv_snd (backend_64_cv_cv_data_to_word_getWords g acc)) <=
  cv_size g`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:506-513: a proof *)

(* data_to_word_StoreAnyConsts_pre, which the next block uses, is made by ML
   code of the source; this is what HOL4 knows of it *)
let backend_64_cv_data_to_word_StoreAnyConsts_pre_def =
  new_specification ["backend_64_cv_data_to_word_StoreAnyConsts_pre"]
  (prove
 (`?(data_to_word_StoreAnyConsts_pre':num->num->num->(bool#64 word_loc)
  list->bool#64 word_loc->bool). !(r1:num) (r2:num) (r3:num) (v:(bool#64
  word_loc) list) (v0:bool#64 word_loc). data_to_word_StoreAnyConsts_pre' r1
  r2 r3 v v0`,
  CHEAT_TAC));;

(* data_to_word_StoreAnyConsts_pre[cv_pre] *)
let backend_64_cv_data_to_word_StoreAnyConsts_pre = prove
 (`!r1 r2 r3 v v0. backend_64_cv_data_to_word_StoreAnyConsts_pre r1 r2 r3 v
  v0`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:521-523: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:525-527: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:529-535: HOL4 computes this statement *)
(* inline *)
let backend_64_cv_inline = prove
 (`data_to_word_Unit = word_Const (n2w 2) /\ partial_app_tag = 31
  /\ closure_tag = 30 /\ (Add_location = 13 /\ AnyArith_location = 12
  /\ Append_location = 33 /\ AppendLenLoop_location = 35
  /\ AppendMainLoop_location = 34 /\ Bignum_location = 39
  /\ ByteCopy_location = 25 /\ ByteCopyAdd_location = 26
  /\ ByteCopyNew_location = 28 /\ ByteCopySub_location = 27
  /\ Compare1_location = 18 /\ Compare_location = 19 /\ Div_location = 16
  /\ Dummy_location = 32 /\ Equal1_location = 20 /\ Equal_location = 21
  /\ FromList1_location = 8 /\ FromList_location = 7 /\ Install_location = 29
  /\ InstallCode_location = 30 /\ InstallData_location = 31
  /\ LongDiv1_location = 22 /\ LongDiv_location = 23 /\ MemCopy_location = 24
  /\ Mod_location = 17 /\ Mul_location = 15 /\ RefArray_location = 10
  /\ RefByte_location = 9 /\ Replicate_location = 11
  /\ StringCmpLoop_location = 38 /\ Sub_location = 14 /\ Unused_location = 37
  /\ XorLoop_location = 36) /\ MAP adjust_var = adjust_vars /\ (!(b:bool)
  (f:'a->'b) (g:'a->'b) (x1:'a). COND b f g x1 = (if b then f x1 else g x1))
  /\ (!(m:num) (n:num). n < m <=> m > n) /\ MAP (get_Word o SND) (ws:('b#'a
  word_loc) list) = get_words ws /\ backend_common_word_shift (:'a) = (if
  dimindex (:'a) = 32 then 2 else 3) /\ data_to_word_list_Seq [] = word_Skip
  /\ (!(x:'a word_prog). data_to_word_list_Seq [x] = x) /\ (!(y:'a word_prog)
  (xs:('a word_prog) list) (x:'a word_prog). data_to_word_list_Seq (CONS x
  (CONS y xs)) = word_Seq x (data_to_word_list_Seq (CONS y xs)))`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:537-539: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:541-545: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:547: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:549-553: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:555: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:557: ML code, not ported *)
(* data_to_word_comp_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let backend_64_cv_data_to_word_comp_pre_def = new_specification
  ["backend_64_cv_data_to_word_comp_pre"] (prove
 (`?(data_to_word_comp_pre':data_to_word_config->num->num->data_prog->bool).
  !(c:data_to_word_config) (secn:num) (l:num) (p:data_prog).
  data_to_word_comp_pre' c secn l p`,
  CHEAT_TAC));;

(* data_to_word_comp_pre[cv_pre,local] *)
let backend_64_cv_data_to_word_comp_pre = prove
 (`!c secn l p. backend_64_cv_data_to_word_comp_pre c secn l p`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:565-566: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:568-569: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:571-577: ML code, not ported *)

(* HOL4 backend_64_cvScript.sml:579: ML code, not ported *)
(* word_alloc_get_heu_pre, which the next block uses, is made by ML code of
   the source; this is what HOL4 knows of it *)
let backend_64_cv_word_alloc_get_heu_pre_def = new_specification
  ["backend_64_cv_word_alloc_get_heu_pre"] (prove
 (`?(word_alloc_get_heu_pre':num->64 word_prog->(num#num#num#num#num) spt#1
  spt->bool). !(fc:num) (v0:64 word_prog) (v:(num#num#num#num#num) spt#1
  spt). word_alloc_get_heu_pre' fc v0 v`,
  CHEAT_TAC));;

(* word_alloc_get_heu_pre[cv_pre] *)
let backend_64_cv_word_alloc_get_heu_pre = prove
 (`!fc v0 v. backend_64_cv_word_alloc_get_heu_pre fc v0 v`,
  CHEAT_TAC);;

(* HOL4 backend_64_cvScript.sml:587: ML code, not ported *)

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["ABS"];;

(* and the interface *)
let _ = unhide_overloads ();;
