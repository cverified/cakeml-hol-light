(* ======================================================== *)
(*  stack_namesProof: ported from HOL4's
    compiler/backend/proofs/stack_namesProofScript.sml
    A proof theory about stack_names.ml, with 2 definitions and 38
    theorems.  Needed by stack_to_labProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for stack_names
*)

needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/semantics/stackProps.ml";;
needs "compiler/backend/semantics/stackSem.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/stack_names.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "stack_namesProof"
  ["stackProps"; "stackSem"; "stack_names"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code";
   "code_buffer","code_buffer";
   "memory","memory";
   "oracle","ag32Bootstrap_oracle";
   "oracle","arm8Bootstrap_oracle";
   "oracle","x64Bootstrap_oracle";
   "oracle","x64_32Bootstrap_oracle"];;

(* HOL4 stack_namesProofScript.sml:10-11: an overload that the source brings
   to the front: prog_comp, written out as stack_names_prog_comp *)
(* HOL4 stack_namesProofScript.sml:10-11: an overload that the source brings
   to the front: comp, written out as stack_names_comp *)

let rename_state_def = new_definition
  `rename_state compile_rest f s = stackSem_state_ffi_save_regs_fupd (K (IMAGE
  (tlookup f) (stackSem_state_ffi_save_regs s)))
  (stackSem_state_compile_oracle_fupd (K ((I ## stack_names_compile f ## I) o
  stackSem_state_compile_oracle s)) (stackSem_state_compile_fupd (K
  compile_rest) (stackSem_state_code_fupd (K (fromAList (stack_names_compile f
  (toAList (stackSem_state_code s))))) (stackSem_state_regs_fupd (K (MAP_KEYS
  (tlookup f) (stackSem_state_regs s)))
    s))))`;;

let rename_state_with_clock = prove
 (`rename_state c f (stackSem_state_clock_fupd (K k) s) =
  stackSem_state_clock_fupd (K k) (rename_state c f s)`,
  CHEAT_TAC);;

let rename_state_const = prove
 (`stackSem_state_memory
      (rename_state c f s) = stackSem_state_memory s /\ stackSem_state_be
      (rename_state c f s) = stackSem_state_be s /\ stackSem_state_mdomain
      (rename_state c f s) = stackSem_state_mdomain s
        /\ stackSem_state_sh_mdomain
      (rename_state c f s) = stackSem_state_sh_mdomain s
        /\ stackSem_state_code_buffer
      (rename_state c f s) = stackSem_state_code_buffer s
        /\ stackSem_state_clock
      (rename_state c f s) = stackSem_state_clock s
        /\ stackSem_state_compile
      (rename_state c f s) = c /\ stackSem_state_use_stack
      (rename_state c f s) = stackSem_state_use_stack s
        /\ stackSem_state_fp_regs
      (rename_state c f s) = stackSem_state_fp_regs s`,
  CHEAT_TAC);;
add_simp rename_state_const;;

let rename_state_with_memory = prove
 (`rename_state c f (stackSem_state_memory_fupd (K k) s) =
  stackSem_state_memory_fupd (K k) (rename_state c f s)`,
  CHEAT_TAC);;

let dec_clock_rename_state = prove
 (`stackSem_dec_clock (rename_state c x y) = rename_state c x
  (stackSem_dec_clock y)`,
  CHEAT_TAC);;

let mem_load_rename_state = prove
 (`stackSem_mem_load x (rename_state c f s) = stackSem_mem_load x s`,
  CHEAT_TAC);;
add_simp mem_load_rename_state;;

let mem_store_rename_state = prove
 (`stackSem_mem_store x y (rename_state c f s) = OPTION_MAP (rename_state c
  f) (stackSem_mem_store x y s)`,
  CHEAT_TAC);;
add_simp mem_store_rename_state;;

let get_var_find_name = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
    stackSem_get_var (tlookup f v) (rename_state c f s) = stackSem_get_var
      v s`,
  CHEAT_TAC);;
add_simp get_var_find_name;;

let get_var_imm_find_name = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_get_var_imm (ri_find_name f ri) (rename_state c f s) =
   stackSem_get_var_imm ri s`,
  CHEAT_TAC);;
add_simp get_var_imm_find_name;;

let FLOOKUP_rename_state_find_name = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   FLOOKUP (stackSem_state_regs (rename_state c f s)) (tlookup f k) =
     FLOOKUP (stackSem_state_regs s) k`,
  CHEAT_TAC);;
add_simp FLOOKUP_rename_state_find_name;;

let sh_mem_load_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_load (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_load x y s),(rename_state c f) (SND
     (stackSem_sh_mem_load x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_load_rename_state;;

let sh_mem_store_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_store (tlookup f x) y (rename_state c f s) =
   ((FST (stackSem_sh_mem_store x y s):('a stackSem_result)
     option),(rename_state c f) (SND (stackSem_sh_mem_store x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_store_rename_state;;

let sh_mem_load_byte_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_load_byte (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_load_byte x y s),(rename_state c f) (SND
     (stackSem_sh_mem_load_byte x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_load_byte_rename_state;;

let sh_mem_store_byte_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_store_byte (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_store_byte x y s),(rename_state c f) (SND
     (stackSem_sh_mem_store_byte x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_store_byte_rename_state;;

let sh_mem_load16_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_load16 (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_load16 x y s),(rename_state c f) (SND
     (stackSem_sh_mem_load16 x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_load16_rename_state;;

let sh_mem_store16_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_store16 (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_store16 x y s),(rename_state c f) (SND
     (stackSem_sh_mem_store16 x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_store16_rename_state;;

let sh_mem_load32_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_load32 (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_load32 x y s),(rename_state c f) (SND
     (stackSem_sh_mem_load32 x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_load32_rename_state;;

let sh_mem_store32_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_sh_mem_store32 (tlookup f x) y (rename_state c f s) =
   (FST (stackSem_sh_mem_store32 x y s),(rename_state c f) (SND
     (stackSem_sh_mem_store32 x y s)))`,
  CHEAT_TAC);;
add_simp sh_mem_store32_rename_state;;

let sh_mem_op_rename_store = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   sh_mem_op op (tlookup f r) a (rename_state c f s) =
   (FST (sh_mem_op op r a s),(rename_state c f) (SND (sh_mem_op op r a
     s)))`,
  CHEAT_TAC);;
add_simp sh_mem_op_rename_store;;

(* prog_comp_eta[local] *)
let stack_namesProof_prog_comp_eta = prove
 (`stack_names_prog_comp f = (\(x,y). (x,stack_names_comp f y))`,
  CHEAT_TAC);;

let find_code_rename_state = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_find_code (dest_find_name f dest) (stackSem_state_regs
     (rename_state c f s)) (stackSem_state_code (rename_state c f s)) =
   OPTION_MAP (stack_names_comp f) (stackSem_find_code dest
     (stackSem_state_regs s) (stackSem_state_code s))`,
  CHEAT_TAC);;
add_simp find_code_rename_state;;

let set_var_find_name = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   rename_state c f (stackSem_set_var x y z) =
   stackSem_set_var (tlookup f x) y (rename_state c f z)`,
  CHEAT_TAC);;

let set_fp_var_find_name = prove
 (`rename_state c f (stackSem_set_fp_var x y z) =
   stackSem_set_fp_var x y (rename_state c f z)`,
  CHEAT_TAC);;

let inst_rename = prove
 (`BIJ (tlookup f) UNIV UNIV ==>
   stackSem_inst (inst_find_name f i) (rename_state c f s) =
   OPTION_MAP (rename_state c f) (stackSem_inst i s)`,
  CHEAT_TAC);;

(* MAP_FST_compile *)
let stack_namesProof_MAP_FST_compile = prove
 (`MAP FST (stack_names_compile f c) = MAP FST c`,
  CHEAT_TAC);;
add_simp stack_namesProof_MAP_FST_compile;;

let domain_rename_state_code = prove
 (`sptree_domain (stackSem_state_code (rename_state c f s)) = sptree_domain
  (stackSem_state_code s)`,
  CHEAT_TAC);;
add_simp domain_rename_state_code;;

(* [local] *)
let comp_STOP_Loop = prove
 (`stack_names_comp f (stackSem_STOP (stack_Loop c1)) =
     stackSem_STOP (stack_Loop (stack_names_comp f c1))`,
  CHEAT_TAC);;

(* get_labels_comp[local] *)
let stack_namesProof_get_labels_comp = prove
 (`!f p. stackSem_get_labels (stack_names_comp f p) = stackSem_get_labels p`,
  CHEAT_TAC);;

(* [local] *)
let loc_check_rename_state = prove
 (`loc_check (stackSem_state_code (rename_state c f s)) (l1,l2) =
     loc_check (stackSem_state_code s) (l1,l2)`,
  CHEAT_TAC);;

(* comp_correct[local] *)
let stack_namesProof_comp_correct = prove
 (`!p s r t.
      stackSem_evaluate (p,s) = (r,t) /\ BIJ (tlookup f) UNIV UNIV /\
      ~(stackSem_state_use_alloc s) /\ ~(stackSem_state_use_store s)
        /\ ~(stackSem_state_use_stack s) /\ stackSem_state_compile
      s = (\cfg. c cfg o (stack_names_compile f)) ==>
      stackSem_evaluate (stack_names_comp f p,rename_state c f s) =
        (r,rename_state c f t)`,
  CHEAT_TAC);;

(* compile_semantics *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let stack_namesProof_compile_semantics = prove
 (cake_as_vars (fun () ->
    `BIJ (tlookup f) UNIV UNIV /\
      ~(stackSem_state_use_alloc s) /\ ~(stackSem_state_use_store s)
        /\ ~(stackSem_state_use_stack s) /\ stackSem_state_compile
      s = (\cfg. c cfg o (stack_names_compile f)) ==>
      stackSem_semantics start (rename_state c f s) = stackSem_semantics
        start s`),
  CHEAT_TAC);;

(* [local] *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let compile_semantics_alt = prove
 (cake_as_vars (fun () ->
    `!s t.
         BIJ (tlookup f) UNIV UNIV /\ (rename_state
           (stackSem_state_compile t) f s = t) /\ stackSem_state_compile
         s = (\c. stackSem_state_compile t c o (stack_names_compile f)) /\
         ~(stackSem_state_use_alloc s) /\ ~(stackSem_state_use_store s)
           /\ ~(stackSem_state_use_stack s) ==>
         stackSem_semantics start t = stackSem_semantics start s`),
  CHEAT_TAC);;

let stack_namesProof_make_init_def = new_definition
  `stack_namesProof_make_init f code oracle' (s:('a,'c,'ffi)stackSem_state) =
  stackSem_state_ffi_save_regs_fupd (K (IMAGE (LINV (tlookup f) UNIV)
  (stackSem_state_ffi_save_regs s))) (stackSem_state_compile_oracle_fupd (K
  oracle') (stackSem_state_compile_fupd (K (\cfg. stackSem_state_compile s cfg
  o (stack_names_compile f))) (stackSem_state_regs_fupd (K (MAP_KEYS (LINV
  (tlookup f) UNIV) (stackSem_state_regs s))) (stackSem_state_code_fupd (K
  code)
     s))))
   // code_buffer := <| position := 0w; buffer := []; space_left := 0 |>;
   // data_buffer := <| position := 0w; buffer := []; space_left := 0 |>;`;;

(* make_init_semantics *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let stack_namesProof_make_init_semantics = prove
 (cake_as_vars (fun () ->
    `~(stackSem_state_use_alloc s) /\ ~(stackSem_state_use_store s)
  /\ ~(stackSem_state_use_stack s) /\
     BIJ (tlookup f) UNIV UNIV /\ ALL_DISTINCT (MAP FST code)
       /\ stackSem_state_code
     s = fromAList (stack_names_compile f code)
       /\ stackSem_state_compile_oracle
     s = (I ## stack_names_compile f ## I) o oracle ==>
     stackSem_semantics start s = stackSem_semantics start
       (stack_namesProof_make_init f (fromAList code) oracle s)`),
  CHEAT_TAC);;

let stack_names_lab_pres = prove
 (`!f p.
   stackProps_extract_labels p = stackProps_extract_labels
     (stack_names_comp f p)`,
  CHEAT_TAC);;

(* [local] *)
let names_ok_imp = prove
 (`stack_names_names_ok f (asm_config_reg_count c) (asm_config_avoid_regs c)
  ==>
   (!n. reg_name n c ==>
   reg_ok (tlookup f n) c)`,
  CHEAT_TAC);;

(* [local] *)
let names_ok_imp2 = prove
 (`stack_names_names_ok f (asm_config_reg_count c) (asm_config_avoid_regs c)
  /\ ~(n = n') /\
   reg_name n c /\ reg_name n' c ==> ~(tlookup f n = tlookup f n')`,
  CHEAT_TAC);;

(* [local] *)
let stack_names_comp_stack_asm_ok = prove
 (`!f p.
   stack_asm_name c p /\ stack_names_names_ok f (asm_config_reg_count c)
     (asm_config_avoid_regs c) /\
   fixed_names f c ==>
   stack_asm_ok c (stack_names_comp f p)`,
  CHEAT_TAC);;

let stack_names_stack_asm_ok = prove
 (`ALL (\(n,p). stack_asm_name c p) prog /\
   stack_names_names_ok f (asm_config_reg_count c) (asm_config_avoid_regs c)
     /\
   fixed_names f c ==>
   ALL (\(n,p). stack_asm_ok c p) (stack_names_compile f prog)`,
  CHEAT_TAC);;

let stack_names_call_args = prove
 (`stack_names_compile f p = p' /\
   ALL (\p. call_args p 1 2 3 4 0) (MAP SND p) ==>
   ALL (\p. call_args p (tlookup f 1)
                          (tlookup f 2)
                          (tlookup f 3)
                          (tlookup f 4)
                          (tlookup f 0)) (MAP SND p')`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
