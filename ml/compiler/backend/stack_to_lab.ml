(* ======================================================== *)
(*  stack_to_lab: ported from HOL4's
    compiler/backend/stack_to_labScript.sml
    A definition theory, with 9 definitions, 1 datatype and 1
    theorem.  Needed by 8 files of the port.  *)
(* ======================================================== *)

(*
  This compiler phase maps stackLang programs, which have structure
  such as If, While, Return etc, to labLang programs that are a soup
  of goto-like jumps.
*)

needs "compiler/backend/bvl_to_bvi.ml";;
needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/labLang.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/stack_alloc.ml";;
needs "compiler/backend/stack_names.ml";;
needs "compiler/backend/stack_rawcall.ml";;
needs "compiler/backend/stack_remove.ml";;
needs "compiler/backend/word_to_stack.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "misc/misc.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "stack_to_lab"
  ["bvl_to_bvi"; "labLang"; "stackLang"; "stack_alloc"; "stack_names";
   "stack_rawcall"; "stack_remove"; "word_to_stack"];;

(* HOL4 stack_to_labScript.sml:17: the overload Asm, which the port expands *)

let compile_jump_def = define_cases
  `(compile_jump (INL n) = lab_LabAsm (lab_Jump (lab_Lab n 0)) (n2w 0) [] 0) /\
   (compile_jump (INR r) = (\a. lab_Asm (Asmi a)) (asm_JumpReg r) [] 0)`;;

let negate_def = define_cases
  `(negate asm_Less = asm_NotLess) /\
   (negate asm_Equal = asm_NotEqual) /\
   (negate asm_Lower = asm_NotLower) /\
   (negate asm_Test = asm_NotTest) /\
   (negate asm_NotLess = asm_Less) /\
   (negate asm_NotEqual = asm_Equal) /\
   (negate asm_NotLower = asm_Lower) /\
   (negate asm_NotTest = asm_Test)`;;
add_simp negate_def;;

let find_lab_def = new_definition
  `stack_to_lab_find_lab n labs =
     match oEL n labs with NONE -> (0:num)
     | SOME k -> k`;;

(* HOL4 stack_to_labScript.sml:42: the overload ++, which the port writes as
   an application of misc_Append *)

(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let stack_to_lab_flatten_def,stack_to_lab_flatten_ind = define_guess_cheat
  `stack_to_lab_flatten t p n m conts breaks =
     match p with stack_Tick -> (misc_List [(\a. lab_Asm (Asmi a)) (asm_Inst
       (asm_Skip)) [] 0],F,m)
     | stack_Inst a -> (misc_List [(\a. lab_Asm (Asmi a)) (asm_Inst a) []
       0],F,m)
     | stack_Halt _ -> (misc_List [lab_LabAsm lab_Halt (n2w 0) [] 0],T,m)
     | stack_Seq p1 p2 ->
         let (xs,nr1,m) = stack_to_lab_flatten F p1 n m conts breaks in
         let (ys,nr2,m) = stack_to_lab_flatten F p2 n m conts breaks in
           if t then (misc_Append (misc_Append xs (misc_List [lab_Label n 1
             0])) ys,(nr1 \/ nr2),m)
           else (misc_Append xs ys,(nr1 \/ nr2),m)
     | stack_If c r ri p1 p2 ->
         let (xs,nr1,m) = stack_to_lab_flatten F p1 n m conts breaks in
         let (ys,nr2,m) = stack_to_lab_flatten F p2 n m conts breaks in
           if (p1 = stack_Skip) /\ (p2 = stack_Skip) then (misc_List [],F,m)
           else if p1 = stack_Skip then
             (misc_Append (misc_Append (misc_List [lab_LabAsm (lab_JumpCmp c
               r ri (lab_Lab n m)) (n2w 0) [] 0]) ys)
              (misc_List [lab_Label n m 0]),F,m + 1)
           else if p2 = stack_Skip then
             (misc_Append (misc_Append (misc_List [lab_LabAsm (lab_JumpCmp
               (negate c) r ri (lab_Lab n m)) (n2w 0) [] 0]) xs)
              (misc_List [lab_Label n m 0]),F,m + 1)
           else if nr1 then
             (misc_Append (misc_Append (misc_Append (misc_List [lab_LabAsm
               (lab_JumpCmp (negate c) r ri (lab_Lab n m)) (n2w 0) [] 0]) xs)
              (misc_List [lab_Label n m 0])) ys,nr2,m + 1)
           else if nr2 then
             (misc_Append (misc_Append (misc_Append (misc_List [lab_LabAsm
               (lab_JumpCmp c r ri (lab_Lab n m)) (n2w 0) [] 0]) ys)
              (misc_List [lab_Label n m 0])) xs,nr1,m + 1)
           else (misc_Append (misc_Append (misc_Append (misc_Append
             (misc_List [lab_LabAsm (lab_JumpCmp c r ri (lab_Lab n m)) (n2w 0)
             [] 0]) ys)
              (misc_List [lab_LabAsm (lab_Jump (lab_Lab n (m + 1))) (n2w 0)
                [] 0; lab_Label n m 0])) xs)
              (misc_List [lab_Label n (m + 1) 0]),(nr1 /\ nr2),m + 2)
     | stack_Loop p1 ->
         let cont_lab = m in
         let break_lab = m + 1 in
         let (xs,_,m) = stack_to_lab_flatten F p1 n (m + 2) (CONS cont_lab
           conts) (CONS break_lab breaks) in
           (misc_Append (misc_Append (misc_List [lab_Label n cont_lab 0])
            xs)
            (misc_List [lab_LabAsm (lab_Jump (lab_Lab n cont_lab)) (n2w 0)
              [] 0;
                  lab_Label n break_lab 0]),F,m)
     | stack_Raise r -> (misc_List [(\a. lab_Asm (Asmi a)) (asm_JumpReg r)
       [] 0],T,m)
     | stack_Return r -> (misc_List [(\a. lab_Asm (Asmi a)) (asm_JumpReg r)
       [] 0],T,m)
     | stack_Break k -> (misc_List [lab_LabAsm (lab_Jump (lab_Lab n
       (stack_to_lab_find_lab k breaks))) (n2w 0) [] 0],T,m)
     | stack_Continue k -> (misc_List [lab_LabAsm (lab_Jump (lab_Lab n
       (stack_to_lab_find_lab k conts))) (n2w 0) [] 0],T,m)
     | stack_RawCall n -> (misc_List [lab_LabAsm (lab_Jump (lab_Lab n 1))
       (n2w 0) [] 0],T,m)
     | stack_Call NONE dest handler -> (misc_List [compile_jump dest],T,m)
     | stack_Call (SOME (p1,lr,l1,l2)) dest handler ->
         (let (xs,nr1,m) = stack_to_lab_flatten F p1 n m conts breaks in
         let prefix = misc_Append (misc_List [lab_LabAsm (lab_LocValue lr
           (lab_Lab l1 l2)) (n2w 0) [] 0;
                  compile_jump dest; lab_Label l1 l2 0]) xs in
         (match handler with NONE -> (prefix,nr1,m)
         | SOME (p2,k1,k2) ->
             let (ys,nr2,m) = stack_to_lab_flatten F p2 n m conts breaks in
               (misc_Append prefix (misc_Append (misc_Append (misc_List
                 [lab_LabAsm (lab_Jump (lab_Lab n m)) (n2w 0) [] 0; lab_Label
                 k1 k2 0])
               ys) (misc_List [lab_Label n m 0])),(nr1 /\ nr2),m + 1)))
     | stack_JumpLower r1 r2 target ->
         (misc_List [lab_LabAsm (lab_JumpCmp asm_Lower r1 (asm_Reg r2)
           (lab_Lab target 0)) (n2w 0) [] 0],F,m)
     | stack_FFI ffi_index _ _ _ _ lr -> (misc_List [lab_LabAsm
       (lab_LocValue lr (lab_Lab n m)) (n2w 0) [] 0;
                              lab_LabAsm (lab_CallFFI ffi_index) (n2w 0) []
                                0;
                              lab_Label n m 0],F,m + 1)
     | stack_LocValue i l1 l2 -> (misc_List [lab_LabAsm (lab_LocValue i
       (lab_Lab l1 l2)) (n2w 0) [] 0],F,m)
     | stack_Install _ _ _ _ ret ->
       (misc_List [lab_LabAsm (lab_LocValue ret (lab_Lab n m)) (n2w 0) [] 0;
       lab_LabAsm lab_Install (n2w 0) [] 0;
       lab_Label n m 0],F,m + 1)
     | stack_ShMemOp op r ad -> (misc_List [lab_Asm (ShareMem op r ad) []
       0],F,m)
     | stack_CodeBufferWrite r1 r2 ->
       (misc_List [lab_Asm (Cbw r1 r2) [] 0],F,m)
     | _ -> (misc_List [],F,m)`;;
(* HOL4 stack_to_labScript.sml:115-124: HOL4 computes this statement *)
let flatten_pmatch = prove
 (`!(p:'a stack_prog) (n:num) (m:num) (conts:num list) (breaks:num list).
  stack_to_lab_flatten (t:bool) p n m conts breaks = (match p with stack_Tick
  -> (misc_List [lab_Asm (Asmi (asm_Inst asm_Skip)) [] 0],F,m) | stack_Inst a
  -> (misc_List [lab_Asm (Asmi (asm_Inst a)) [] 0],F,m) | stack_Halt _01 ->
  (misc_List [lab_LabAsm lab_Halt (n2w 0) [] 0],T,m) | stack_Seq p1 p2 ->
  (let ((xs:('a line) app_list),(nr1:bool),(m:num)) = stack_to_lab_flatten F
  p1 n m conts breaks in (let ((ys:('a line) app_list),(nr2:bool),(m:num)) =
  stack_to_lab_flatten F p2 n m conts breaks in (if t then (misc_Append
  (misc_Append xs (misc_List [lab_Label n 1 0])) ys,(nr1 \/ nr2),m) else
  (misc_Append xs ys,(nr1 \/ nr2),m)))) | stack_If c r ri p1 p2 -> (let
  ((xs:('a line) app_list),(nr1:bool),(m:num)) = stack_to_lab_flatten F p1 n
  m conts breaks in (let ((ys:('a line) app_list),(nr2:bool),(m:num)) =
  stack_to_lab_flatten F p2 n m conts breaks in (if p1 = stack_Skip /\ p2 =
  stack_Skip then (misc_List [],F,m) else (if p1 = stack_Skip then
  (misc_Append (misc_Append (misc_List [lab_LabAsm (lab_JumpCmp c r ri
  (lab_Lab n m)) (n2w 0) [] 0]) ys) (misc_List [lab_Label n m 0]),F,m + 1)
  else (if p2 = stack_Skip then (misc_Append (misc_Append (misc_List
  [lab_LabAsm (lab_JumpCmp (negate c) r ri (lab_Lab n m)) (n2w 0) [] 0]) xs)
  (misc_List [lab_Label n m 0]),F,m + 1) else (if nr1 then (misc_Append
  (misc_Append (misc_Append (misc_List [lab_LabAsm (lab_JumpCmp (negate c) r
  ri (lab_Lab n m)) (n2w 0) [] 0]) xs) (misc_List [lab_Label n m 0]))
  ys,nr2,m + 1) else (if nr2 then (misc_Append (misc_Append (misc_Append
  (misc_List [lab_LabAsm (lab_JumpCmp c r ri (lab_Lab n m)) (n2w 0) [] 0])
  ys) (misc_List [lab_Label n m 0])) xs,nr1,m + 1) else (misc_Append
  (misc_Append (misc_Append (misc_Append (misc_List [lab_LabAsm (lab_JumpCmp
  c r ri (lab_Lab n m)) (n2w 0) [] 0]) ys) (misc_List [lab_LabAsm (lab_Jump
  (lab_Lab n (m + 1))) (n2w 0) [] 0; lab_Label n m 0])) xs) (misc_List
  [lab_Label n (m + 1) 0]),(nr1 /\ nr2),m + 2)))))))) | stack_Loop p1 -> (let
  cont_lab = m in (let break_lab = m + 1 in (let ((xs:('a line)
  app_list),(_02:bool),(m:num)) = stack_to_lab_flatten F p1 n (m + 2) (CONS
  cont_lab conts) (CONS break_lab breaks) in (misc_Append (misc_Append
  (misc_List [lab_Label n cont_lab 0]) xs) (misc_List [lab_LabAsm (lab_Jump
  (lab_Lab n cont_lab)) (n2w 0) [] 0; lab_Label n break_lab 0]),F,m)))) |
  stack_Raise r -> (misc_List [lab_Asm (Asmi (asm_JumpReg r)) [] 0],T,m) |
  stack_Return r -> (misc_List [lab_Asm (Asmi (asm_JumpReg r)) [] 0],T,m) |
  stack_Break k -> (misc_List [lab_LabAsm (lab_Jump (lab_Lab n
  (stack_to_lab_find_lab k breaks))) (n2w 0) [] 0],T,m) | stack_Continue k ->
  (misc_List [lab_LabAsm (lab_Jump (lab_Lab n (stack_to_lab_find_lab k
  conts))) (n2w 0) [] 0],T,m) | stack_RawCall n -> (misc_List [lab_LabAsm
  (lab_Jump (lab_Lab n 1)) (n2w 0) [] 0],T,m) | stack_Call NONE dest handler
  -> (misc_List [compile_jump dest],T,m) | stack_Call (SOME (p1,lr,l1,l2))
  dest handler -> (let ((xs:('a line) app_list),(nr1:bool),(m:num)) =
  stack_to_lab_flatten F p1 n m conts breaks in (let prefix = misc_Append
  (misc_List [lab_LabAsm (lab_LocValue lr (lab_Lab l1 l2)) (n2w 0) [] 0;
  compile_jump dest; lab_Label l1 l2 0]) xs in (match handler with NONE ->
  (prefix,nr1,m) | SOME (p2,k1,k2) -> (let ((ys:('a line)
  app_list),(nr2:bool),(m:num)) = stack_to_lab_flatten F p2 n m conts breaks
  in (misc_Append prefix (misc_Append (misc_Append (misc_List [lab_LabAsm
  (lab_Jump (lab_Lab n m)) (n2w 0) [] 0; lab_Label k1 k2 0]) ys) (misc_List
  [lab_Label n m 0])),(nr1 /\ nr2),m + 1))))) | stack_JumpLower r1 r2 target
  -> (misc_List [lab_LabAsm (lab_JumpCmp asm_Lower r1 (asm_Reg r2) (lab_Lab
  target 0)) (n2w 0) [] 0],F,m) | stack_FFI ffi_index _01 _1 _2 _3 lr ->
  (misc_List [lab_LabAsm (lab_LocValue lr (lab_Lab n m)) (n2w 0) [] 0;
  lab_LabAsm (lab_CallFFI ffi_index) (n2w 0) [] 0; lab_Label n m 0],F,m + 1)
  | stack_LocValue i l1 l2 -> (misc_List [lab_LabAsm (lab_LocValue i (lab_Lab
  l1 l2)) (n2w 0) [] 0],F,m) | stack_Install _01 _1 _2 _3 ret -> (misc_List
  [lab_LabAsm (lab_LocValue ret (lab_Lab n m)) (n2w 0) [] 0; lab_LabAsm
  lab_Install (n2w 0) [] 0; lab_Label n m 0],F,m + 1) | stack_ShMemOp op r ad
  -> (misc_List [lab_Asm (ShareMem op r ad) [] 0],F,m) |
  stack_CodeBufferWrite r1 r2 -> (misc_List [lab_Asm (Cbw r1 r2) [] 0],F,m) |
  _0' -> (misc_List [],F,m))`,
  CHEAT_TAC);;

let is_Seq_def = new_definition
  `is_Seq x1 =
   match x1 with
     stack_Seq p1 p2 -> T
   | _ -> F`;;

let prog_to_section_def = new_definition
  `prog_to_section (n,p) =
     let (lines,_,m) = (stack_to_lab_flatten T p n (next_lab p 2) [] []) in
       Section n (append (misc_Append lines
         (misc_List [lab_Label n (if is_Seq p then m else 1) 0])))`;;

let is_gen_gc_def = new_definition
  `is_gen_gc x1' =
     match x1' with
       data_to_word_Generational l -> T
     | _ -> F`;;

let stack_to_lab_config_FIELDS = define_record "stack_to_lab_config"
  ["reg_names","num spt";
   "jump","bool";
   (* whether to compile to JumpLower or If Lower ... in stack_remove*)
   "perf_calls","bool"
   (* unverified: emit C-stack shadowing for perf call graphs (x64 only) *)
  ];;

let stack_to_lab_compile_def = new_definition
  `stack_to_lab_compile stack_conf data_conf max_heap sp offset prog =
     let prog = stack_rawcall_compile prog in
     let prog = stack_alloc_compile data_conf prog in
     let prog = stack_remove_compile (stack_to_lab_config_jump stack_conf)
       offset (is_gen_gc (data_to_word_config_gc_kind data_conf))
                  max_heap sp InitGlobals_location prog in
     let prog = stack_names_compile (stack_to_lab_config_reg_names
       stack_conf) prog in
       MAP prog_to_section prog`;;

let compile_no_stubs_def = new_definition
  `compile_no_stubs f jump offset sp prog =
   MAP prog_to_section
     (stack_names_compile f
       (MAP (stack_remove_prog_comp jump offset sp)
         (MAP stack_alloc_prog_comp prog)))`;;

(* and the interface *)
let _ = unhide_overloads ();;
