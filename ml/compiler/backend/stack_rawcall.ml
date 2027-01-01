(* ======================================================== *)
(*  stack_rawcall: ported from HOL4's
    compiler/backend/stack_rawcallScript.sml
    A definition theory, with 7 definitions and 4 theorems.  Needed
    by stack_rawcallProof.ml, stack_to_lab.ml and
    stack_to_labProof.ml.  *)
(* ======================================================== *)

(*
  This compiler phase introduces calls past the stack allocation code
  that is present at almost every start of function. A call past stack
  allocation is called a RawCall. RawCalls are introduced to shortcut
  some bookkeeping during tail-calls to known locations, i.e
  `Call NONE (INL dest) ..`.
*)

needs "compiler/backend/data_to_word.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/patternMatches.ml";;
needs "lib/sptree.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "stack_rawcall"
  ["data_to_word"; "stackLang"];;

(* collect stack allocation information *)

let seq_stack_alloc_def = new_definition
  `seq_stack_alloc (p:'a stack_prog) =
     match p with stack_Seq (stack_StackAlloc k) _ -> SOME k | _ -> NONE`;;

let seq_stack_alloc_pmatch = prove
 (`seq_stack_alloc (p:'a stack_prog) =
     match p with stack_Seq (stack_StackAlloc k) _ -> SOME k | _ -> NONE`,
  CHEAT_TAC);;

let collect_info_def,collect_info_ind = define_rec
  `(collect_info [] f = f) /\
   (collect_info (CONS (n,(b:'a stack_prog)) xs) f =
         collect_info xs (match seq_stack_alloc b with NONE -> f
                          | SOME k -> sptree_insert n k f))`;;

(* optimise based on stack allocation information *)

let dest_case_def = new_definition
  `dest_case (p1:'a stack_prog) (p2:'a stack_prog) =
     match p1 with stack_StackFree k -> (match p2 with stack_Call NONE (INL
       d) NONE -> SOME (k,d) | _ -> NONE)
     | _ -> NONE`;;

let dest_case_pmatch = prove
 (`dest_case (p1:'a stack_prog) (p2:'a stack_prog) =
     match p1 with stack_StackFree k -> (match p2 with stack_Call NONE (INL
       d) NONE -> SOME (k,d) | _ -> NONE)
     | _ -> NONE`,
  CHEAT_TAC);;

let comp_seq_def = new_definition
  `comp_seq (p1:'a stack_prog) (p2:'a stack_prog) i (default:'a stack_prog) =
   match dest_case p1 p2 with SOME (k,dest) ->
       (match sptree_lookup dest i with NONE -> default
        | SOME l ->
            if l = k then stack_RawCall dest else if l < k then stack_Seq
              (stack_StackFree (k - l)) (stack_RawCall dest) else stack_Seq
              stack_Tick (stack_Seq (stack_StackAlloc (l - k)) (stack_RawCall
              dest)))
   | _ -> default`;;

make_size "stack_prog";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let stack_rawcall_comp_def,stack_rawcall_comp_ind = define_wf
  `MEASURE (\(x0,x1). stack_prog_size (\x. 0) x1)`
  `stack_rawcall_comp i (p:'a stack_prog) =
     match p with stack_Seq p1 p2 -> comp_seq p1 p2 i (stack_Seq
       (stack_rawcall_comp i p1) (stack_rawcall_comp i p2))
     | stack_If c r ri p1 p2 -> stack_If c r ri (stack_rawcall_comp i p1)
       (stack_rawcall_comp i p2)
     | stack_Loop p1 -> stack_Loop (stack_rawcall_comp i p1)
     | stack_Call (SOME (p1,lr,l1,l2)) dest NONE ->
         stack_Call (SOME (stack_rawcall_comp i p1,lr,l1,l2)) dest NONE
     | stack_Call (SOME (p1,lr,l1,l2)) dest (SOME (p2,k1,k2)) ->
         stack_Call (SOME (stack_rawcall_comp i p1,lr,l1,l2)) dest (SOME
           (stack_rawcall_comp i p2,k1,k2))
     | _ -> p`;;
(* HOL4 stack_rawcallScript.sml:85-93: HOL4 computes this statement *)
(* comp_pmatch *)
let stack_rawcall_comp_pmatch = prove
 (`!(i:num spt) (p:'a stack_prog). stack_rawcall_comp i p = PMATCH p
  [PMATCH_ROW (UNCURRY (\(p1:'a stack_prog) (p2:'a stack_prog). stack_Seq p1
  p2)) (UNCURRY (\(p1:'a stack_prog) (p2:'a stack_prog). T)) (UNCURRY
  (\(p1:'a stack_prog) (p2:'a stack_prog). comp_seq p1 p2 i (stack_Seq
  (stack_rawcall_comp i p1) (stack_rawcall_comp i p2)))); PMATCH_ROW (UNCURRY
  (\(c:cmp). UNCURRY (\(r:num). UNCURRY (\(ri:'a asm_reg_imm). UNCURRY
  (\(p1:'a stack_prog) (p2:'a stack_prog). stack_If c r ri p1 p2)))))
  (UNCURRY (\(c:cmp). UNCURRY (\(r:num). UNCURRY (\(ri:'a asm_reg_imm).
  UNCURRY (\(p1:'a stack_prog) (p2:'a stack_prog). T))))) (UNCURRY (\(c:cmp).
  UNCURRY (\(r:num). UNCURRY (\(ri:'a asm_reg_imm). UNCURRY (\(p1:'a
  stack_prog) (p2:'a stack_prog). stack_If c r ri (stack_rawcall_comp i p1)
  (stack_rawcall_comp i p2)))))); PMATCH_ROW (\(p1:'a stack_prog). stack_Loop
  p1) (\(p1:'a stack_prog). T) (\(p1:'a stack_prog). stack_Loop
  (stack_rawcall_comp i p1)); PMATCH_ROW (UNCURRY (\(p1:'a stack_prog).
  UNCURRY (\(lr:num). UNCURRY (\(l1:num). UNCURRY (\(l2:num) (dest:num+num).
  stack_Call (SOME (p1,lr,l1,l2)) dest NONE))))) (UNCURRY (\(p1:'a
  stack_prog). UNCURRY (\(lr:num). UNCURRY (\(l1:num). UNCURRY (\(l2:num)
  (dest:num+num). T))))) (UNCURRY (\(p1:'a stack_prog). UNCURRY (\(lr:num).
  UNCURRY (\(l1:num). UNCURRY (\(l2:num) (dest:num+num). stack_Call (SOME
  (stack_rawcall_comp i p1,lr,l1,l2)) dest NONE))))); PMATCH_ROW (UNCURRY
  (\(p1:'a stack_prog). UNCURRY (\(lr:num). UNCURRY (\(l1:num). UNCURRY
  (\(l2:num). UNCURRY (\(dest:num+num). UNCURRY (\(p2:'a stack_prog). UNCURRY
  (\(k1:num) (k2:num). stack_Call (SOME (p1,lr,l1,l2)) dest (SOME
  (p2,k1,k2)))))))))) (UNCURRY (\(p1:'a stack_prog). UNCURRY (\(lr:num).
  UNCURRY (\(l1:num). UNCURRY (\(l2:num). UNCURRY (\(dest:num+num). UNCURRY
  (\(p2:'a stack_prog). UNCURRY (\(k1:num) (k2:num). T)))))))) (UNCURRY
  (\(p1:'a stack_prog). UNCURRY (\(lr:num). UNCURRY (\(l1:num). UNCURRY
  (\(l2:num). UNCURRY (\(dest:num+num). UNCURRY (\(p2:'a stack_prog). UNCURRY
  (\(k1:num) (k2:num). stack_Call (SOME (stack_rawcall_comp i p1,lr,l1,l2))
  dest (SOME (stack_rawcall_comp i p2,k1,k2)))))))))); PMATCH_ROW (\(_0':'a
  stack_prog). _0') (\(_0':'a stack_prog). T) (\(_0':'a stack_prog). p)]`,
  CHEAT_TAC);;

let comp_top_def = new_definition
  `comp_top i (p:'a stack_prog) =
     match p with stack_Seq p1 p2 -> stack_Seq (stack_rawcall_comp i p1)
       (stack_rawcall_comp i p2) | _ -> stack_rawcall_comp i p`;;

let comp_top_pmatch = prove
 (`comp_top i (p:'a stack_prog) =
     match p with stack_Seq p1 p2 -> stack_Seq (stack_rawcall_comp i p1)
       (stack_rawcall_comp i p2) | _ -> stack_rawcall_comp i p`,
  CHEAT_TAC);;

let stack_rawcall_compile_def = new_definition
  `stack_rawcall_compile prog =
     let i = collect_info prog LN in
       MAP (\(n,(b:'a stack_prog)). (n,comp_top i b)) prog`;;

(* and the interface *)
let _ = unhide_overloads ();;
