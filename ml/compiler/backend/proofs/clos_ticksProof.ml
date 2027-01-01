(* ======================================================== *)
(*  clos_ticksProof: ported from HOL4's
    compiler/backend/proofs/clos_ticksProofScript.sml
    A proof theory about clos_ticks.ml, with 7 definitions and 46
    theorems.  Needed by clos_knownProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for clos_ticks
*)

needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_ticks.ml";;
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/closProps.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "misc/misc.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "clos_ticksProof"
  ["backendProps"; "closLang"; "closProps"; "closSem"; "clos_ticks"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;

(* HOL4 clos_ticksProofScript.sml:10-11: ML code, not ported *)

(* HOL4 clos_ticksProofScript.sml:15: the overload remove_ticks, which the
   port expands *)

let remove_ticks_IMP_LENGTH = prove
 (`!(es:clos_exp list) xs. xs = clos_ticks_remove_ticks es ==> LENGTH es =
  LENGTH xs`,
  CHEAT_TAC);;

(* remove_ticks_SING *)
let clos_ticksProof_remove_ticks_SING = prove
 (`!e. ?e'. clos_ticks_remove_ticks [e] = [e']`,
  CHEAT_TAC);;

let HD_remove_ticks_SING = prove
 (`!x. [HD (clos_ticks_remove_ticks [x])] = clos_ticks_remove_ticks [x] /\
       LENGTH (clos_ticks_remove_ticks [x]) = 1`,
  CHEAT_TAC);;
add_simp HD_remove_ticks_SING;;

(* code relation *)

let clos_ticksProof_code_rel_def = new_definition
  `clos_ticksProof_code_rel e1 e2 <=>
     e2 = clos_ticks_remove_ticks e1`;;

(* code_rel_IMP_LENGTH *)
let clos_ticksProof_code_rel_IMP_LENGTH = prove
 (`!xs ys. clos_ticksProof_code_rel xs ys ==> LENGTH xs = LENGTH ys`,
  CHEAT_TAC);;

(* remove_ticks_CONS *)
let clos_ticksProof_remove_ticks_CONS = prove
 (`!es e. clos_ticks_remove_ticks (CONS e es) = CONS (HD
  (clos_ticks_remove_ticks [e])) (clos_ticks_remove_ticks es)`,
  CHEAT_TAC);;

(* code_rel_CONS_CONS *)
let clos_ticksProof_code_rel_CONS_CONS = prove
 (`!x1 x2 xs y1 y2 ys. clos_ticksProof_code_rel (CONS x1 (CONS x2 xs)) (CONS y1
  (CONS y2 ys)) <=>
                        clos_ticksProof_code_rel [x1] [y1]
                          /\ clos_ticksProof_code_rel (CONS x2 xs) (CONS y2
                          ys)`,
  CHEAT_TAC);;

(* value relation *)

let clos_ticksProof_f_rel_def = new_definition
  `clos_ticksProof_f_rel (a1,e1) (a2,e2) <=>
      a1 = a2 /\ clos_ticksProof_code_rel [e1] [e2]`;;

let clos_ticksProof_v_rel = cake_inductive
  `(!i. clos_ticksProof_v_rel (closSem_Number i) (closSem_Number i)) /\
   (!w. clos_ticksProof_v_rel (closSem_Word64 w) (closSem_Word64 w)) /\
   (!w. clos_ticksProof_v_rel (closSem_ByteVector w) (closSem_ByteVector w))
     /\
   (!n b. clos_ticksProof_v_rel (closSem_RefPtr b n) (closSem_RefPtr b n))
     /\
   (!tag xs ys.
      ALL2 clos_ticksProof_v_rel xs ys ==>
        clos_ticksProof_v_rel (closSem_Block tag xs) (closSem_Block tag ys))
          /\
   (!loc args1 args2 env1 env2 num_args e1 e2.
      ALL2 clos_ticksProof_v_rel env1 env2 /\
      ALL2 clos_ticksProof_v_rel args1 args2 /\
      clos_ticksProof_code_rel [e1] [e2] ==>
        clos_ticksProof_v_rel (closSem_Closure loc args1 env1 num_args e1)
          (closSem_Closure loc args2 env2 num_args e2)) /\
   (!loc args1 args2 env1 env2 k.
      ALL2 clos_ticksProof_v_rel env1 env2 /\
      ALL2 clos_ticksProof_v_rel args1 args2 /\
      ALL2 clos_ticksProof_f_rel funs1 funs2 ==>
        clos_ticksProof_v_rel (closSem_Recclosure loc args1 env1 funs1 k)
          (closSem_Recclosure loc args2 env2 funs2 k))`;;

(* HOL4 clos_ticksProofScript.sml:93-105: HOL4 computes this statement *)
(* v_rel_simps *)
let clos_ticksProof_v_rel_simps = prove
 (`(clos_ticksProof_v_rel (x:closSem_v) (closSem_Number (n1:int)) <=> x =
  closSem_Number n1) /\ (clos_ticksProof_v_rel x (closSem_Block (n:num)
  (p3:closSem_v list)) <=> (?(xs:closSem_v list). x = closSem_Block n xs
  /\ ALL2 clos_ticksProof_v_rel xs p3)) /\ (clos_ticksProof_v_rel x
  (closSem_Word64 (p2:64 word)) <=> x = closSem_Word64 p2)
  /\ (clos_ticksProof_v_rel x (closSem_ByteVector (p1:(8 word) list)) <=> x =
  closSem_ByteVector p1) /\ (clos_ticksProof_v_rel x (closSem_RefPtr (b:bool)
  (p:num)) <=> x = closSem_RefPtr b p) /\ (clos_ticksProof_v_rel x
  (closSem_Closure (x1:num option) (x2:closSem_v list) (x3:closSem_v list)
  (x4:num) (x5:clos_exp)) <=> (?(args1:closSem_v list) (env1:closSem_v list)
  (e1:clos_exp). x = closSem_Closure x1 args1 env1 x4 e1 /\ ALL2
  clos_ticksProof_v_rel env1 x3 /\ ALL2 clos_ticksProof_v_rel args1 x2
  /\ clos_ticksProof_code_rel [e1] [x5])) /\ (clos_ticksProof_v_rel x
  (closSem_Recclosure (y1:num option) (y2:closSem_v list) (y3:closSem_v list)
  (y4:(num#clos_exp) list) (y5:num)) <=> (?(funs1:(num#clos_exp) list)
  (args1:closSem_v list) (env1:closSem_v list). x = closSem_Recclosure y1
  args1 env1 funs1 y5 /\ ALL2 clos_ticksProof_v_rel env1 y3 /\ ALL2
  clos_ticksProof_v_rel args1 y2 /\ ALL2 clos_ticksProof_f_rel funs1 y4))
  /\ (clos_ticksProof_v_rel x (closSem_Boolv b) <=> x = closSem_Boolv b)
  /\ (clos_ticksProof_v_rel x closSem_Unit <=> x = closSem_Unit)`,
  CHEAT_TAC);;
add_simp clos_ticksProof_v_rel_simps;;

(* state relation *)

let clos_ticksProof_ref_rel = cake_inductive
  `(!bs. clos_ticksProof_ref_rel (closSem_ByteArray bs) (closSem_ByteArray bs))
  /\
   (!xs ys.
     ALL2 clos_ticksProof_v_rel xs ys ==>
     clos_ticksProof_ref_rel (closSem_ValueArray xs) (closSem_ValueArray
       ys)) /\
   (!m v w.
     clos_ticksProof_v_rel v w ==>
     clos_ticksProof_ref_rel (closSem_Thunk m v) (closSem_Thunk m w))`;;

let clos_ticksProof_FMAP_REL_def = new_definition
  `clos_ticksProof_FMAP_REL r f1 f2 <=>
     FDOM f1 = FDOM f2 /\
     (!k v. FLOOKUP f1 k = SOME v ==>
           (?v2. FLOOKUP f2 k = SOME v2 /\ r v v2))`;;

let clos_ticksProof_state_rel_def = new_definition
  `clos_ticksProof_state_rel (s:('c,'ffi)closSem_state)
  (t:('c,'ffi)closSem_state) <=>
     (!n. SND (SND (closSem_state_compile_oracle s n)) = [])
       /\ closSem_state_code
     s = FEMPTY /\ closSem_state_code t = FEMPTY /\ closSem_state_max_app
     t = closSem_state_max_app s /\ 1 <= closSem_state_max_app s
       /\ closSem_state_clock
     t = closSem_state_clock s /\ closSem_state_ffi
     t = closSem_state_ffi s /\
     ALL2 (OPTREL clos_ticksProof_v_rel) (closSem_state_globals s)
       (closSem_state_globals t) /\
     clos_ticksProof_FMAP_REL clos_ticksProof_ref_rel (closSem_state_refs s)
       (closSem_state_refs t) /\ closSem_state_compile
     s = pure_cc clos_ticks_compile_inc (closSem_state_compile t)
       /\ closSem_state_compile_oracle
     t = pure_co clos_ticks_compile_inc o closSem_state_compile_oracle s`;;

(* eval remove ticks *)

let clos_ticksProof_mk_Ticks_def,clos_ticksProof_mk_Ticks_ind = define_rec
  `(clos_ticksProof_mk_Ticks [] (e:clos_exp) = e) /\
   (clos_ticksProof_mk_Ticks (CONS t tr) (e:clos_exp) = clos_Tick t
    (clos_ticksProof_mk_Ticks tr e))`;;

let remove_ticks_Tick = prove
 (`!x t e. ~([clos_Tick t e] = clos_ticks_remove_ticks [x])`,
  CHEAT_TAC);;

let remove_ticks_Var_IMP_mk_Ticks = prove
 (`(!x tr n. [clos_Var tr n] = clos_ticks_remove_ticks [x] ==> (?ts. x =
  clos_ticksProof_mk_Ticks ts (clos_Var tr n)))`,
  CHEAT_TAC);;

let remove_ticks_If_IMP_mk_Ticks = prove
 (`!x tr e1' e2' e3'.
      [clos_If tr e1' e2' e3'] = clos_ticks_remove_ticks [x] ==>
        (?ts e1 e2 e3. x = clos_ticksProof_mk_Ticks ts (clos_If tr e1 e2 e3)
          /\
                      e1' = HD (clos_ticks_remove_ticks [e1]) /\
                      e2' = HD (clos_ticks_remove_ticks [e2]) /\
                      e3' = HD (clos_ticks_remove_ticks [e3]))`,
  CHEAT_TAC);;

let remove_ticks_Let_IMP_mk_Ticks = prove
 (`!x t l e. [clos_Let t l e] = clos_ticks_remove_ticks [x] ==>
              (?ts l' e'. x = clos_ticksProof_mk_Ticks ts (clos_Let t l' e')
                /\
               l = clos_ticks_remove_ticks l' /\
               [e] = clos_ticks_remove_ticks [e'])`,
  CHEAT_TAC);;

let remove_ticks_Raise_IMP_mk_Ticks = prove
 (`!x t e. [clos_Raise t e] = clos_ticks_remove_ticks [x] ==>
            (?ts e'. x = clos_ticksProof_mk_Ticks ts (clos_Raise t e')
              /\ [e] = clos_ticks_remove_ticks [e'])`,
  CHEAT_TAC);;

let remove_ticks_Handle_IMP_mk_Ticks = prove
 (`!x t e1' e2'. [clos_Handle t e1' e2'] = clos_ticks_remove_ticks [x] ==>
                  (?ts e1 e2. x = clos_ticksProof_mk_Ticks ts (clos_Handle t
                    e1 e2) /\
                   [e1'] = clos_ticks_remove_ticks [e1] /\ [e2'] =
                     clos_ticks_remove_ticks [e2])`,
  CHEAT_TAC);;

let remove_ticks_Op_IMP_mk_Ticks = prove
 (`!x tr op es'. [clos_Op tr op es'] = clos_ticks_remove_ticks [x] ==>
      (?ts es. x = clos_ticksProof_mk_Ticks ts (clos_Op tr op es) /\ es' =
        clos_ticks_remove_ticks es)`,
  CHEAT_TAC);;

let remove_ticks_Fn_IMP_mk_Ticks = prove
 (`!x tr loc vsopt num_args e'.
      [clos_Fn tr loc vsopt num_args e'] = clos_ticks_remove_ticks [x] ==>
        (?ts e. x = clos_ticksProof_mk_Ticks ts (clos_Fn tr loc vsopt
          num_args e) /\ [e'] = clos_ticks_remove_ticks [e])`,
  CHEAT_TAC);;

let remove_ticks_Letrec_IMP_mk_Ticks = prove
 (`!x tr loc vsopt fns' e'.
      [clos_Letrec tr loc vsopt fns' e'] = clos_ticks_remove_ticks [x] ==>
        (?ts fns e. x = clos_ticksProof_mk_Ticks ts (clos_Letrec tr loc
          vsopt fns e) /\
                   e' = HD (clos_ticks_remove_ticks [e]) /\
                   fns' = MAP (\(num_args,x). (num_args,HD
                     (clos_ticks_remove_ticks [x]))) fns)`,
  CHEAT_TAC);;

let remove_ticks_App_IMP_mk_Ticks = prove
 (`!x tr loc_opt e1' es'.
      [clos_App tr loc_opt e1' es'] = clos_ticks_remove_ticks [x] ==>
        (?ts e1 es. x = clos_ticksProof_mk_Ticks ts (clos_App tr loc_opt e1
          es) /\
                   e1' = HD (clos_ticks_remove_ticks [e1]) /\
                   es' = clos_ticks_remove_ticks es)`,
  CHEAT_TAC);;

let remove_ticks_Call_IMP_mk_Ticks = prove
 (`!x tr ticks' dest es'. [clos_Call tr ticks' dest es'] =
  clos_ticks_remove_ticks [x] ==>
      ticks' = 0 /\
      (?ts ticks es. x = clos_ticksProof_mk_Ticks ts (clos_Call tr ticks
        dest es) /\
                    es' = clos_ticks_remove_ticks es)`,
  CHEAT_TAC);;

let remove_ticks_mk_Ticks = prove
 (`!tr e. clos_ticks_remove_ticks [clos_ticksProof_mk_Ticks tr e] =
  clos_ticks_remove_ticks [e]`,
  CHEAT_TAC);;

let evaluate_mk_Ticks = prove
 (`!tr e env s1.
      closSem_evaluate ([clos_ticksProof_mk_Ticks tr e],env,s1) =
        if closSem_state_clock s1 < LENGTH tr then (Rerr (Rabort
          Rtimeout_error),closSem_state_clock_fupd (K 0) s1)
                              else closSem_evaluate
                                ([e],env,closSem_dec_clock (LENGTH tr) s1)`,
  CHEAT_TAC);;

let simple_val_rel = prove
 (`closProps_simple_val_rel clos_ticksProof_v_rel`,
  CHEAT_TAC);;

(* simple_state_rel *)
let clos_ticksProof_simple_state_rel = prove
 (`closProps_simple_state_rel clos_ticksProof_v_rel clos_ticksProof_state_rel`,
  CHEAT_TAC);;

(* do_app_lemma[local] *)
let clos_ticksProof_do_app_lemma = prove
 (`clos_ticksProof_state_rel s t /\ ALL2 clos_ticksProof_v_rel xs ys ==>
   (match closSem_do_app opp ys t with Rerr err2 -> (?err1. closSem_do_app
     opp xs s = Rerr err1 /\
                           exc_rel clos_ticksProof_v_rel err1 err2)
     | Rval (y,t1) -> (?x s1. clos_ticksProof_v_rel x y
       /\ clos_ticksProof_state_rel s1 t1 /\
                              closSem_do_app opp xs s = Rval (x,s1)))`,
  CHEAT_TAC);;

(* do_install_lemma[local] *)
let clos_ticksProof_do_install_lemma = prove
 (`clos_ticksProof_state_rel s t /\ ALL2 clos_ticksProof_v_rel xs ys ==>
   (match closSem_do_install xs s with (Rerr err1,s1) -> (?err2 t1.
     closSem_do_install ys t = (Rerr err2,t1) /\
                           exc_rel clos_ticksProof_v_rel err1 err2
                             /\ clos_ticksProof_state_rel s1 t1)
     | (Rval exps1,s1) -> (?exps2 t1. clos_ticksProof_state_rel s1 t1
       /\ (~(exps1 = [])) /\
                              clos_ticksProof_code_rel exps1 exps2 /\
                              closSem_do_install ys t = (Rval exps2,t1)))`,
  CHEAT_TAC);;

(* lookup_vars_lemma *)
let clos_ticksProof_lookup_vars_lemma = prove
 (`!vs env1 env2. ALL2 clos_ticksProof_v_rel env1 env2 ==>
    (match lookup_vars vs env2 with NONE -> lookup_vars vs env1 = NONE
      | SOME l2 -> (?l1. ALL2 clos_ticksProof_v_rel l1 l2 /\ lookup_vars
        vs env1 = SOME l1))`,
  CHEAT_TAC);;

let state_rel_IMP_max_app_EQ = prove
 (`!s t. clos_ticksProof_state_rel s t ==> closSem_state_max_app s =
  closSem_state_max_app t`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_IMP_code_FEMPTY = prove
 (`!s t. clos_ticksProof_state_rel s t ==> closSem_state_code s = FEMPTY
  /\ closSem_state_code t = FEMPTY`,
  CHEAT_TAC);;

(* state_rel_clock *)
let clos_ticksProof_state_rel_clock = prove
 (`!s t k. clos_ticksProof_state_rel (closSem_state_clock_fupd (K k) s)
  (closSem_state_clock_fupd (K k) t) <=> clos_ticksProof_state_rel s
  (closSem_state_clock_fupd (K (closSem_state_clock s)) t)`,
  CHEAT_TAC);;


(* dest_closure_SOME_IMP *)
let clos_ticksProof_dest_closure_SOME_IMP = prove
 (`dest_closure max_app loc_opt f2 xs = SOME x ==>
    (?loc arg_env clo_env num_args e. f2 = closSem_Closure loc arg_env
      clo_env num_args e) \/
    (?loc arg_env clo_env fns i. f2 = closSem_Recclosure loc arg_env
      clo_env fns i)`,
  CHEAT_TAC);;

(* v_rel_IMP_v_to_bytes[local] *)
let clos_ticksProof_v_rel_IMP_v_to_bytes = prove
 (`clos_ticksProof_v_rel x y ==> closSem_v_to_bytes y = closSem_v_to_bytes x`,
  CHEAT_TAC);;

(* v_rel_IMP_v_to_words[local] *)
let clos_ticksProof_v_rel_IMP_v_to_words = prove
 (`clos_ticksProof_v_rel x y ==> closSem_v_to_words y = closSem_v_to_words x`,
  CHEAT_TAC);;

(* state_rel_opt_rel_refs[local] *)
let clos_ticksProof_state_rel_opt_rel_refs = prove
 (`(clos_ticksProof_state_rel s1 s2 /\ FLOOKUP (closSem_state_refs s1) n = r1
  ==>
      (?r2. FLOOKUP (closSem_state_refs s2) n = r2 /\ OPTREL
        clos_ticksProof_ref_rel r1 r2)) /\
   (clos_ticksProof_state_rel s1 s2 /\ FLOOKUP (closSem_state_refs s2) n =
     r2 ==>
      (?r1. FLOOKUP (closSem_state_refs s1) n = r1 /\ OPTREL
        clos_ticksProof_ref_rel r1 r2))`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_clock_eqs = prove
 (`clos_ticksProof_state_rel s t ==> closSem_state_clock s =
  closSem_state_clock t`,
  CHEAT_TAC);;

(* state_rel_dec_clock[local] *)
let clos_ticksProof_state_rel_dec_clock = prove
 (`clos_ticksProof_state_rel s1 s2 ==> clos_ticksProof_state_rel
  (closSem_dec_clock 1 s1) (closSem_dec_clock 1 s2)`,
  CHEAT_TAC);;

(* rel_update_thunk[local] *)
let clos_ticksProof_rel_update_thunk = prove
 (`clos_ticksProof_state_rel s1 s2 /\
   ALL2 clos_ticksProof_v_rel vs ys ==>
     (closSem_update_thunk [closSem_RefPtr v ptr] (closSem_state_refs s2) ys
       = NONE ==>
        closSem_update_thunk [closSem_RefPtr v ptr] (closSem_state_refs s1)
          vs = NONE) /\
     (closSem_update_thunk [closSem_RefPtr v ptr] (closSem_state_refs s2) ys
       = SOME refs2 ==>
        (?refs1. closSem_update_thunk [closSem_RefPtr v ptr]
          (closSem_state_refs s1) vs = SOME refs1 /\
                clos_ticksProof_state_rel (closSem_state_refs_fupd (K
                  refs1) s1) (closSem_state_refs_fupd (K refs2) s2)))`,
  CHEAT_TAC);;

(* evaluate_remove_ticks *)
let clos_ticksProof_evaluate_remove_ticks = prove
 (`(!ys env2 (t1:('c,'ffi)closSem_state) res2 t2 env1 s1 xs.
     (closSem_evaluate (ys,env2,t1) = (res2,t2)) /\
     ALL2 clos_ticksProof_v_rel env1 env2 /\
     clos_ticksProof_state_rel s1 t1 /\ clos_ticksProof_code_rel xs ys ==>
     (?ck res1 s2.
        (closSem_evaluate (xs,env1,closSem_state_clock_fupd (K
          (closSem_state_clock s1 + ck)) s1) = (res1,s2)) /\
        semanticPrimitivesProps_result_rel (ALL2 clos_ticksProof_v_rel)
          clos_ticksProof_v_rel res1 res2 /\
        clos_ticksProof_state_rel s2 t2)) /\
   (!loc_opt f2 args2 (t1:('c,'ffi)closSem_state) res2 t2 f1 args1 s1.
     (evaluate_app loc_opt f2 args2 t1 = (res2,t2)) /\
     clos_ticksProof_v_rel f1 f2 /\ ALL2 clos_ticksProof_v_rel args1 args2
       /\
     clos_ticksProof_state_rel s1 t1 ==>
     (?ck res1 s2.
       (evaluate_app loc_opt f1 args1 (closSem_state_clock_fupd (K
         (closSem_state_clock s1 + ck)) s1) = (res1,s2)) /\
       semanticPrimitivesProps_result_rel (ALL2 clos_ticksProof_v_rel)
         clos_ticksProof_v_rel res1 res2 /\
       clos_ticksProof_state_rel s2 t2))`,
  CHEAT_TAC);;

let remove_ticks_correct = prove
 (`(!xs env2 (t1:('c,'ffi)closSem_state) res2 t2 env1 s1.
     (closSem_evaluate (clos_ticks_remove_ticks xs,env2,t1) = (res2,t2)) /\
     ALL2 clos_ticksProof_v_rel env1 env2 /\ clos_ticksProof_state_rel s1 t1
       ==>
     (?ck res1 s2.
        (closSem_evaluate (xs,env1,closSem_state_clock_fupd (K
          (closSem_state_clock s1 + ck)) s1) = (res1,s2)) /\
        semanticPrimitivesProps_result_rel (ALL2 clos_ticksProof_v_rel)
          clos_ticksProof_v_rel res1 res2 /\
        clos_ticksProof_state_rel s2 t2))`,
  CHEAT_TAC);;

(* preservation of observable semantics *)

(* semantics_remove_ticks *)
(* the names of record fields that this statement uses for
   variables of its own are read as variables *)
let clos_ticksProof_semantics_remove_ticks = prove
 (cake_as_vars (fun () ->
    `~(closSem_semantics (ffi:'ffi ffi_state) max_app FEMPTY
          co (pure_cc clos_ticks_compile_inc cc) xs = ffi_Fail) ==>
        (!n. SND (SND (co n)) = []) /\ 1 <= max_app ==>
        closSem_semantics (ffi:'ffi ffi_state) max_app FEMPTY
          co (pure_cc clos_ticks_compile_inc cc) xs =
        closSem_semantics (ffi:'ffi ffi_state) max_app FEMPTY
          (pure_co clos_ticks_compile_inc o co) cc
          (clos_ticks_remove_ticks xs)`),
  CHEAT_TAC);;

(* syntactic properties *)

let code_locs_remove_ticks = prove
 (`!xs. code_locs (clos_ticks_remove_ticks xs) = code_locs xs`,
  CHEAT_TAC);;

let remove_ticks_every_Fn_SOME = prove
 (`!ls. every_Fn_SOME (clos_ticks_remove_ticks ls) <=> every_Fn_SOME ls`,
  CHEAT_TAC);;
add_simp remove_ticks_every_Fn_SOME;;

let remove_ticks_every_Fn_vs_NONE = prove
 (`!ls. every_Fn_vs_NONE (clos_ticks_remove_ticks ls) <=> every_Fn_vs_NONE ls`,
  CHEAT_TAC);;
add_simp remove_ticks_every_Fn_vs_NONE;;

let EVERY_remove_ticks_sing = prove
 (`ALL f (clos_ticks_remove_ticks [x]) = f (HD (clos_ticks_remove_ticks [x]))`,
  CHEAT_TAC);;

let remove_ticks_obeys_max_app = prove
 (`!xs. ALL (obeys_max_app m) xs ==> ALL (obeys_max_app m)
  (clos_ticks_remove_ticks xs)`,
  CHEAT_TAC);;

let remove_ticks_no_Labels = prove
 (`!xs. ALL no_Labels xs ==> ALL no_Labels (clos_ticks_remove_ticks xs)`,
  CHEAT_TAC);;

let remove_ticks_app_call_dests = prove
 (`!es. app_call_dests x (clos_ticks_remove_ticks es) = app_call_dests x es`,
  CHEAT_TAC);;
add_simp remove_ticks_app_call_dests;;

(* remove_ticks_code_labels *)
let clos_ticksProof_remove_ticks_code_labels = prove
 (`!es. MAP closProps_get_code_labels (clos_ticks_remove_ticks es) = MAP
  closProps_get_code_labels es`,
  CHEAT_TAC);;
add_simp clos_ticksProof_remove_ticks_code_labels;;

(* and the interface *)
let _ = unhide_overloads ();;
