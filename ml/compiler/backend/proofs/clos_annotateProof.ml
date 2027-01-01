(* ======================================================== *)
(*  clos_annotateProof: ported from HOL4's
    compiler/backend/proofs/clos_annotateProofScript.sml
    A proof theory about clos_annotate.ml, with 4 definitions and 67
    theorems.  Needed by clos_to_bvlProof.ml.  *)
(* ======================================================== *)

(*
  Correctness proof for clos_annotate
*)

needs "basis/pure/mlstring.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_annotate.ml";;
needs "compiler/backend/db_vars.ml";;
needs "compiler/backend/semantics/backendProps.ml";;
needs "compiler/backend/semantics/closProps.ml";;
needs "compiler/backend/semantics/closSem.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "clos_annotateProof"
  ["backendProps"; "closProps"; "closSem"; "clos_annotate"; "db_vars"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["code","ag32Bootstrap_code";
   "code","arm8Bootstrap_code";
   "code","x64Bootstrap_code";
   "code","x64_32Bootstrap_code"];;


(* HOL4 clos_annotateProofScript.sml:11-12: an overload that the source
   brings to the front: do_app, written out as closSem_do_app *)
(* HOL4 clos_annotateProofScript.sml:11-12: an overload that the source
   brings to the front: compile, written out as clos_annotate_compile *)

(* HOL4 clos_annotateProofScript.sml:14-15: ML code, not ported *)

(* alternative definition of free_vars (fv) function *)

let alt_fv_def = new_definition
  `alt_fv n xs = has_var n (SND (alt_free xs))`;;

let alt_free_thm = prove
 (`!xs.
     let (ys,l) = alt_free xs in
       !n. (alt_fv n xs = has_var n l)`,
  CHEAT_TAC);;

let alt_fv = prove
 (`(!n. alt_fv n [] <=> F) /\
    (!y xs x n. alt_fv n (CONS x (CONS y xs)) <=> alt_fv n [x] \/ alt_fv n
      (CONS y xs)) /\
    (!v0 v n. alt_fv n [clos_Var v0 v] <=> n = v) /\
    (!x3 x2 x1 v1 n.
      alt_fv n [clos_If v1 x1 x2 x3] <=> alt_fv n [x1] \/ alt_fv n [x2] \/
        alt_fv n [x3]) /\
    (!xs x2 v2 n.
      alt_fv n [clos_Let v2 xs x2] <=>
        (if no_overlap (LENGTH xs) (SND (alt_free [x2])) /\ ALL pure xs then
          alt_fv (n + LENGTH xs) [x2]
        else alt_fv n xs \/ alt_fv (n + LENGTH xs) [x2])) /\
    (!x1 v3 n. alt_fv n [clos_Raise v3 x1] <=> alt_fv n [x1]) /\
    (!x1 v4 n. alt_fv n [clos_Tick v4 x1] <=> alt_fv n [x1]) /\
    (!xs v5 op n. alt_fv n [clos_Op v5 op xs] <=> alt_fv n xs) /\
    (!x2 x1 v6 n loc_opt.
       alt_fv n [clos_App v6 loc_opt x1 x2] <=> alt_fv n [x1] \/ alt_fv n
         x2) /\
    (!x1 vs v7 num_args n loc.
       alt_fv n [clos_Fn v7 loc vs num_args x1] <=> alt_fv (n + num_args)
         [x1]) /\
    (!x1 vs v8 n loc fns.
       alt_fv n [clos_Letrec v8 loc vs fns x1] <=>
         // if clos_annotate$no_overlap (LENGTH fns) (SND (alt_free [x1])) then
         // alt_fv (n + LENGTH fns) [x1]
         // else
         EX (\(num_args,x). alt_fv (n + num_args + LENGTH fns) [x]) fns \/
         alt_fv (n + LENGTH fns) [x1]) /\
    (!x2 x1 v9 n. alt_fv n [clos_Handle v9 x1 x2] <=> alt_fv n [x1] \/
      alt_fv (n + 1) [x2]) /\
    (!xs v10 ticks n dest. alt_fv n [clos_Call v10 ticks dest xs] <=>
      alt_fv n xs)`,
  CHEAT_TAC);;

let alt_fv_nil = prove
 (`alt_fv v [] <=> F`,
  CHEAT_TAC);;
add_simp alt_fv_nil;;

let alt_fv1_def = new_definition
  `alt_fv1 v e = alt_fv v [e]`;;

let alt_fv1_intro = GSYM alt_fv1_def;;
add_simp alt_fv1_intro;;
(* HOL4 clos_annotateProofScript.sml:83-84: HOL4 computes this statement *)
let alt_fv1_thm = prove
 (`(!(y:clos_exp) (xs:clos_exp list) (x:clos_exp) (n:num). alt_fv n (CONS x
  (CONS y xs)) <=> alt_fv1 n x \/ alt_fv n (CONS y xs)) /\ (!(v0:tra) (v:num)
  (n:num). alt_fv1 n (clos_Var v0 v) <=> n = v) /\ (!(x3:clos_exp)
  (x2:clos_exp) (x1:clos_exp) (v1:tra) (n:num). alt_fv1 n (clos_If v1 x1 x2
  x3) <=> alt_fv1 n x1 \/ alt_fv1 n x2 \/ alt_fv1 n x3) /\ (!(xs:clos_exp
  list) (x2:clos_exp) (v2:tra) (n:num). alt_fv1 n (clos_Let v2 xs x2) <=> (if
  no_overlap (LENGTH xs) (SND (alt_free [x2])) /\ ALL pure xs then alt_fv1 (n
  + LENGTH xs) x2 else alt_fv n xs \/ alt_fv1 (n + LENGTH xs) x2))
  /\ (!(x1:clos_exp) (v3:tra) (n:num). alt_fv1 n (clos_Raise v3 x1) <=>
  alt_fv1 n x1) /\ (!(x1:clos_exp) (v4:tra) (n:num). alt_fv1 n (clos_Tick v4
  x1) <=> alt_fv1 n x1) /\ (!(xs:clos_exp list) (v5:tra) (op:clos_op)
  (n:num). alt_fv1 n (clos_Op v5 op xs) <=> alt_fv n xs) /\ (!(x21:clos_exp
  list) (x1:clos_exp) (v6:tra) (n:num) (loc_opt:num option). alt_fv1 n
  (clos_App v6 loc_opt x1 x21) <=> alt_fv1 n x1 \/ alt_fv n x21)
  /\ (!(x1:clos_exp) (vs:(num list) option) (v7:mlstring) (num_args:num)
  (n:num) (loc:num option). alt_fv1 n (clos_Fn v7 loc vs num_args x1) <=>
  alt_fv1 (n + num_args) x1) /\ (!(x1:clos_exp) (vs:(num list) option)
  (v8:mlstring list) (n:num) (loc:num option) (fns:(num#clos_exp) list).
  alt_fv1 n (clos_Letrec v8 loc vs fns x1) <=> EX
  (\((num_args:num),(x:clos_exp)). alt_fv1 (n + num_args + LENGTH fns) x) fns
  \/ alt_fv1 (n + LENGTH fns) x1) /\ (!(x2:clos_exp) (x1:clos_exp) (v9:tra)
  (n:num). alt_fv1 n (clos_Handle v9 x1 x2) <=> alt_fv1 n x1 \/ alt_fv1 (n +
  1) x2) /\ (!(xs:clos_exp list) (v10:tra) (ticks:num) (n:num) (dest:num).
  alt_fv1 n (clos_Call v10 ticks dest xs) <=> alt_fv n xs)`,
  CHEAT_TAC);;

let alt_fv_cons = prove
 (`alt_fv v (CONS x xs) <=> alt_fv1 v x \/ alt_fv v xs`,
  CHEAT_TAC);;
add_simp alt_fv_cons;;

let alt_fv_REPLICATE = prove
 (`alt_fv n (REPLICATE m e) <=> 0 < m /\ alt_fv1 n e`,
  CHEAT_TAC);;
add_simp alt_fv_REPLICATE;;

(* value relation *)

(* HOL4 clos_annotateProofScript.sml:101: the overload alt_fv_set, which the
   port expands *)

let clos_annotateProof_v_rel = cake_inductive
  `(clos_annotateProof_v_rel (closSem_Number j) (closSem_Number j)) /\
   (clos_annotateProof_v_rel (closSem_Word64 w) (closSem_Word64 w)) /\
   (ALL2 clos_annotateProof_v_rel (xs:closSem_v list) (ys:closSem_v list)
     ==>
    clos_annotateProof_v_rel (closSem_Block t xs) (closSem_Block t ys)) /\
   (clos_annotateProof_v_rel (closSem_ByteVector ws) (closSem_ByteVector
     ws)) /\
   (clos_annotateProof_v_rel (closSem_RefPtr b r1) (closSem_RefPtr b r1)) /\
   ((clos_annotate_shift (FST (alt_free [c])) m num_args i = [c']) /\
    (!n. (\x y. alt_fv y x) [c] n /\ num_args <= n ==>
         clos_annotateProof_env_ok m 0 i env env' (n - num_args)) /\
    every_Fn_vs_NONE [c] /\
    (LENGTH env = m) /\ ALL2 clos_annotateProof_v_rel vals vals' ==>
    clos_annotateProof_v_rel (closSem_Closure p vals env num_args c)
      (closSem_Closure p vals' env' num_args c')) /\
   (ALL2 (\(num_args,c1) (num_args',c1').
      ?m i.
        (num_args' = num_args) /\
        (clos_annotate_shift (FST (alt_free [c1])) m (LENGTH cs + num_args)
          i = [c1']) /\
        (!n. (\x y. alt_fv y x) [c1] n /\ num_args + LENGTH cs <= n ==>
           clos_annotateProof_env_ok m 0 i env env' (n - (num_args + LENGTH
             cs))) /\
        every_Fn_vs_NONE [c1] /\
        (LENGTH env = m)) cs cs' /\
    ALL2 clos_annotateProof_v_rel vals vals' /\ index < LENGTH cs ==>
    clos_annotateProof_v_rel (closSem_Recclosure p vals env cs index)
      (closSem_Recclosure p vals' env' cs' index)) /\
   (l + m <= n ==>
    clos_annotateProof_env_ok m l i (env2:closSem_v list) (env2':closSem_v
      list) n) /\
   (n < l /\ clos_annotateProof_v_rel (EL n env2) (EL n env2') /\
    n < LENGTH env2 /\ n < LENGTH env2' ==>
    clos_annotateProof_env_ok m l i env2 env2' n) /\
   (l <= n /\ n < l + m /\
    n < l + m /\ (sptree_lookup (n - l) i = SOME v) /\
    n < LENGTH env2 /\
    l + v < LENGTH env2' /\
    clos_annotateProof_v_rel (EL n env2) (EL (l + v) env2') ==>
    clos_annotateProof_env_ok m l i env2 env2' n)`;;

(* HOL4 clos_annotateProofScript.sml:148-164: HOL4 computes this statement *)
let v_rel_simp = prove
 (`(clos_annotateProof_v_rel (closSem_Number (x6:int)) (y:closSem_v) <=> y =
  closSem_Number x6) /\ (clos_annotateProof_v_rel (closSem_Word64 (n1:64
  word)) y <=> y = closSem_Word64 n1) /\ (clos_annotateProof_v_rel
  (closSem_Block (n:num) (l:closSem_v list)) y <=> (?(ys:closSem_v list). y =
  closSem_Block n ys /\ ALL2 clos_annotateProof_v_rel l ys))
  /\ (clos_annotateProof_v_rel (closSem_ByteVector (ws:(8 word) list)) y <=>
  y = closSem_ByteVector ws) /\ (clos_annotateProof_v_rel (closSem_RefPtr
  (b:bool) (x:num)) y <=> y = closSem_RefPtr b x)
  /\ (clos_annotateProof_v_rel (closSem_Closure (n2:num option) l
  (v:closSem_v list) x (w:clos_exp)) y <=> (?(c':clos_exp) (env':closSem_v
  list) (i:num spt) (vals':closSem_v list). y = closSem_Closure n2 vals' env'
  x c' /\ clos_annotate_shift (FST (alt_free [w])) (LENGTH v) x i = [c']
  /\ (!(n:num). alt_fv1 n w /\ x <= n ==> clos_annotateProof_env_ok (LENGTH
  v) 0 i v env' (n - x)) /\ every_Fn_vs_NONE [w] /\ ALL2
  clos_annotateProof_v_rel l vals')) /\ (clos_annotateProof_v_rel
  (closSem_Recclosure (x1:num option) (x2:closSem_v list) (x3:closSem_v list)
  (x4:(num#clos_exp) list) (x5:num)) y <=> (?(cs':(num#clos_exp) list)
  (env':closSem_v list) (vals':closSem_v list). y = closSem_Recclosure x1
  vals' env' cs' x5 /\ ALL2 (\((num_args:num),(c1:clos_exp))
  ((num_args':num),(c1':clos_exp)). ?(i:num spt). num_args' = num_args
  /\ clos_annotate_shift (FST (alt_free [c1])) (LENGTH x3) (LENGTH x4 +
  num_args) i = [c1'] /\ (!(n:num). alt_fv1 n c1 /\ num_args + LENGTH x4 <= n
  ==> clos_annotateProof_env_ok (LENGTH x3) 0 i x3 env' (n - (num_args +
  LENGTH x4))) /\ every_Fn_vs_NONE [c1]) x4 cs' /\ ALL2
  clos_annotateProof_v_rel x2 vals' /\ x5 < LENGTH x4))
  /\ (clos_annotateProof_v_rel y (closSem_Number x6) <=> y = closSem_Number
  x6) /\ (clos_annotateProof_v_rel y (closSem_Block n l) <=> (?(xs:closSem_v
  list). y = closSem_Block n xs /\ ALL2 clos_annotateProof_v_rel xs l))
  /\ (clos_annotateProof_v_rel y (closSem_ByteVector ws) <=> y =
  closSem_ByteVector ws) /\ (clos_annotateProof_v_rel y (closSem_RefPtr b x)
  <=> y = closSem_RefPtr b x) /\ (clos_annotateProof_v_rel y (closSem_Closure
  n2 l v x w) <=> (?(c:clos_exp) (env:closSem_v list) (i:num spt)
  (vals:closSem_v list). y = closSem_Closure n2 vals env x c
  /\ clos_annotate_shift (FST (alt_free [c])) (LENGTH env) x i = [w]
  /\ (!(n:num). alt_fv1 n c /\ x <= n ==> clos_annotateProof_env_ok (LENGTH
  env) 0 i env v (n - x)) /\ every_Fn_vs_NONE [c] /\ ALL2
  clos_annotateProof_v_rel vals l)) /\ (clos_annotateProof_v_rel y
  (closSem_Word64 n1) <=> y = closSem_Word64 n1) /\ (clos_annotateProof_v_rel
  y (closSem_Recclosure x1 x2 x3 x4 x5) <=> (?(cs:(num#clos_exp) list)
  (env:closSem_v list) (vals:closSem_v list). y = closSem_Recclosure x1 vals
  env cs x5 /\ ALL2 (\((num_args:num),(c1:clos_exp))
  ((num_args':num),(c1':clos_exp)). ?(i:num spt). num_args' = num_args
  /\ clos_annotate_shift (FST (alt_free [c1])) (LENGTH env) (LENGTH cs +
  num_args) i = [c1'] /\ (!(n:num). alt_fv1 n c1 /\ num_args + LENGTH cs <= n
  ==> clos_annotateProof_env_ok (LENGTH env) 0 i env x3 (n - (num_args +
  LENGTH cs))) /\ every_Fn_vs_NONE [c1]) cs x4 /\ ALL2
  clos_annotateProof_v_rel vals x2 /\ x5 < LENGTH cs))`,
  CHEAT_TAC);;

(* v_rel_Boolv *)
let clos_annotateProof_v_rel_Boolv = prove
 (`(clos_annotateProof_v_rel x (closSem_Boolv b) <=> (x = closSem_Boolv b)) /\
    (clos_annotateProof_v_rel (closSem_Boolv b) x <=> (x = closSem_Boolv
      b))`,
  CHEAT_TAC);;
add_simp clos_annotateProof_v_rel_Boolv;;

let v_rel_Unit = prove
 (`(clos_annotateProof_v_rel x closSem_Unit <=> (x = closSem_Unit)) /\
    (clos_annotateProof_v_rel closSem_Unit x <=> (x = closSem_Unit))`,
  CHEAT_TAC);;
add_simp v_rel_Unit;;

(* HOL4 clos_annotateProofScript.sml:180: ML code, not ported *)

(* [local] *)
let env_ok_EXTEND = prove
 (`ALL2 clos_annotateProof_v_rel env1 env2 /\ (l1 = LENGTH env1) /\
     (l1 <= n ==> clos_annotateProof_env_ok m l i env1' env2' (n - l1)) ==>
     clos_annotateProof_env_ok m (l + l1) i (APPEND env1 env1') (APPEND
       env2 env2') n`,
  CHEAT_TAC);;

(* HOL4 clos_annotateProofScript.sml:211-213: ML code, not ported *)

(* HOL4 clos_annotateProofScript.sml:215-217: ML code, not ported *)

(* HOL4 clos_annotateProofScript.sml:219-222: ML code, not ported *)

(* HOL4 clos_annotateProofScript.sml:224-226: ML code, not ported *)

(* [local] *)
let env_ok_EXTEND_IGNORE = prove
 (`(LENGTH env2 = LENGTH env1) /\ LENGTH env1 <= n /\ l1 = LENGTH env1 /\
    clos_annotateProof_env_ok m l i env1' env2' (n - l1) ==>
    clos_annotateProof_env_ok m (l + l1) i (APPEND env1 env1') (APPEND
      env2 env2') n`,
  CHEAT_TAC);;

let clos_annotateProof_state_rel_def = new_definition
  `clos_annotateProof_state_rel (s:('c,'ffi)closSem_state)
  (t:('c,'ffi)closSem_state) <=>
     (closSem_state_clock s = closSem_state_clock t) /\
     (closSem_state_ffi s = closSem_state_ffi t) /\
     (closSem_state_max_app s = closSem_state_max_app t) /\
     (closSem_state_compile_oracle t = (I ## (clos_annotate_annotate 0) ##
       clos_annotate_compile) o closSem_state_compile_oracle s) /\
     (closSem_state_compile s = (\cfg (es,aux). closSem_state_compile t cfg
       (clos_annotate_annotate 0 es,clos_annotate_compile aux))) /\
     ALL2 (OPTREL clos_annotateProof_v_rel) (closSem_state_globals s)
       (closSem_state_globals t) /\
     (FDOM (closSem_state_refs s) = FDOM (closSem_state_refs t)) /\
     (!n r1.
       (FLOOKUP (closSem_state_refs s) n = SOME r1) ==>
       (?r2. (FLOOKUP (closSem_state_refs t) n = SOME r2)
         /\ closProps_ref_rel clos_annotateProof_v_rel r1 r2)) /\
     (FDOM (closSem_state_code s) = FDOM (closSem_state_code t)) /\
     (!name arity c.
       (FLOOKUP (closSem_state_code s) name = SOME (arity,c)) ==>
       (?c2.
         (clos_annotate_shift (FST (alt_free [c])) 0 arity LN = [c2]) /\
         (FLOOKUP (closSem_state_code t) name = SOME (arity,c2))))`;;

let state_rel_max_app = prove
 (`clos_annotateProof_state_rel s t ==> closSem_state_max_app s =
  closSem_state_max_app t`,
  CHEAT_TAC);;

(* some syntactic properties of the compiler *)

let MAP_FST_compile = prove
 (`MAP FST (clos_annotate_compile p) = MAP FST p`,
  CHEAT_TAC);;
add_simp MAP_FST_compile;;

let REVERSE_compile = prove
 (`REVERSE (clos_annotate_compile ls) = clos_annotate_compile (REVERSE ls)`,
  CHEAT_TAC);;

let ALOOKUP_compile = prove
 (`ALOOKUP (clos_annotate_compile ls) =
    OPTION_MAP (\(args,e). (args,HD (clos_annotate_annotate args [e]))) o
      (ALOOKUP ls)`,
  CHEAT_TAC);;

let compile_append = prove
 (`clos_annotate_compile (APPEND p1 p2) = APPEND (clos_annotate_compile p1)
  (clos_annotate_compile p2)`,
  CHEAT_TAC);;

(* semantic functions respect relation *)

(* list_to_v_v_rel *)
let clos_annotateProof_list_to_v_v_rel = prove
 (`!xs ys. ALL2 clos_annotateProof_v_rel xs ys ==> clos_annotateProof_v_rel
  (closSem_list_to_v xs) (closSem_list_to_v ys)`,
  CHEAT_TAC);;

(* [local] *)
let v_to_list = prove
 (`!h h'.
       clos_annotateProof_v_rel h h' ==>
       (closSem_v_to_list h = NONE /\
        closSem_v_to_list h' = NONE) \/
       (?x x'. (closSem_v_to_list h = SOME x) /\
              (closSem_v_to_list h' = SOME x') /\
              ALL2 clos_annotateProof_v_rel x x')`,
  CHEAT_TAC);;

(* do_app_lemma[local] *)
let clos_annotateProof_do_app_lemma = prove
 (`clos_annotateProof_state_rel s t /\ ALL2 clos_annotateProof_v_rel xs ys ==>
   (match closSem_do_app opp xs s with
     Rval (x,s1) ->
       (?y t1. clos_annotateProof_v_rel x y /\ clos_annotateProof_state_rel
         s1 t1 /\ closSem_do_app opp ys t = Rval (y,t1))
   | Rerr err1 ->
       (?err2. closSem_do_app opp ys t = Rerr err2 /\ exc_rel
         clos_annotateProof_v_rel err1 err2))`,
  CHEAT_TAC);;

(* [local] *)
let do_app_thm = prove
 (`clos_annotateProof_state_rel s1 t1 /\ ALL2 clos_annotateProof_v_rel xs ys /\
    (closSem_do_app op xs s1 = Rval (v,s2)) ==>
    (?w t2. (closSem_do_app op ys t1 = Rval (w,t2)) /\
           clos_annotateProof_v_rel v w /\ clos_annotateProof_state_rel s2
             t2)`,
  CHEAT_TAC);;

(* [local] *)
let v_rel_Number = prove
 (`(clos_annotateProof_v_rel x (closSem_Number i) <=> (x = (closSem_Number
  i:closSem_v))) /\
   (clos_annotateProof_v_rel (closSem_Number i) x <=> (x = closSem_Number
     i)) /\
   (clos_annotateProof_v_rel (closSem_ByteVector ws) x <=> (x =
     closSem_ByteVector ws)) /\
   (clos_annotateProof_v_rel x (closSem_Word64 w) <=> (x = closSem_Word64
     w)) /\
   (clos_annotateProof_v_rel (closSem_Word64 w) x <=> (x = closSem_Word64
     w))`,
  CHEAT_TAC);;

(* [local] *)
let do_app_err_thm = prove
 (`clos_annotateProof_state_rel s1 t1 /\ ALL2 clos_annotateProof_v_rel xs ys /\
    closSem_do_app op xs s1 = Rerr err /\ (~(err = Rabort Rtype_error)) ==>
      (?w. closSem_do_app op ys t1 = Rerr w /\
           exc_rel clos_annotateProof_v_rel err w)`,
  CHEAT_TAC);;

let v_to_bytes = prove
 (`clos_annotateProof_v_rel x y ==> (closSem_v_to_bytes x) =
  (closSem_v_to_bytes y)`,
  CHEAT_TAC);;

let v_to_words = prove
 (`clos_annotateProof_v_rel x y ==> (closSem_v_to_words x) =
  (closSem_v_to_words y)`,
  CHEAT_TAC);;

let do_install_thm = prove
 (`clos_annotateProof_state_rel s1 t1 /\ ALL2 clos_annotateProof_v_rel xs ys /\
   closSem_do_install xs s1 = (res1,s2) /\
   closSem_do_install ys t1 = (res2,t2) ==>
   semanticPrimitivesProps_result_rel (\e1 e2. e2 = (clos_annotate_annotate
     0 e1)) (=) res1 res2 /\
   clos_annotateProof_state_rel s2 t2`,
  CHEAT_TAC);;

(* compiler correctness *)

(* [local] *)
let lookup_EL_shifted_env = prove
 (`!y n k. n < LENGTH y /\ ALL_DISTINCT y ==>
             (sptree_lookup (EL n y) (shifted_env k y) = SOME (k + n))`,
  CHEAT_TAC);;

(* [local] *)
let env_ok_shifted_env = prove
 (`clos_annotateProof_env_ok m l i env env2 k /\ MEM k live /\ ALL_DISTINCT
  live /\
     (lookup_vars (MAP (clos_annotate_get_var m l i) (FILTER (\n. n < m + l)
       live)) env2 =
       SOME x) ==>
     clos_annotateProof_env_ok (m + l) 0 (shifted_env 0 (FILTER (\n. n < m
       + l) live)) env x k`,
  CHEAT_TAC);;

(* [local] *)
let EL_shift_alt_free = prove
 (`!fns index.
      index < LENGTH fns ==>
      ([EL index (clos_annotate_shift (FST (alt_free fns)) l m i)] =
       (clos_annotate_shift (FST (alt_free [EL index fns])) l m i))`,
  CHEAT_TAC);;

(* [local] *)
let FOLDR_mk_Union = prove
 (`!ys aux l.
     ITLIST (\(x,l) (ts,alt_frees). (CONS x ts,mk_Union l alt_frees)) ys
       (aux,l) =
     (APPEND (MAP FST ys) aux,ITLIST mk_Union (MAP SND ys) l)`,
  CHEAT_TAC);;

(* HOL4 clos_annotateProofScript.sml:533-539: code that the source has in a
   comment *)

let evaluate_shift_REPLICATE_const_0 = prove
 (`closSem_evaluate (clos_annotate_shift (REPLICATE n (const_0 v8)) m l
  i,env,t1) =
      (Rval (REPLICATE n (closSem_Number (&0))),t1)`,
  CHEAT_TAC);;
add_simp evaluate_shift_REPLICATE_const_0;;

(* [local] *)
let no_overlap_has_var_IMP = prove
 (`!n l2 x. no_overlap n l2 /\ has_var x l2 ==> n <= x`,
  CHEAT_TAC);;

(* [local] *)
let evaluate_pure_IMP = prove
 (`closSem_evaluate (xs,env,(s:('c,'ffi)closSem_state)) = (q,r) /\ ALL pure xs
  /\ ~(q = Rerr (Rabort Rtype_error)) ==>
   (?vs. q = Rval vs /\ r = s /\ LENGTH vs = LENGTH xs)`,
  CHEAT_TAC);;

(* HOL4 clos_annotateProofScript.sml:573-577: ML code, not ported *)

(* HOL4 clos_annotateProofScript.sml:579-584: a proof *)

(* [local] *)
let state_rel_opt_rel_refs = prove
 (`(clos_annotateProof_state_rel s1 s2 /\ FLOOKUP (closSem_state_refs s1) n =
  r1 ==>
      (?r2. FLOOKUP (closSem_state_refs s2) n = r2 /\ OPTREL
        (closProps_ref_rel clos_annotateProof_v_rel) r1 r2)) /\
   (clos_annotateProof_state_rel s1 s2 /\ FLOOKUP (closSem_state_refs s2) n
     = r2 ==>
      (?r1. FLOOKUP (closSem_state_refs s1) n = r1 /\ OPTREL
        (closProps_ref_rel clos_annotateProof_v_rel) r1 r2))`,
  CHEAT_TAC);;

(* [local] *)
let state_rel_clocks_eqs = prove
 (`clos_annotateProof_state_rel s t ==> closSem_state_clock s =
  closSem_state_clock t`,
  CHEAT_TAC);;

(* [local] *)
let rel_update_thunk = prove
 (`clos_annotateProof_state_rel s1 s2 /\
   ALL2 clos_annotateProof_v_rel vs ys ==>
     (closSem_update_thunk [closSem_RefPtr v ptr] (closSem_state_refs s1) vs
       = SOME refs1 ==>
        (?refs2. closSem_update_thunk [closSem_RefPtr v ptr]
          (closSem_state_refs s2) ys = SOME refs2 /\
                clos_annotateProof_state_rel (closSem_state_refs_fupd (K
                  refs1) s1) (closSem_state_refs_fupd (K refs2) s2)))`,
  CHEAT_TAC);;

(* [local] *)
let shift_correct = prove
 (`(!xs env (s1:('c,'ffi)closSem_state) env' t1 res s2 m l i.
      (closSem_evaluate (xs,env,s1) = (res,s2)) /\ ~(res = Rerr (Rabort
        Rtype_error)) /\
      (LENGTH env = m + l) /\
      (\x y. alt_fv y x) xs SUBSET clos_annotateProof_env_ok m l i env env'
        /\
      every_Fn_vs_NONE xs /\ FEVERY (\p. every_Fn_vs_NONE [SND (SND p)])
        (closSem_state_code s1) /\
      (!n. every_Fn_vs_NONE (FST (SND (closSem_state_compile_oracle s1 n)))
        /\
           every_Fn_vs_NONE (MAP (SND o SND) (SND (SND
             (closSem_state_compile_oracle s1 n))))) /\
      clos_annotateProof_state_rel s1 t1 ==>
      (?res' t2.
         (closSem_evaluate (clos_annotate_shift (FST (alt_free xs)) m l
           i,env',t1) = (res',t2)) /\
         semanticPrimitivesProps_result_rel (ALL2 clos_annotateProof_v_rel)
           clos_annotateProof_v_rel res res' /\
         clos_annotateProof_state_rel s2 t2)) /\
    (!loc_opt f args (s1:('c,'ffi)closSem_state) res s2 f' args' s1'.
      (evaluate_app loc_opt f args s1 = (res,s2)) /\
      clos_annotateProof_v_rel f f' /\ ALL2 clos_annotateProof_v_rel args
        args' /\
      FEVERY (\p. every_Fn_vs_NONE [SND (SND p)]) (closSem_state_code s1) /\
      (!n. every_Fn_vs_NONE (FST (SND (closSem_state_compile_oracle s1 n)))
        /\
           every_Fn_vs_NONE (MAP (SND o SND) (SND (SND
             (closSem_state_compile_oracle s1 n))))) /\
      clos_annotateProof_state_rel s1 s1' /\ ~(res = Rerr (Rabort
        Rtype_error)) ==>
      (?res' s2'.
        (evaluate_app loc_opt f' args' s1' = (res',s2')) /\
        semanticPrimitivesProps_result_rel (ALL2 clos_annotateProof_v_rel)
          clos_annotateProof_v_rel res res' /\
        clos_annotateProof_state_rel s2 s2'))`,
  CHEAT_TAC);;

(* [local] *)
let env_set_default = prove
 (`x SUBSET clos_annotateProof_env_ok 0 0 LN [] env'`,
  CHEAT_TAC);;

let annotate_correct =
  REWRITE_RULE [GSYM annotate_def; env_set_default; LENGTH; ADD_0] (CAKE_INST
  [`0`,`m`; `0`,`l`; `LN`,`i`; `[]`,`env`] (SPEC_ALL (CONJUNCT1
  shift_correct)));;

(* more correctness properties *)

let every_Fn_vs_SOME_shift = prove
 (`!a b c d. every_Fn_vs_SOME (clos_annotate_shift a b c d)`,
  CHEAT_TAC);;
add_simp every_Fn_vs_SOME_shift;;

let every_Fn_vs_SOME_annotate = prove
 (`every_Fn_vs_SOME (clos_annotate_annotate n es)`,
  CHEAT_TAC);;
add_simp every_Fn_vs_SOME_annotate;;

let every_Fn_SOME_shift = prove
 (`!a b c d. every_Fn_SOME (clos_annotate_shift a b c d) <=> every_Fn_SOME a`,
  CHEAT_TAC);;
add_simp every_Fn_SOME_shift;;

let every_Fn_SOME_const_0 = prove
 (`every_Fn_SOME [const_0 t]`,
  CHEAT_TAC);;
add_simp every_Fn_SOME_const_0;;

let every_Fn_SOME_alt_free = prove
 (`!es. every_Fn_SOME es ==> every_Fn_SOME (FST (alt_free es))`,
  CHEAT_TAC);;

let every_Fn_SOME_annotate = prove
 (`every_Fn_SOME es ==> every_Fn_SOME (clos_annotate_annotate n es)`,
  CHEAT_TAC);;

(* HOL4 clos_annotateProofScript.sml:1375: ML code, not ported *)

(* [local] *)
let shift_code_locs = prove
 (`!xs env s1 env'. code_locs (clos_annotate_shift xs env s1 env') =
  code_locs xs`,
  CHEAT_TAC);;

let code_locs_const_0 = prove
 (`code_locs [const_0 t] = []`,
  CHEAT_TAC);;
add_simp code_locs_const_0;;

(* [local] *)
let alt_free_code_locs = prove
 (`!xs. set_of_list (code_locs (FST (alt_free xs))) SUBSET set_of_list
  (code_locs xs)`,
  CHEAT_TAC);;

(* [local] *)
let alt_free_code_locs_distinct = prove
 (`!xs. ALL_DISTINCT (code_locs xs) ==> ALL_DISTINCT (code_locs (FST
  (alt_free xs)))`,
  CHEAT_TAC);;

let annotate_code_locs = prove
 (`!n ls. set_of_list (code_locs (clos_annotate_annotate n ls)) SUBSET
  set_of_list (code_locs ls) /\
          (ALL_DISTINCT (code_locs ls) ==> ALL_DISTINCT (code_locs
            (clos_annotate_annotate n ls)))`,
  CHEAT_TAC);;

let EVERY_shift_sing = prove
 (`ALL f (clos_annotate_shift [y] x1 x2 x3) <=> f (HD (clos_annotate_shift
  [y] x1 x2 x3))`,
  CHEAT_TAC);;

let shift_obeys_max_app = prove
 (`!xs m l i.
      ALL (obeys_max_app n) xs ==>
      ALL (obeys_max_app n) (clos_annotate_shift xs m l i)`,
  CHEAT_TAC);;

let alt_free_obeys_max_app = prove
 (`!xs m l i.
      ALL (obeys_max_app n) xs ==>
      ALL (obeys_max_app n) (FST (alt_free xs))`,
  CHEAT_TAC);;

let annotate_obeys_max_app = prove
 (`!n xs. ALL (obeys_max_app m) xs ==>
           ALL (obeys_max_app m) (clos_annotate_annotate n xs)`,
  CHEAT_TAC);;

let shift_no_Labels = prove
 (`!xs m l i.
      ALL no_Labels xs ==>
      ALL no_Labels (clos_annotate_shift xs m l i)`,
  CHEAT_TAC);;

let alt_free_no_Labels = prove
 (`!xs m l i.
      ALL no_Labels xs ==>
      ALL no_Labels (FST (alt_free xs))`,
  CHEAT_TAC);;

let annotate_no_Labels = prove
 (`!n xs. ALL no_Labels xs ==>
           ALL no_Labels (clos_annotate_annotate n xs)`,
  CHEAT_TAC);;

let code_locs_REP_const_0 = prove
 (`code_locs (REPLICATE n (const_0 t)) = []`,
  CHEAT_TAC);;

let code_locs_alt_free = prove
 (`!xs r1 r2. alt_free xs = (r1,r2) ==> set_of_list (code_locs r1) SUBSET
  set_of_list (code_locs xs)`,
  CHEAT_TAC);;

let code_locs_shift = prove
 (`!xs k1 k2 k3. code_locs (clos_annotate_shift xs k1 k2 k3) = code_locs xs`,
  CHEAT_TAC);;

let code_locs_annotate = prove
 (`!n xs. set_of_list (code_locs (clos_annotate_annotate n xs)) SUBSET
  set_of_list (code_locs xs)`,
  CHEAT_TAC);;

(* semantics preservation *)

let semantics_annotate = prove
 (`~(closSem_semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap prog) co
        (pure_cc clos_annotate_compile_inc cc) xs = ffi_Fail) ==>
      every_Fn_vs_NONE xs /\
      every_Fn_vs_NONE (MAP (SND o SND) prog) /\
      (!n. every_Fn_vs_NONE (FST (SND (co n))) /\
           every_Fn_vs_NONE (MAP (SND o SND) (SND (SND (co n))))) ==>
      closSem_semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap
        (clos_annotate_compile prog))
        (pure_co clos_annotate_compile_inc o co) cc (clos_annotate_annotate
          0 xs) =
      closSem_semantics (ffi:'ffi ffi_state) max_app (alist_to_fmap prog)
        co (pure_cc clos_annotate_compile_inc cc) xs`,
  CHEAT_TAC);;

(* more syntactic properties *)

let call_dests_shift = prove
 (`!a b c d. app_call_dests opt (clos_annotate_shift a b c d) =
  app_call_dests opt a`,
  CHEAT_TAC);;
add_simp call_dests_shift;;

let no_Labels_ann = prove
 (`!xs.
      ALL no_Labels (MAP (SND o SND) xs) ==>
      ALL no_Labels (MAP (SND o SND) (clos_annotate_compile xs))`,
  CHEAT_TAC);;

let obeys_max_app_ann = prove
 (`!xs.
      ALL (obeys_max_app m) (MAP (SND o SND) xs) ==>
      ALL (obeys_max_app m) (MAP (SND o SND) (clos_annotate_compile xs))`,
  CHEAT_TAC);;

let HD_annotate_SING = prove
 (`[HD (clos_annotate_annotate x [y])] = clos_annotate_annotate x [y]`,
  CHEAT_TAC);;

let every_Fn_SOME_ann = prove
 (`!xs.
      every_Fn_SOME (MAP (SND o SND) xs) ==>
      every_Fn_SOME (MAP (SND o SND) (clos_annotate_compile xs))`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
