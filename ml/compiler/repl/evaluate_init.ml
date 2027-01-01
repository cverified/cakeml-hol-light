(* ======================================================== *)
(*  evaluate_init: ported from HOL4's
    compiler/repl/evaluate_initScript.sml
    A definition theory, with 5 definitions and 34 theorems.  Needed
    by repl_types.ml.  *)
(* ======================================================== *)

(*
  Lemma used in repl_typesTheory: that evaluate_skip's invariant
  holds at initialisation.
*)

needs "basis/pure/mlstring.ml";;
needs "characteristic/cfFFIType.ml";;
needs "compiler/repl/evaluate_skip.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/evaluateProps.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_prog.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "evaluate_init"
  ["evaluate"; "evaluateProps"; "evaluate_skip"; "ml_prog"; "namespaceProps";
   "semanticPrimitives"];;


(* TODO: move *)

let FUN_FMAP_SUBMAP_SUBSET = prove
 (`FINITE d1 /\ FINITE d2 ==>
   (FUN_FMAP f d1 SUBMAP FUN_FMAP f d2 <=> d1 SUBSET d2)`,
  CHEAT_TAC);;

(* NOT_NIL_CONS *)
let evaluate_init_NOT_NIL_CONS = prove
 (`~(xs = []) <=> (?y ys. xs = CONS y ys)`,
  CHEAT_TAC);;

(* -------------------------------------------------------------------------
 *
 * ------------------------------------------------------------------------- *)

let evaluate_init_state_ok_def = new_definition
  `evaluate_init_state_ok (s:'ffi semanticPrimitives_state) <=>
     evaluate_skip_state_rel (LENGTH (semanticPrimitives_state_refs s))
       (FUN_FMAP I (count (LENGTH (semanticPrimitives_state_refs s))))
                              (FUN_FMAP I (count
                                (semanticPrimitives_state_next_type_stamp s)))
                              (FUN_FMAP I (count
                                (semanticPrimitives_state_next_exn_stamp
                                s))) s s`;;

let evaluate_init_env_ok_def = new_definition
  `evaluate_init_env_ok (s:'ffi semanticPrimitives_state) env <=>
     evaluate_skip_env_rel (FUN_FMAP I (count (LENGTH
       (semanticPrimitives_state_refs s))))
             (FUN_FMAP I (count (semanticPrimitives_state_next_type_stamp
               s)))
             (FUN_FMAP I (count (semanticPrimitives_state_next_exn_stamp
               s)))
             env env`;;

let evaluate_init_v_ok_def = new_definition
  `evaluate_init_v_ok (s:'ffi semanticPrimitives_state) v <=>
     evaluate_skip_v_rel (FUN_FMAP I (count (LENGTH
       (semanticPrimitives_state_refs s))))
           (FUN_FMAP I (count (semanticPrimitives_state_next_type_stamp s)))
           (FUN_FMAP I (count (semanticPrimitives_state_next_exn_stamp s)))
           v v`;;

let evaluate_init_ref_ok_def = new_definition
  `evaluate_init_ref_ok (s:'ffi semanticPrimitives_state) v <=>
     evaluate_skip_ref_rel (evaluate_skip_v_rel (FUN_FMAP I (count (LENGTH
       (semanticPrimitives_state_refs s))))
                    (FUN_FMAP I (count
                      (semanticPrimitives_state_next_type_stamp s)))
                    (FUN_FMAP I (count
                      (semanticPrimitives_state_next_exn_stamp s))))
                    v v`;;

let ref_ok_thm = prove
 (`evaluate_init_ref_ok s (semanticPrimitives_Refv v) = evaluate_init_v_ok s v
  /\
   evaluate_init_ref_ok s (semanticPrimitives_Varray vs) = ALL
     (evaluate_init_v_ok s) vs /\
   evaluate_init_ref_ok s (semanticPrimitives_W8array a) = T /\
   evaluate_init_ref_ok s (semanticPrimitives_Thunk _ v) =
     evaluate_init_v_ok s v`,
  CHEAT_TAC);;

let stamp_ok_def = new_definition
  `stamp_ok (s:'ffi semanticPrimitives_state) st <=>
     stamp_rel (FUN_FMAP I (count (semanticPrimitives_state_next_type_stamp
       s)))
               (FUN_FMAP I (count
                 (semanticPrimitives_state_next_exn_stamp s))) st st`;;

let evaluate_v_ok_mono = prove
 (`evaluate s env xs = (t,res) /\
   evaluate_init_v_ok s v ==>
     evaluate_init_v_ok t v`,
  CHEAT_TAC);;

let evaluate_env_ok_mono = prove
 (`evaluate s env xs = (t,res) /\
   evaluate_init_env_ok s env ==>
     evaluate_init_env_ok t env`,
  CHEAT_TAC);;

let v_ok_thm = prove
 (`(!opt vs. evaluate_init_v_ok s (semanticPrimitives_Conv opt vs) <=>
      ALL (evaluate_init_v_ok s) vs /\
      (!st. opt = SOME st ==> stamp_ok s st)) /\
   (!env n x. evaluate_init_v_ok s (semanticPrimitives_Closure env n x) <=>
     evaluate_init_env_ok s env) /\
   (!env f n. evaluate_init_v_ok s (semanticPrimitives_Recclosure env f n)
     <=> evaluate_init_env_ok s env) /\
   (!vs. evaluate_init_v_ok s (semanticPrimitives_Vectorv vs) <=> ALL
     (evaluate_init_v_ok s) vs) /\
   (!lit. evaluate_init_v_ok s (semanticPrimitives_Litv lit)) /\
   (!loc b. evaluate_init_v_ok s (semanticPrimitives_Loc b loc) <=> loc <
     LENGTH (semanticPrimitives_state_refs s)) /\
   (!env ns. evaluate_init_v_ok s (semanticPrimitives_Env env ns) <=>
     evaluate_init_env_ok s env)`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:125-162: ML code, not ported *)

let evaluate_ok = prove
 (`((!s env xs. !t res.
         evaluate s env xs = (t,res) /\
         evaluate_init_state_ok s /\
         evaluate_init_env_ok s env /\ ~(res = Rerr (Rabort Rtype_error))
           ==>
           evaluate_init_state_ok t /\
           evaluate_init_env_ok t env /\
           (!vs. res = Rval vs ==> ALL (evaluate_init_v_ok t) vs) /\
           (!v. res = Rerr (Rraise v) ==> evaluate_init_v_ok t v)) /\ (!s
             env v ps errv. !t res.
         evaluate_evaluate_match s env v ps errv = (t,res) /\
         evaluate_init_state_ok s /\
         evaluate_init_env_ok s env /\
         evaluate_init_v_ok s v /\
         evaluate_init_v_ok s errv /\ ~(res = Rerr (Rabort Rtype_error)) ==>
           evaluate_init_state_ok t /\
           evaluate_init_env_ok t env /\
           (!vs. res = Rval vs ==> ALL (evaluate_init_v_ok t) vs) /\
           (!v. res = Rerr (Rraise v) ==> evaluate_init_v_ok t v)) /\ (!s
             env ds. !t res.
         evaluate_evaluate_decs s env ds = (t,res) /\
         evaluate_init_state_ok s /\
         evaluate_init_env_ok s env /\ ~(res = Rerr (Rabort Rtype_error))
           ==>
           evaluate_init_state_ok t /\
           evaluate_init_env_ok t env /\
           (!env. res = Rval env ==> evaluate_init_env_ok t env) /\
           (!v. res = Rerr (Rraise v) ==> evaluate_init_v_ok t v)))`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:200-202: a proof *)

(* HOL4 evaluate_initScript.sml:204-209: a proof *)

(* HOL4 evaluate_initScript.sml:211-214: a proof *)

(* HOL4 evaluate_initScript.sml:216-220: a proof *)

(* HOL4 evaluate_initScript.sml:222-225: a proof *)

(* HOL4 evaluate_initScript.sml:227-238: a proof *)

(* HOL4 evaluate_initScript.sml:240-245: a proof *)

(* HOL4 evaluate_initScript.sml:247-250: a proof *)

let state_ok_eval_state = prove
 (`evaluate_init_state_ok s ==> semanticPrimitives_state_eval_state s = NONE`,
  CHEAT_TAC);;

let do_eval_state_none = prove
 (`semanticPrimitives_state_eval_state
     s = NONE ==>
       do_eval_res vs s =
         (s,(Rerr (Rabort Rtype_error):(semanticPrimitives_v sem_env#dec
           list,semanticPrimitives_v)semanticPrimitives_result))`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:266-273: a proof *)

(* HOL4 evaluate_initScript.sml:275-289: a proof *)

(* v_ok_v_to_list *)
let evaluate_init_v_ok_v_to_list = prove
 (`!v vs.
     evaluate_init_v_ok s v /\
     evaluate_init_state_ok s /\
     semanticPrimitives_v_to_list v = SOME vs ==>
       ALL (evaluate_init_v_ok s) vs`,
  CHEAT_TAC);;

let v_ok_list_to_v = prove
 (`!v vs.
     ALL (evaluate_init_v_ok s) vs /\
     evaluate_init_state_ok s ==>
       evaluate_init_v_ok s (semanticPrimitives_list_to_v vs)`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:314: HOL4 computes this statement *)
(* [local] *)
let do_app_cases = prove
 (`semanticPrimitives_do_app ((s:(semanticPrimitives_v store_v) list),(t:'a
  ffi_state)) (op:ast_op) (vs:semanticPrimitives_v list) = SOME
  ((st':(semanticPrimitives_v store_v) list#'a
  ffi_state),(v:(semanticPrimitives_v
  ,semanticPrimitives_v)semanticPrimitives_result)) <=> (?(a:ast_arith)
  (ty:prim_type) (v8:semanticPrimitives_v+semanticPrimitives_v). op =
  ast_Arith a ty /\ ALL (semanticPrimitives_check_type ty) vs
  /\ semanticPrimitives_do_arith a ty vs = SOME v8 /\ (match v8 with INL exn'
  -> SOME ((s,t),Rerr (Rraise exn')) | INR res -> SOME ((s,t),Rval res)) =
  SOME (st',v)) \/ (?(ty1:prim_type) (ty2:prim_type)
  (v9:semanticPrimitives_v) (l:semanticPrimitives_v list). op = ast_FromTo
  ty1 ty2 /\ vs = CONS v9 l /\ (~(semanticPrimitives_check_type ty1 v9) \/
  (?(v8:semanticPrimitives_v+semanticPrimitives_v). l = [] /\ do_conversion
  v9 ty1 ty2 = SOME v8 /\ (match v8 with INL exn' -> SOME ((s,t),Rerr (Rraise
  exn')) | INR res -> SOME ((s,t),Rval res)) = SOME (st',v)))
  /\ semanticPrimitives_check_type ty1 v9) \/ (?(v50:word_size)
  (op':ast_shift) (n:num) (v83:lit). op = ast_Shift v50 op' n /\ vs =
  [semanticPrimitives_Litv v83] /\ ((?(w:8 word). v50 = ast_W8 /\ v83 =
  ast_Word8 w /\ (s,t) = st' /\ Rval (semanticPrimitives_Litv (ast_Word8
  (shift8_lookup op' w n))) = v) \/ (?(w':64 word). v50 = ast_W64 /\ v83 =
  ast_Word64 w' /\ (s,t) = st' /\ Rval (semanticPrimitives_Litv (ast_Word64
  (shift64_lookup op' w' n))) = v))) \/ (?(v1:semanticPrimitives_v)
  (v2:semanticPrimitives_v) (b:bool). op = ast_Equality /\ vs = [v1; v2]
  /\ semanticPrimitives_do_eq v1 v2 = Eq_val b /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Boolv b) = v) \/ (?(test:ast_test) (test_ty:prim_type)
  (v1':semanticPrimitives_v) (v2':semanticPrimitives_v) (b:bool). op =
  ast_Test test test_ty /\ vs = [v1'; v2'] /\ semanticPrimitives_do_test test
  test_ty v1' v2' = Eq_val b /\ (s,t) = st' /\ Rval (semanticPrimitives_Boolv
  b) = v) \/ (?(b:bool) (lnum:num) (v':semanticPrimitives_v)
  (s':(semanticPrimitives_v store_v) list). op = ast_Opassign /\ vs =
  [semanticPrimitives_Loc b lnum; v'] /\ store_assign lnum
  (semanticPrimitives_Refv v') s = SOME s' /\ (s',t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])) \/ (?(v':semanticPrimitives_v)
  (s':(semanticPrimitives_v store_v) list) (n:num). op = ast_Opref /\ vs =
  [v'] /\ store_alloc (semanticPrimitives_Refv v') s = (s',n) /\ (s',t) = st'
  /\ Rval (semanticPrimitives_Loc T n) = v) \/ (?(b':bool) (n':num)
  (v':semanticPrimitives_v). op = ast_Opderef /\ vs = [semanticPrimitives_Loc
  b' n'] /\ store_lookup n' s = SOME (semanticPrimitives_Refv v') /\ (s,t) =
  st' /\ Rval v' = v) \/ (?(v240:semanticPrimitives_v list) (w'':8 word)
  (n'':int). op = ast_Aw8alloc /\ vs = CONS (semanticPrimitives_Litv
  (ast_IntLit n'')) (CONS (semanticPrimitives_Litv (ast_Word8 w'')) v240)
  /\ (~(n'' < &0) \/ v240 = [] /\ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v))
  /\ (n'' < &0 \/ (?(s':(semanticPrimitives_v store_v) list) (lnum:num). v240
  = [] /\ store_alloc (semanticPrimitives_W8array (REPLICATE (num_of_int (abs
  n'')) w'')) s = (s',lnum) /\ (s',t) = st' /\ Rval (semanticPrimitives_Loc T
  lnum) = v))) \/ (?(v352:bool) (lnum':num) (v360:semanticPrimitives_v list)
  (i:int). op = ast_Aw8sub /\ vs = CONS (semanticPrimitives_Loc v352 lnum')
  (CONS (semanticPrimitives_Litv (ast_IntLit i)) v360) /\ (~(i < &0) \/
  (?(ws:(8 word) list). v360 = [] /\ store_lookup lnum' s = SOME
  (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (i < &0 \/ (?(ws:(8 word) list). v360 = [] /\ store_lookup
  lnum' s = SOME (semanticPrimitives_W8array ws) /\ (~(num_of_int (abs i) >=
  LENGTH ws) \/ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v)) /\ (num_of_int
  (abs i) >= LENGTH ws \/ (s,t) = st' /\ Rval (semanticPrimitives_Litv
  (ast_Word8 (EL (num_of_int (abs i)) ws))) = v)))) \/ (?(v432:bool) (n4:num)
  (ws:(8 word) list). op = ast_Aw8length /\ vs = [semanticPrimitives_Loc v432
  n4] /\ store_lookup n4 s = SOME (semanticPrimitives_W8array ws) /\ (s,t) =
  st' /\ Rval (semanticPrimitives_Litv (ast_IntLit (&(LENGTH ws)))) = v) \/
  (?(v468:bool) (lnum7:num) (v480:semanticPrimitives_v list) (w2:8 word)
  (i'':int). op = ast_Aw8update /\ vs = CONS (semanticPrimitives_Loc v468
  lnum7) (CONS (semanticPrimitives_Litv (ast_IntLit i'')) (CONS
  (semanticPrimitives_Litv (ast_Word8 w2)) v480)) /\ (~(i'' < &0) \/ (?(ws:(8
  word) list). v480 = [] /\ store_lookup lnum7 s = SOME
  (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (i'' < &0 \/ (?(ws:(8 word) list). v480 = []
  /\ store_lookup lnum7 s = SOME (semanticPrimitives_W8array ws)
  /\ (~(num_of_int (abs i'') >= LENGTH ws) \/ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v)) /\ (num_of_int (abs i'') >= LENGTH ws \/
  (?(s':(semanticPrimitives_v store_v) list). store_assign lnum7
  (semanticPrimitives_W8array (LUPDATE w2 (num_of_int (abs i'')) ws)) s =
  SOME s' /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE []))))))
  \/ (?(len:int) (off:int) (str:mlstring). op = ast_CopyStrStr /\ vs =
  [semanticPrimitives_Litv (ast_StrLit str); semanticPrimitives_Litv
  (ast_IntLit off); semanticPrimitives_Litv (ast_IntLit len)] /\ (s,t) = st'
  /\ (copy_array (explode str,off) len NONE = NONE /\ v = Rerr (Rraise
  sub_exn_v) \/ (?(cs:char list). copy_array (explode str,off) len NONE =
  SOME cs /\ Rval (semanticPrimitives_Litv (ast_StrLit (implode cs))) = v)))
  \/ (?(v740:bool) (dst:num) (dstoff:int) (len':int) (off':int)
  (str':mlstring) (ws:(8 word) list). op = ast_CopyStrAw8 /\ vs =
  [semanticPrimitives_Litv (ast_StrLit str'); semanticPrimitives_Litv
  (ast_IntLit off'); semanticPrimitives_Litv (ast_IntLit len');
  semanticPrimitives_Loc v740 dst; semanticPrimitives_Litv (ast_IntLit
  dstoff)] /\ store_lookup dst s = SOME (semanticPrimitives_W8array ws)
  /\ (copy_array (explode str',off') len' (SOME (ws_to_chars ws,dstoff)) =
  NONE /\ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v) \/ (?(cs:char list)
  (s':(semanticPrimitives_v store_v) list). copy_array (explode str',off')
  len' (SOME (ws_to_chars ws,dstoff)) = SOME cs /\ store_assign dst
  (semanticPrimitives_W8array (chars_to_ws cs)) s = SOME s' /\ (s',t) = st'
  /\ v = Rval (semanticPrimitives_Conv NONE [])))) \/ (?(v940:bool) (src:num)
  (len'':int) (off'':int) (ws:(8 word) list). op = ast_CopyAw8Str /\ vs =
  [semanticPrimitives_Loc v940 src; semanticPrimitives_Litv (ast_IntLit
  off''); semanticPrimitives_Litv (ast_IntLit len'')] /\ store_lookup src s =
  SOME (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ (copy_array
  (ws,off'') len'' NONE = NONE /\ v = Rerr (Rraise sub_exn_v) \/ (?(ws':(8
  word) list). copy_array (ws,off'') len'' NONE = SOME ws' /\ Rval
  (semanticPrimitives_Litv (ast_StrLit (implode (ws_to_chars ws')))) = v)))
  \/ (?(v1064:bool) (src':num) (v1104:bool) (dst':num) (dstoff':int)
  (len1:int) (off1:int) (ws:(8 word) list) (ds:(8 word) list). op =
  ast_CopyAw8Aw8 /\ vs = [semanticPrimitives_Loc v1064 src';
  semanticPrimitives_Litv (ast_IntLit off1); semanticPrimitives_Litv
  (ast_IntLit len1); semanticPrimitives_Loc v1104 dst';
  semanticPrimitives_Litv (ast_IntLit dstoff')] /\ store_lookup src' s = SOME
  (semanticPrimitives_W8array ws) /\ store_lookup dst' s = SOME
  (semanticPrimitives_W8array ds) /\ (copy_array (ws,off1) len1 (SOME
  (ds,dstoff')) = NONE /\ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v) \/
  (?(ws':(8 word) list) (s':(semanticPrimitives_v store_v) list). copy_array
  (ws,off1) len1 (SOME (ds,dstoff')) = SOME ws' /\ store_assign dst'
  (semanticPrimitives_W8array ws') s = SOME s' /\ (s',t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])))) \/ (?(v1264:bool) (dst'':num)
  (str_arg:mlstring) (bs:(8 word) list) (new_bs:(8 word) list)
  (s':(semanticPrimitives_v store_v) list). op = ast_XorAw8Str_unsafe /\ vs =
  [semanticPrimitives_Loc v1264 dst''; semanticPrimitives_Litv (ast_StrLit
  str_arg)] /\ store_lookup dst'' s = SOME (semanticPrimitives_W8array bs)
  /\ xor_bytes (MAP (n2w o ORD) (explode str_arg)) bs = SOME new_bs
  /\ store_assign dst'' (semanticPrimitives_W8array new_bs) s = SOME s'
  /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE [])) \/
  (?(v'':semanticPrimitives_v) (ls:char list). op = ast_Implode /\ vs = [v'']
  /\ semanticPrimitives_v_to_char_list v'' = SOME ls /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_StrLit (implode ls))) = v) \/
  (?(str:mlstring). op = ast_Explode /\ vs = [semanticPrimitives_Litv
  (ast_StrLit str)] /\ (s,t) = st' /\ Rval (semanticPrimitives_list_to_v (MAP
  (\(c:char). semanticPrimitives_Litv (ast_Char c)) (explode str))) = v) \/
  (?(v1335:semanticPrimitives_v) (v1340:semanticPrimitives_v list) (i9:int).
  op = ast_Strsub /\ vs = CONS v1335 (CONS (semanticPrimitives_Litv
  (ast_IntLit i9)) v1340) /\ (~(i9 < &0) \/ (?(str'':mlstring). v1335 =
  semanticPrimitives_Litv (ast_StrLit str'') /\ v1340 = [] /\ (s,t) = st'
  /\ v = Rerr (Rraise sub_exn_v))) /\ (i9 < &0 \/ (?(str'':mlstring). v1335 =
  semanticPrimitives_Litv (ast_StrLit str'') /\ v1340 = [] /\ (~(num_of_int
  (abs i9) >= strlen str'') \/ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v))
  /\ (num_of_int (abs i9) >= strlen str'' \/ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_Char (EL (num_of_int (abs i9)) (explode
  str'')))) = v)))) \/ (?(str1:mlstring). op = ast_Strlen /\ vs =
  [semanticPrimitives_Litv (ast_StrLit str1)] /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (&(strlen str1)))) = v) \/
  (?(v7:semanticPrimitives_v) (vs':semanticPrimitives_v list) (str:mlstring).
  op = ast_Strcat /\ vs = [v7] /\ semanticPrimitives_v_to_list v7 = SOME vs'
  /\ semanticPrimitives_vs_to_string vs' = SOME str /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_StrLit str)) = v) \/
  (?(v6:semanticPrimitives_v) (vs':semanticPrimitives_v list). op =
  ast_VfromList /\ vs = [v6] /\ semanticPrimitives_v_to_list v6 = SOME vs'
  /\ (s,t) = st' /\ Rval (semanticPrimitives_Vectorv vs') = v) \/
  (?(v1491:semanticPrimitives_v) (v1496:semanticPrimitives_v list) (i8:int).
  op = ast_Vsub /\ vs = CONS v1491 (CONS (semanticPrimitives_Litv (ast_IntLit
  i8)) v1496) /\ (~(i8 < &0) \/ (?(vs':semanticPrimitives_v list). v1491 =
  semanticPrimitives_Vectorv vs' /\ v1496 = [] /\ (s,t) = st' /\ v = Rerr
  (Rraise sub_exn_v))) /\ (i8 < &0 \/ (?(vs':semanticPrimitives_v list).
  v1491 = semanticPrimitives_Vectorv vs' /\ v1496 = [] /\ (~(num_of_int (abs
  i8) >= LENGTH vs') \/ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v))
  /\ (num_of_int (abs i8) >= LENGTH vs' \/ (s,t) = st' /\ Rval (EL
  (num_of_int (abs i8)) vs') = v)))) \/ (?(vs'':semanticPrimitives_v list).
  op = ast_Vlength /\ vs = [semanticPrimitives_Vectorv vs''] /\ (s,t) = st'
  /\ Rval (semanticPrimitives_Litv (ast_IntLit (&(LENGTH vs'')))) = v) \/
  (?(v5:semanticPrimitives_v) (v1612:semanticPrimitives_v list) (n3:int). op
  = ast_Aalloc /\ vs = CONS (semanticPrimitives_Litv (ast_IntLit n3)) (CONS
  v5 v1612) /\ (~(n3 < &0) \/ v1612 = [] /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v)) /\ (n3 < &0 \/ (?(s':(semanticPrimitives_v store_v) list)
  (lnum:num). v1612 = [] /\ store_alloc (semanticPrimitives_Varray (REPLICATE
  (num_of_int (abs n3)) v5)) s = (s',lnum) /\ (s',t) = st' /\ Rval
  (semanticPrimitives_Loc T lnum) = v))) \/ (?(s':(semanticPrimitives_v
  store_v) list) (lnum:num). op = ast_AallocEmpty /\ vs =
  [semanticPrimitives_Conv NONE []] /\ store_alloc (semanticPrimitives_Varray
  []) s = (s',lnum) /\ (s',t) = st' /\ Rval (semanticPrimitives_Loc T lnum) =
  v) \/ (?(s':(semanticPrimitives_v store_v) list) (lnum:num). op =
  ast_AallocFixed /\ store_alloc (semanticPrimitives_Varray vs) s = (s',lnum)
  /\ (s',t) = st' /\ Rval (semanticPrimitives_Loc T lnum) = v) \/
  (?(v1726:bool) (lnum6:num) (v1734:semanticPrimitives_v list) (i7:int). op =
  ast_Asub /\ vs = CONS (semanticPrimitives_Loc v1726 lnum6) (CONS
  (semanticPrimitives_Litv (ast_IntLit i7)) v1734) /\ (~(i7 < &0) \/
  (?(vs:semanticPrimitives_v list). v1734 = [] /\ store_lookup lnum6 s = SOME
  (semanticPrimitives_Varray vs) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (i7 < &0 \/ (?(vs:semanticPrimitives_v list). v1734 = []
  /\ store_lookup lnum6 s = SOME (semanticPrimitives_Varray vs)
  /\ (~(num_of_int (abs i7) >= LENGTH vs) \/ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v)) /\ (num_of_int (abs i7) >= LENGTH vs \/ (s,t) = st' /\ Rval (EL
  (num_of_int (abs i7)) vs) = v)))) \/ (?(v1806:bool) (n2:num)
  (ws1:semanticPrimitives_v list). op = ast_Alength /\ vs =
  [semanticPrimitives_Loc v1806 n2] /\ store_lookup n2 s = SOME
  (semanticPrimitives_Varray ws1) /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (&(LENGTH ws1)))) = v) \/
  (?(v1842:bool) (lnum5:num) (v4:semanticPrimitives_v)
  (v1854:semanticPrimitives_v list) (i6:int). op = ast_Aupdate /\ vs = CONS
  (semanticPrimitives_Loc v1842 lnum5) (CONS (semanticPrimitives_Litv
  (ast_IntLit i6)) (CONS v4 v1854)) /\ (~(i6 < &0) \/
  (?(vs:semanticPrimitives_v list). v1854 = [] /\ store_lookup lnum5 s = SOME
  (semanticPrimitives_Varray vs) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (i6 < &0 \/ (?(vs:semanticPrimitives_v list). v1854 = []
  /\ store_lookup lnum5 s = SOME (semanticPrimitives_Varray vs)
  /\ (~(num_of_int (abs i6) >= LENGTH vs) \/ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v)) /\ (num_of_int (abs i6) >= LENGTH vs \/
  (?(s':(semanticPrimitives_v store_v) list). store_assign lnum5
  (semanticPrimitives_Varray (LUPDATE v4 (num_of_int (abs i6)) vs)) s = SOME
  s' /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE [])))))) \/
  (?(v1906:semanticPrimitives_v list) (i5:int) (vs':semanticPrimitives_v
  list). op = ast_Vsub_unsafe /\ vs = CONS (semanticPrimitives_Vectorv vs')
  (CONS (semanticPrimitives_Litv (ast_IntLit i5)) v1906) /\ ((~(&0 <= i5) \/
  ~(num_of_int i5 < LENGTH vs')) \/ v1906 = [] /\ (s,t) = st' /\ Rval (EL
  (num_of_int i5) vs') = v) /\ &0 <= i5 /\ num_of_int i5 < LENGTH vs') \/
  (?(v2006:bool) (lnum4:num) (v2014:semanticPrimitives_v list) (i4:int). op =
  ast_Asub_unsafe /\ vs = CONS (semanticPrimitives_Loc v2006 lnum4) (CONS
  (semanticPrimitives_Litv (ast_IntLit i4)) v2014) /\ ~(i4 < &0) /\ (i4 < &0
  \/ (?(vs:semanticPrimitives_v list). v2014 = [] /\ store_lookup lnum4 s =
  SOME (semanticPrimitives_Varray vs) /\ ~(num_of_int (abs i4) >= LENGTH vs)
  /\ (num_of_int (abs i4) >= LENGTH vs \/ (s,t) = st' /\ Rval (EL (num_of_int
  (abs i4)) vs) = v)))) \/ (?(v2086:bool) (lnum3:num)
  (v3:semanticPrimitives_v) (v2098:semanticPrimitives_v list) (i3:int). op =
  ast_Aupdate_unsafe /\ vs = CONS (semanticPrimitives_Loc v2086 lnum3) (CONS
  (semanticPrimitives_Litv (ast_IntLit i3)) (CONS v3 v2098)) /\ ~(i3 < &0)
  /\ (i3 < &0 \/ (?(vs:semanticPrimitives_v list). v2098 = [] /\ store_lookup
  lnum3 s = SOME (semanticPrimitives_Varray vs) /\ ~(num_of_int (abs i3) >=
  LENGTH vs) /\ (num_of_int (abs i3) >= LENGTH vs \/
  (?(s':(semanticPrimitives_v store_v) list). store_assign lnum3
  (semanticPrimitives_Varray (LUPDATE v3 (num_of_int (abs i3)) vs)) s = SOME
  s' /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE [])))))) \/
  (?(v2170:bool) (lnum'':num) (v2178:semanticPrimitives_v list) (i':int). op
  = ast_Aw8sub_unsafe /\ vs = CONS (semanticPrimitives_Loc v2170 lnum'')
  (CONS (semanticPrimitives_Litv (ast_IntLit i')) v2178) /\ ~(i' < &0) /\ (i'
  < &0 \/ (?(ws:(8 word) list). v2178 = [] /\ store_lookup lnum'' s = SOME
  (semanticPrimitives_W8array ws) /\ ~(num_of_int (abs i') >= LENGTH ws)
  /\ (num_of_int (abs i') >= LENGTH ws \/ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_Word8 (EL (num_of_int (abs i')) ws))) = v))))
  \/ (?(v2250:bool) (lnum2:num) (v2262:semanticPrimitives_v list) (w1:8 word)
  (i2:int). op = ast_Aw8update_unsafe /\ vs = CONS (semanticPrimitives_Loc
  v2250 lnum2) (CONS (semanticPrimitives_Litv (ast_IntLit i2)) (CONS
  (semanticPrimitives_Litv (ast_Word8 w1)) v2262)) /\ ~(i2 < &0) /\ (i2 < &0
  \/ (?(ws:(8 word) list). v2262 = [] /\ store_lookup lnum2 s = SOME
  (semanticPrimitives_W8array ws) /\ ~(num_of_int (abs i2) >= LENGTH ws)
  /\ (num_of_int (abs i2) >= LENGTH ws \/ (?(s':(semanticPrimitives_v
  store_v) list). store_assign lnum2 (semanticPrimitives_W8array (LUPDATE w1
  (num_of_int (abs i2)) ws)) s = SOME s' /\ (s',t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])))))) \/ (?(th_op:ast_thunk_op). op =
  ast_ThunkOp th_op /\ semanticPrimitives_thunk_op (s,t) th_op vs = SOME
  (st',v)) \/ (?(x1:semanticPrimitives_v) (x2:semanticPrimitives_v)
  (xs:semanticPrimitives_v list) (ys:semanticPrimitives_v list). op =
  ast_ListAppend /\ vs = [x1; x2] /\ semanticPrimitives_v_to_list x1 = SOME
  xs /\ semanticPrimitives_v_to_list x2 = SOME ys /\ (s,t) = st' /\ Rval
  (semanticPrimitives_list_to_v (APPEND xs ys)) = v) \/ (?(j:int) (i1:int).
  op = ast_ConfigGC /\ vs = [semanticPrimitives_Litv (ast_IntLit i1);
  semanticPrimitives_Litv (ast_IntLit j)] /\ (s,t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])) \/ (?(n1:mlstring) (v2482:bool)
  (lnum1:num) (conf:mlstring) (ws:(8 word) list). op = ast_FFI n1 /\ vs =
  [semanticPrimitives_Litv (ast_StrLit conf); semanticPrimitives_Loc v2482
  lnum1] /\ store_lookup lnum1 s = SOME (semanticPrimitives_W8array ws)
  /\ (match call_FFI t (ffi_ExtCall n1) (MAP (n2w o ORD) (explode conf)) ws
  with FFI_return t' ws' -> (match store_assign lnum1
  (semanticPrimitives_W8array ws') s with NONE -> NONE | SOME s' -> SOME
  ((s',t'),Rval (semanticPrimitives_Conv NONE []))) | FFI_final outcome ->
  SOME ((s,t),Rerr (Rabort (Rffi_error outcome)))) = SOME (st',v)) \/
  (?(v2533:semanticPrimitives_v). op = ast_Env_id /\ vs = [v2533]
  /\ ((?(gen':semanticPrimitives_v) (id':semanticPrimitives_v). v2533 =
  semanticPrimitives_Conv NONE [gen'; id'] /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Conv NONE [gen'; id']) = v) \/
  (?(env:semanticPrimitives_v sem_env) (gen:num) (id:num). v2533 =
  semanticPrimitives_Env env (gen,id) /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Conv NONE [nat_to_v gen; nat_to_v id]) = v)))`,
  CHEAT_TAC);;

let state_ok_refs_ok = prove
 (`evaluate_init_state_ok s ==> ALL (evaluate_init_ref_ok s)
  (semanticPrimitives_state_refs s)`,
  CHEAT_TAC);;
add_simp state_ok_refs_ok;;

let with_same_refs_and_ffi = prove
 (`semanticPrimitives_state_ffi_fupd (K (semanticPrimitives_state_ffi s))
  (semanticPrimitives_state_refs_fupd (K (semanticPrimitives_state_refs s))
     s) = s`,
  CHEAT_TAC);;

let v_ok_sub_exn = prove
 (`evaluate_init_state_ok s ==> evaluate_init_v_ok s sub_exn_v`,
  CHEAT_TAC);;
add_simp v_ok_sub_exn;;

let v_ok_chr_exn = prove
 (`evaluate_init_state_ok s ==> evaluate_init_v_ok s
  semanticPrimitives_chr_exn_v`,
  CHEAT_TAC);;
add_simp v_ok_chr_exn;;

let v_ok_div_exn = prove
 (`evaluate_init_state_ok s ==> evaluate_init_v_ok s
  semanticPrimitives_div_exn_v`,
  CHEAT_TAC);;
add_simp v_ok_div_exn;;

let v_ok_Boolv = prove
 (`evaluate_init_state_ok s ==> evaluate_init_v_ok s
  (semanticPrimitives_Boolv b)`,
  CHEAT_TAC);;
add_simp v_ok_Boolv;;

(* do_app_ok *)
let evaluate_init_do_app_ok = prove
 (`semanticPrimitives_do_app (semanticPrimitives_state_refs
  s,semanticPrimitives_state_ffi s) op vs = SOME ((refs,ffi),res) /\
   evaluate_init_state_ok s /\
   ALL (evaluate_init_v_ok s) vs /\ ~(op = ast_Opapp) /\ ~(op = ast_Eval)
     ==>
     (let t = (semanticPrimitives_state_ffi_fupd (K ffi)
       (semanticPrimitives_state_refs_fupd (K refs) s)) in
     evaluate_init_state_ok t /\
     ALL (evaluate_init_ref_ok t) refs /\
     (!v. res = Rval v ==> evaluate_init_v_ok t v) /\
     (!v. res = Rerr (Rraise v) ==> evaluate_init_v_ok t v))`,
  CHEAT_TAC);;

(* [allow_rebind] *)
let evaluate_init_do_app_ok = SIMP_RULE [LET_DEF] evaluate_init_do_app_ok;;

let dest_thunk_ok = prove
 (`evaluate_init_state_ok s /\
   semanticPrimitives_dest_thunk vs (semanticPrimitives_state_refs s) =
     semanticPrimitives_IsThunk m v /\
   semanticPrimitives_do_opapp [v; semanticPrimitives_Conv NONE []] = SOME
     (env,e) ==>
     evaluate_init_state_ok (evaluate_dec_clock s) /\ evaluate_init_env_ok
       (evaluate_dec_clock s) env`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:702-766: a proof *)

(* HOL4 evaluate_initScript.sml:768: HOL4 computes this statement *)
(* [local] *)
let do_opapp_cases = prove
 (`!(env':semanticPrimitives_v sem_env) (vs:semanticPrimitives_v list)
  (v:ast_exp). semanticPrimitives_do_opapp vs = SOME (env',v) <=>
  (?(v2:semanticPrimitives_v) (env'':semanticPrimitives_v sem_env)
  (n:mlstring) (e:ast_exp). vs = [semanticPrimitives_Closure env'' n e; v2]
  /\ env' = sem_env_v_fupd (K (nsBind n v2 (sem_env_v env''))) env'' /\ v =
  e) \/ (?(v2:semanticPrimitives_v) (env'':semanticPrimitives_v sem_env)
  (funs:(mlstring#mlstring#ast_exp) list) (n':mlstring) (n'':mlstring)
  (e:ast_exp). vs = [semanticPrimitives_Recclosure env'' funs n'; v2]
  /\ find_recfun n' funs = SOME (n'',e) /\ ALL_DISTINCT (MAP
  (\((f:mlstring),(x:mlstring),(e:ast_exp)). f) funs) /\ env' =
  sem_env_v_fupd (K (nsBind n'' v2 (semanticPrimitives_build_rec_env funs
  env'' (sem_env_v env'')))) env'' /\ v = e)`,
  CHEAT_TAC);;

(* do_opapp_update *)
let evaluate_init_do_opapp_update = prove
 (`semanticPrimitives_do_opapp vs = SOME (env,x) /\
   ALL (evaluate_init_v_ok s) vs /\
   evaluate_init_state_ok s ==>
     evaluate_init_env_ok s env`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:788-825: a proof *)

let v_ok_do_log = prove
 (`evaluate_init_state_ok s /\
   evaluate_init_v_ok s v /\
   do_log lop v x = SOME (semanticPrimitives_Val w) ==> evaluate_init_v_ok
     s w`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:836-841: a proof *)

(* HOL4 evaluate_initScript.sml:843-846: a proof *)

let v_ok_bind_exn = prove
 (`evaluate_init_state_ok s ==> evaluate_init_v_ok s
  semanticPrimitives_bind_exn_v`,
  CHEAT_TAC);;
add_simp v_ok_bind_exn;;

(* HOL4 evaluate_initScript.sml:855-869: a proof *)

(* HOL4 evaluate_initScript.sml:871-889: a proof *)

(* HOL4 evaluate_initScript.sml:891-909: a proof *)

(* HOL4 evaluate_initScript.sml:911-913: a proof *)

(* HOL4 evaluate_initScript.sml:915-917: a proof *)

(* HOL4 evaluate_initScript.sml:919-921: a proof *)

let pmatch_ok = prove
 (`semanticPrimitives_pmatch (sem_env_c env) (semanticPrimitives_state_refs s)
  p v ws = Match env1 /\
   evaluate_init_state_ok s /\
   evaluate_init_env_ok s env /\
   evaluate_init_v_ok s v /\
   ALL (evaluate_init_v_ok s) (MAP SND ws) ==>
     ALL (evaluate_init_v_ok s) (MAP SND env1)`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:940-959: a proof *)

(* HOL4 evaluate_initScript.sml:961-964: a proof *)

(* env_ok_extend_dec_env *)
let evaluate_init_env_ok_extend_dec_env = prove
 (`evaluate_init_env_ok s env /\
   evaluate_init_state_ok s /\
   evaluate_init_env_ok s env1 ==>
     evaluate_init_env_ok s (extend_dec_env env1 env)`,
  CHEAT_TAC);;

let env_ok_nsAppend = prove
 (`evaluate_init_env_ok s env /\
   evaluate_init_state_ok s /\
   evaluate_init_env_ok s env1 ==>
     evaluate_init_env_ok s (mk_sem_env (nsAppend (sem_env_v env1)
       (sem_env_v env)) (nsAppend (sem_env_c env1) (sem_env_c env)))`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:986-1019: a proof *)

(* HOL4 evaluate_initScript.sml:1021-1029: a proof *)

(* HOL4 evaluate_initScript.sml:1031-1039: a proof *)

let state_ok_with_next_type_stamp = prove
 (`evaluate_init_state_ok s /\
   evaluate_init_env_ok s env ==>
     (let s' = semanticPrimitives_state_next_type_stamp_fupd (K (extra +
       semanticPrimitives_state_next_type_stamp s)) s in
     evaluate_init_state_ok s' /\
     evaluate_init_env_ok s' env)`,
  CHEAT_TAC);;

let state_ok_with_next_exn_stamp = prove
 (`evaluate_init_state_ok s /\
   evaluate_init_env_ok s env ==>
     (let s' = semanticPrimitives_state_next_exn_stamp_fupd (K (extra +
       semanticPrimitives_state_next_exn_stamp s)) s in
     evaluate_init_state_ok s' /\
     evaluate_init_env_ok s' env)`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:1097-1122: a proof *)

(* HOL4 evaluate_initScript.sml:1124-1127: a proof *)

(* [local] *)
let state_ok_declare_env = prove
 (`evaluate_init_state_ok s ==>
     (!env. declare_env (semanticPrimitives_state_eval_state s) env =
       NONE)`,
  CHEAT_TAC);;

(* HOL4 evaluate_initScript.sml:1136-1139: a proof *)

(* HOL4 evaluate_initScript.sml:1141-1148: a proof *)

(* HOL4 evaluate_initScript.sml:1150-1154: a proof *)

(* HOL4 evaluate_initScript.sml:1156-1178: a proof *)

(* HOL4 evaluate_initScript.sml:1180: a proof *)

(* -------------------------------------------------------------------------
 *  top-level results
 * ------------------------------------------------------------------------- *)

let state_ok_init = prove
 (`evaluate_init_state_ok (semanticPrimitives_state_clock_fupd (K ck)
  (ml_prog_init_state ffi))`,
  CHEAT_TAC);;

let env_ok_init = prove
 (`evaluate_init_env_ok (semanticPrimitives_state_clock_fupd (K ck)
  (ml_prog_init_state ffi)) init_env`,
  CHEAT_TAC);;

let evaluate_decs_init = prove
 (`evaluate_evaluate_decs (semanticPrimitives_state_clock_fupd (K ck)
  (ml_prog_init_state ffi)) init_env decs = (s,Rval env) ==>
   (?fr ft fe.
      fr = FUN_FMAP I (count (LENGTH (semanticPrimitives_state_refs s))) /\
      ft = FUN_FMAP I (count (semanticPrimitives_state_next_type_stamp s))
        /\
      fe = FUN_FMAP I (count (semanticPrimitives_state_next_exn_stamp s)) /\
      evaluate_skip_state_rel (LENGTH (semanticPrimitives_state_refs s)) fr
        ft fe s s /\
      evaluate_skip_env_rel fr ft fe (extend_dec_env env init_env)
                       (extend_dec_env env init_env))`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
