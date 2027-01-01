(* ======================================================== *)
(*  semanticPrimitivesProps: ported from HOL4's
    semantics/proofs/semanticPrimitivesPropsScript.sml
    A proof theory about semanticPrimitives.ml, with 20 definitions
    and 61 theorems.  Needed by 42 files of the port.  *)
(* ======================================================== *)

(*
  Various basic properties of the semantic primitives.
*)

needs "basis/pure/mlstring.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/namespace.ml";;
needs "semantics/proofs/namespaceProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "semanticPrimitivesProps"
  ["ast"; "ffi"; "namespace"; "namespaceProps"; "semanticPrimitives"];;

let _ = do_list hide_constant ["id"];;


let with_same_v = prove
 (`sem_env_v_fupd (K (sem_env_v env))
      (env:'v sem_env) = env`,
  CHEAT_TAC);;
add_simp with_same_v;;

let unchanged_env = prove
 (`!(env:'a sem_env).
   mk_sem_env (sem_env_v env) (sem_env_c env) = env`,
  CHEAT_TAC);;
add_simp unchanged_env;;

(* with_same_clock *)
let semanticPrimitivesProps_with_same_clock = prove
 (`semanticPrimitives_state_clock_fupd (K (semanticPrimitives_state_clock st))
      (st:'ffi semanticPrimitives_state) = st`,
  CHEAT_TAC);;

(* Boolv_11 *)
let semanticPrimitivesProps_Boolv_11 = prove
 (`semanticPrimitives_Boolv b1 = semanticPrimitives_Boolv b2 <=> (b1 = b2)`,
  CHEAT_TAC);;
add_simp semanticPrimitivesProps_Boolv_11;;

let extend_dec_env_assoc = prove
 (`!env1 env2 env3.
    extend_dec_env env1 (extend_dec_env env2 env3) =
    extend_dec_env (extend_dec_env env1 env2) env3`,
  CHEAT_TAC);;
add_simp extend_dec_env_assoc;;

let shift_lookup_def = define_general
  `(shift_lookup Lsl = word_lsl) /\
   (shift_lookup Lsr = word_lsr) /\
   (shift_lookup Asr = word_asr) /\
   (shift_lookup Ror = word_ror)`;;
add_simp shift_lookup_def;;

let do_shift_def = new_definition
  `do_shift sh n x3 x4 =
     match (x3,x4) with
       (ast_W8,ast_Word8 w) -> SOME (ast_Word8 (shift_lookup sh w n))
     | (ast_W64,ast_Word64 w) -> SOME (ast_Word64 (shift_lookup sh w n))
     | (_,_) -> NONE`;;
add_simp do_shift_def;;

(* HOL4 semanticPrimitivesPropsScript.sml:58-75: code that the source has in
   a comment *)

let lit_same_type_refl = prove
 (`!l. lit_same_type l l`,
  CHEAT_TAC);;
add_simp lit_same_type_refl;;

let lit_same_type_sym = prove
 (`!l1 l2. lit_same_type l1 l2 ==> lit_same_type l2 l1`,
  CHEAT_TAC);;

let pmatch_append = prove
 (`(!(cenv:(mlstring,mlstring,num#stamp)namespace) (st:(semanticPrimitives_v
  store_v) list) p v env env' env''.
      (semanticPrimitives_pmatch cenv st p v env = Match env') ==>
      (semanticPrimitives_pmatch cenv st p v (APPEND env env'') = Match
        (APPEND env' env''))) /\
   (!(cenv:(mlstring,mlstring,num#stamp)namespace) (st:(semanticPrimitives_v
     store_v) list) ps v env env' env''.
      (semanticPrimitives_pmatch_list cenv st ps v env = Match env') ==>
      (semanticPrimitives_pmatch_list cenv st ps v (APPEND env env'') =
        Match (APPEND env' env'')))`,
  CHEAT_TAC);;

let pmatch_extend = prove
 (`(!cenv s p v env env' env''.
    semanticPrimitives_pmatch cenv s p v env = Match env' ==>
    (?env''. env' = APPEND env'' env /\ MAP FST env'' = ast_pat_bindings p))
      /\
   (!cenv s ps vs env env' env''.
    semanticPrimitives_pmatch_list cenv s ps vs env = Match env' ==>
    (?env''. env' = APPEND env'' env /\ MAP FST env'' = ast_pats_bindings
      ps))`,
  CHEAT_TAC);;

let pmatch_nsAppend = prove
 (`(!ns st pat v env m ns'.
     (
    semanticPrimitives_pmatch ns st pat v env = No_match ==>
      semanticPrimitives_pmatch (nsAppend ns ns') st pat v env = No_match) /\
     (
    semanticPrimitives_pmatch ns st pat v env = Match m ==>
      semanticPrimitives_pmatch (nsAppend ns ns') st pat v env = Match m)) /\
   (!ns st pats vs env m ns'.
     (
    semanticPrimitives_pmatch_list ns st pats vs env = No_match ==>
      semanticPrimitives_pmatch_list (nsAppend ns ns') st pats vs env =
      No_match) /\
     (
    semanticPrimitives_pmatch_list ns st pats vs env = Match m ==>
      semanticPrimitives_pmatch_list (nsAppend ns ns') st pats vs env = Match
      m))`,
  CHEAT_TAC);;

let pmatch_nsAppend_No_match =
  el 0 (CONJUNCTS (el 0 (CONJUNCTS pmatch_nsAppend)));;
(* HOL4 semanticPrimitivesPropsScript.sml:164: HOL4 computes this statement *)
let pmatch_nsAppend_Match = prove
 (`!(ns:(mlstring,mlstring,num#stamp)namespace) (st:(semanticPrimitives_v
  store_v) list) (pat:ast_pat) (v:semanticPrimitives_v)
  (env:(mlstring#semanticPrimitives_v) list)
  (m:(mlstring#semanticPrimitives_v) list)
  (ns':(mlstring,mlstring,num#stamp)namespace). semanticPrimitives_pmatch ns
  st pat v env = Match m ==> semanticPrimitives_pmatch (nsAppend ns ns') st
  pat v env = Match m`,
  CHEAT_TAC);;

let pmatch_acc = prove
 (`(!envc store p v env env' env2.
     (semanticPrimitives_pmatch envc store p v env = Match env' <=>
      semanticPrimitives_pmatch envc store p v (APPEND env env2) = Match
        (APPEND env' env2)) /\
     (semanticPrimitives_pmatch envc store p v env = No_match <=>
      semanticPrimitives_pmatch envc store p v (APPEND env env2) = No_match)
        /\
     (semanticPrimitives_pmatch envc store p v env = Match_type_error <=>
      semanticPrimitives_pmatch envc store p v (APPEND env env2) =
        Match_type_error)) /\
   (!envc store ps vs env env' env2.
     (semanticPrimitives_pmatch_list envc store ps vs env = Match env' <=>
      semanticPrimitives_pmatch_list envc store ps vs (APPEND env env2) =
        Match (APPEND env' env2)) /\
     (semanticPrimitives_pmatch_list envc store ps vs env = No_match <=>
      semanticPrimitives_pmatch_list envc store ps vs (APPEND env env2) =
        No_match) /\
     (semanticPrimitives_pmatch_list envc store ps vs env = Match_type_error
       <=>
      semanticPrimitives_pmatch_list envc store ps vs (APPEND env env2) =
        Match_type_error))`,
  CHEAT_TAC);;

(* HOL4 semanticPrimitivesPropsScript.sml:194-196: ML code, not ported *)

(* [local] *)
let pair_case_eq = prove
 (`pair_CASE x f = v <=> (?x1 x2. x = (x1,x2) /\ f x1 x2 = v)`,
  CHEAT_TAC);;

(* pair_lam_lem[local] *)
let semanticPrimitivesProps_pair_lam_lem = prove
 (`!f v z. (let (x,y) = z in f x y) = v <=> (?x1 x2. z = (x1,x2) /\ (f x1 x2
  = v))`,
  CHEAT_TAC);;

(* HOL4 semanticPrimitivesPropsScript.sml:211-215: HOL4 computes this
   statement *)
let do_app_cases = prove
 (`semanticPrimitives_do_app ((s:(semanticPrimitives_v store_v) list),(t:'a
  ffi_state)) (op:ast_op) (vs:semanticPrimitives_v list) = SOME
  ((st':(semanticPrimitives_v store_v) list#'a
  ffi_state),(v:(semanticPrimitives_v
  ,semanticPrimitives_v)semanticPrimitives_result)) <=> (?(a:ast_arith)
  (ty:prim_type) (v'1:semanticPrimitives_v+semanticPrimitives_v). op =
  ast_Arith a ty /\ ALL (semanticPrimitives_check_type ty) vs
  /\ semanticPrimitives_do_arith a ty vs = SOME v'1 /\ (match v'1 with
  sum_INL exn -> SOME ((s,t),Rerr (Rraise exn)) | sum_INR res -> SOME
  ((s,t),Rval res)) = SOME (st',v)) \/ (?(ty1:prim_type) (ty2:prim_type)
  (v'''''''':semanticPrimitives_v) (l:semanticPrimitives_v list). op =
  ast_FromTo ty1 ty2 /\ vs = CONS v'''''''' l
  /\ (~(semanticPrimitives_check_type ty1 v'''''''') \/
  (?(v'1:semanticPrimitives_v+semanticPrimitives_v). l = [] /\ do_conversion
  v'''''''' ty1 ty2 = SOME v'1 /\ (match v'1 with sum_INL exn -> SOME
  ((s,t),Rerr (Rraise exn)) | sum_INR res -> SOME ((s,t),Rval res)) = SOME
  (st',v))) /\ semanticPrimitives_check_type ty1 v'''''''') \/
  (?(v50:word_size) (op':ast_shift) (n:num) (v83:lit). op = ast_Shift v50 op'
  n /\ vs = [semanticPrimitives_Litv v83] /\ ((?(w:8 word). v50 = ast_W8
  /\ v83 = ast_Word8 w /\ (s,t) = st' /\ Rval (semanticPrimitives_Litv
  (ast_Word8 (shift8_lookup op' w n))) = v) \/ (?(w':64 word). v50 = ast_W64
  /\ v83 = ast_Word64 w' /\ (s,t) = st' /\ Rval (semanticPrimitives_Litv
  (ast_Word64 (shift64_lookup op' w' n))) = v))) \/
  (?(v1:semanticPrimitives_v) (v2:semanticPrimitives_v) (b:bool). op =
  ast_Equality /\ vs = [v1; v2] /\ semanticPrimitives_do_eq v1 v2 = Eq_val b
  /\ (s,t) = st' /\ Rval (semanticPrimitives_Boolv b) = v) \/
  (?(test:ast_test) (test_ty:prim_type) (v1':semanticPrimitives_v)
  (v2':semanticPrimitives_v) (b:bool). op = ast_Test test test_ty /\ vs =
  [v1'; v2'] /\ semanticPrimitives_do_test test test_ty v1' v2' = Eq_val b
  /\ (s,t) = st' /\ Rval (semanticPrimitives_Boolv b) = v) \/ (?(b:bool)
  (lnum:num) (v':semanticPrimitives_v) (s':(semanticPrimitives_v store_v)
  list). op = ast_Opassign /\ vs = [semanticPrimitives_Loc b lnum; v']
  /\ store_assign lnum (semanticPrimitives_Refv v') s = SOME s' /\ (s',t) =
  st' /\ v = Rval (semanticPrimitives_Conv NONE [])) \/
  (?(v':semanticPrimitives_v) (s':(semanticPrimitives_v store_v) list)
  (n:num). op = ast_Opref /\ vs = [v'] /\ store_alloc
  (semanticPrimitives_Refv v') s = (s',n) /\ (s',t) = st' /\ Rval
  (semanticPrimitives_Loc T n) = v) \/ (?(b':bool) (n':num)
  (v':semanticPrimitives_v). op = ast_Opderef /\ vs = [semanticPrimitives_Loc
  b' n'] /\ store_lookup n' s = SOME (semanticPrimitives_Refv v') /\ (s,t) =
  st' /\ Rval v' = v) \/ (?(v240:semanticPrimitives_v list) (w'':8 word)
  (n'':int). op = ast_Aw8alloc /\ vs = CONS (semanticPrimitives_Litv
  (ast_IntLit n'')) (CONS (semanticPrimitives_Litv (ast_Word8 w'')) v240)
  /\ (~(int_lt n'' (int_of_num (&0))) \/ v240 = [] /\ (s,t) = st' /\ v = Rerr
  (Rraise sub_exn_v)) /\ (int_lt n'' (int_of_num (&0)) \/
  (?(s':(semanticPrimitives_v store_v) list) (lnum:num). v240 = []
  /\ store_alloc (semanticPrimitives_W8array (REPLICATE (num_of_int (abs
  n'')) w'')) s = (s',lnum) /\ (s',t) = st' /\ Rval (semanticPrimitives_Loc T
  lnum) = v))) \/ (?(v352:bool) (lnum':num) (v360:semanticPrimitives_v list)
  (i:int). op = ast_Aw8sub /\ vs = CONS (semanticPrimitives_Loc v352 lnum')
  (CONS (semanticPrimitives_Litv (ast_IntLit i)) v360) /\ (~(int_lt i
  (int_of_num (&0))) \/ (?(ws:(8 word) list). v360 = [] /\ store_lookup lnum'
  s = SOME (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (int_lt i (int_of_num (&0)) \/ (?(ws:(8 word) list). v360 =
  [] /\ store_lookup lnum' s = SOME (semanticPrimitives_W8array ws)
  /\ (~(num_of_int (abs i) >= LENGTH ws) \/ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v)) /\ (num_of_int (abs i) >= LENGTH ws \/ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_Word8 (EL (num_of_int (abs i)) ws))) = v))))
  \/ (?(v432:bool) (n''':num) (ws:(8 word) list). op = ast_Aw8length /\ vs =
  [semanticPrimitives_Loc v432 n'''] /\ store_lookup n''' s = SOME
  (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (int_of_num (LENGTH ws)))) = v) \/
  (?(v468:bool) (lnum''':num) (v480:semanticPrimitives_v list) (w''':8 word)
  (i'':int). op = ast_Aw8update /\ vs = CONS (semanticPrimitives_Loc v468
  lnum''') (CONS (semanticPrimitives_Litv (ast_IntLit i'')) (CONS
  (semanticPrimitives_Litv (ast_Word8 w''')) v480)) /\ (~(int_lt i''
  (int_of_num (&0))) \/ (?(ws:(8 word) list). v480 = [] /\ store_lookup
  lnum''' s = SOME (semanticPrimitives_W8array ws) /\ (s,t) = st' /\ v = Rerr
  (Rraise sub_exn_v))) /\ (int_lt i'' (int_of_num (&0)) \/ (?(ws:(8 word)
  list). v480 = [] /\ store_lookup lnum''' s = SOME
  (semanticPrimitives_W8array ws) /\ (~(num_of_int (abs i'') >= LENGTH ws) \/
  (s,t) = st' /\ v = Rerr (Rraise sub_exn_v)) /\ (num_of_int (abs i'') >=
  LENGTH ws \/ (?(s':(semanticPrimitives_v store_v) list). store_assign
  lnum''' (semanticPrimitives_W8array (LUPDATE w''' (num_of_int (abs i''))
  ws)) s = SOME s' /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE
  [])))))) \/ (?(len:int) (off:int) (str:mlstring). op = ast_CopyStrStr /\ vs
  = [semanticPrimitives_Litv (ast_StrLit str); semanticPrimitives_Litv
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
  (len''':int) (off''':int) (ws:(8 word) list) (ds:(8 word) list). op =
  ast_CopyAw8Aw8 /\ vs = [semanticPrimitives_Loc v1064 src';
  semanticPrimitives_Litv (ast_IntLit off'''); semanticPrimitives_Litv
  (ast_IntLit len'''); semanticPrimitives_Loc v1104 dst';
  semanticPrimitives_Litv (ast_IntLit dstoff')] /\ store_lookup src' s = SOME
  (semanticPrimitives_W8array ws) /\ store_lookup dst' s = SOME
  (semanticPrimitives_W8array ds) /\ (copy_array (ws,off''') len''' (SOME
  (ds,dstoff')) = NONE /\ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v) \/
  (?(ws':(8 word) list) (s':(semanticPrimitives_v store_v) list). copy_array
  (ws,off''') len''' (SOME (ds,dstoff')) = SOME ws' /\ store_assign dst'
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
  (?(v1335:semanticPrimitives_v) (v1340:semanticPrimitives_v list)
  (i'''':int). op = ast_Strsub /\ vs = CONS v1335 (CONS
  (semanticPrimitives_Litv (ast_IntLit i'''')) v1340) /\ (~(int_lt i''''
  (int_of_num (&0))) \/ (?(str'':mlstring). v1335 = semanticPrimitives_Litv
  (ast_StrLit str'') /\ v1340 = [] /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (int_lt i'''' (int_of_num (&0)) \/ (?(str'':mlstring).
  v1335 = semanticPrimitives_Litv (ast_StrLit str'') /\ v1340 = []
  /\ (~(num_of_int (abs i'''') >= strlen str'') \/ (s,t) = st' /\ v = Rerr
  (Rraise sub_exn_v)) /\ (num_of_int (abs i'''') >= strlen str'' \/ (s,t) =
  st' /\ Rval (semanticPrimitives_Litv (ast_Char (EL (num_of_int (abs i''''))
  (explode str'')))) = v)))) \/ (?(str''':mlstring). op = ast_Strlen /\ vs =
  [semanticPrimitives_Litv (ast_StrLit str''')] /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (int_of_num (strlen str''')))) = v) \/
  (?(v''':semanticPrimitives_v) (vs':semanticPrimitives_v list)
  (str:mlstring). op = ast_Strcat /\ vs = [v''']
  /\ semanticPrimitives_v_to_list v''' = SOME vs'
  /\ semanticPrimitives_vs_to_string vs' = SOME str /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_StrLit str)) = v) \/
  (?(v'''':semanticPrimitives_v) (vs':semanticPrimitives_v list). op =
  ast_VfromList /\ vs = [v''''] /\ semanticPrimitives_v_to_list v'''' = SOME
  vs' /\ (s,t) = st' /\ Rval (semanticPrimitives_Vectorv vs') = v) \/
  (?(v1491:semanticPrimitives_v) (v1496:semanticPrimitives_v list)
  (i'''''':int). op = ast_Vsub /\ vs = CONS v1491 (CONS
  (semanticPrimitives_Litv (ast_IntLit i'''''')) v1496) /\ (~(int_lt i''''''
  (int_of_num (&0))) \/ (?(vs':semanticPrimitives_v list). v1491 =
  semanticPrimitives_Vectorv vs' /\ v1496 = [] /\ (s,t) = st' /\ v = Rerr
  (Rraise sub_exn_v))) /\ (int_lt i'''''' (int_of_num (&0)) \/
  (?(vs':semanticPrimitives_v list). v1491 = semanticPrimitives_Vectorv vs'
  /\ v1496 = [] /\ (~(num_of_int (abs i'''''') >= LENGTH vs') \/ (s,t) = st'
  /\ v = Rerr (Rraise sub_exn_v)) /\ (num_of_int (abs i'''''') >= LENGTH vs'
  \/ (s,t) = st' /\ Rval (EL (num_of_int (abs i'''''')) vs') = v)))) \/
  (?(vs'':semanticPrimitives_v list). op = ast_Vlength /\ vs =
  [semanticPrimitives_Vectorv vs''] /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (int_of_num (LENGTH vs'')))) = v) \/
  (?(v''''':semanticPrimitives_v) (v1612:semanticPrimitives_v list)
  (n'''':int). op = ast_Aalloc /\ vs = CONS (semanticPrimitives_Litv
  (ast_IntLit n'''')) (CONS v''''' v1612) /\ (~(int_lt n'''' (int_of_num
  (&0))) \/ v1612 = [] /\ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v))
  /\ (int_lt n'''' (int_of_num (&0)) \/ (?(s':(semanticPrimitives_v store_v)
  list) (lnum:num). v1612 = [] /\ store_alloc (semanticPrimitives_Varray
  (REPLICATE (num_of_int (abs n'''')) v''''')) s = (s',lnum) /\ (s',t) = st'
  /\ Rval (semanticPrimitives_Loc T lnum) = v))) \/
  (?(s':(semanticPrimitives_v store_v) list) (lnum:num). op = ast_AallocEmpty
  /\ vs = [semanticPrimitives_Conv NONE []] /\ store_alloc
  (semanticPrimitives_Varray []) s = (s',lnum) /\ (s',t) = st' /\ Rval
  (semanticPrimitives_Loc T lnum) = v) \/ (?(s':(semanticPrimitives_v
  store_v) list) (lnum:num). op = ast_AallocFixed /\ store_alloc
  (semanticPrimitives_Varray vs) s = (s',lnum) /\ (s',t) = st' /\ Rval
  (semanticPrimitives_Loc T lnum) = v) \/ (?(v1726:bool) (lnum''''':num)
  (v1734:semanticPrimitives_v list) (i''''''':int). op = ast_Asub /\ vs =
  CONS (semanticPrimitives_Loc v1726 lnum''''') (CONS
  (semanticPrimitives_Litv (ast_IntLit i''''''')) v1734) /\ (~(int_lt
  i''''''' (int_of_num (&0))) \/ (?(vs:semanticPrimitives_v list). v1734 = []
  /\ store_lookup lnum''''' s = SOME (semanticPrimitives_Varray vs) /\ (s,t)
  = st' /\ v = Rerr (Rraise sub_exn_v))) /\ (int_lt i''''''' (int_of_num
  (&0)) \/ (?(vs:semanticPrimitives_v list). v1734 = [] /\ store_lookup
  lnum''''' s = SOME (semanticPrimitives_Varray vs) /\ (~(num_of_int (abs
  i''''''') >= LENGTH vs) \/ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v))
  /\ (num_of_int (abs i''''''') >= LENGTH vs \/ (s,t) = st' /\ Rval (EL
  (num_of_int (abs i''''''')) vs) = v)))) \/ (?(v1806:bool) (n''''':num)
  (ws1:semanticPrimitives_v list). op = ast_Alength /\ vs =
  [semanticPrimitives_Loc v1806 n'''''] /\ store_lookup n''''' s = SOME
  (semanticPrimitives_Varray ws1) /\ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_IntLit (int_of_num (LENGTH ws1)))) = v) \/
  (?(v1842:bool) (lnum''''''':num) (v'''''':semanticPrimitives_v)
  (v1854:semanticPrimitives_v list) (i''''''''':int). op = ast_Aupdate /\ vs
  = CONS (semanticPrimitives_Loc v1842 lnum''''''') (CONS
  (semanticPrimitives_Litv (ast_IntLit i''''''''')) (CONS v'''''' v1854))
  /\ (~(int_lt i''''''''' (int_of_num (&0))) \/ (?(vs:semanticPrimitives_v
  list). v1854 = [] /\ store_lookup lnum''''''' s = SOME
  (semanticPrimitives_Varray vs) /\ (s,t) = st' /\ v = Rerr (Rraise
  sub_exn_v))) /\ (int_lt i''''''''' (int_of_num (&0)) \/
  (?(vs:semanticPrimitives_v list). v1854 = [] /\ store_lookup lnum''''''' s
  = SOME (semanticPrimitives_Varray vs) /\ (~(num_of_int (abs i''''''''') >=
  LENGTH vs) \/ (s,t) = st' /\ v = Rerr (Rraise sub_exn_v)) /\ (num_of_int
  (abs i''''''''') >= LENGTH vs \/ (?(s':(semanticPrimitives_v store_v)
  list). store_assign lnum''''''' (semanticPrimitives_Varray (LUPDATE v''''''
  (num_of_int (abs i''''''''')) vs)) s = SOME s' /\ (s',t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])))))) \/ (?(v1906:semanticPrimitives_v
  list) (i''''':int) (vs':semanticPrimitives_v list). op = ast_Vsub_unsafe
  /\ vs = CONS (semanticPrimitives_Vectorv vs') (CONS
  (semanticPrimitives_Litv (ast_IntLit i''''')) v1906) /\ ((~(int_le
  (int_of_num (&0)) i''''') \/ ~(num_of_int i''''' < LENGTH vs')) \/ v1906 =
  [] /\ (s,t) = st' /\ Rval (EL (num_of_int i''''') vs') = v) /\ int_le
  (int_of_num (&0)) i''''' /\ num_of_int i''''' < LENGTH vs') \/
  (?(v2006:bool) (lnum'''''':num) (v2014:semanticPrimitives_v list)
  (i'''''''':int). op = ast_Asub_unsafe /\ vs = CONS (semanticPrimitives_Loc
  v2006 lnum'''''') (CONS (semanticPrimitives_Litv (ast_IntLit i''''''''))
  v2014) /\ ~(int_lt i'''''''' (int_of_num (&0))) /\ (int_lt i''''''''
  (int_of_num (&0)) \/ (?(vs:semanticPrimitives_v list). v2014 = []
  /\ store_lookup lnum'''''' s = SOME (semanticPrimitives_Varray vs)
  /\ ~(num_of_int (abs i'''''''') >= LENGTH vs) /\ (num_of_int (abs
  i'''''''') >= LENGTH vs \/ (s,t) = st' /\ Rval (EL (num_of_int (abs
  i'''''''')) vs) = v)))) \/ (?(v2086:bool) (lnum'''''''':num)
  (v''''''':semanticPrimitives_v) (v2098:semanticPrimitives_v list)
  (i'''''''''':int). op = ast_Aupdate_unsafe /\ vs = CONS
  (semanticPrimitives_Loc v2086 lnum'''''''') (CONS (semanticPrimitives_Litv
  (ast_IntLit i'''''''''')) (CONS v''''''' v2098)) /\ ~(int_lt i''''''''''
  (int_of_num (&0))) /\ (int_lt i'''''''''' (int_of_num (&0)) \/
  (?(vs:semanticPrimitives_v list). v2098 = [] /\ store_lookup lnum'''''''' s
  = SOME (semanticPrimitives_Varray vs) /\ ~(num_of_int (abs i'''''''''') >=
  LENGTH vs) /\ (num_of_int (abs i'''''''''') >= LENGTH vs \/
  (?(s':(semanticPrimitives_v store_v) list). store_assign lnum''''''''
  (semanticPrimitives_Varray (LUPDATE v''''''' (num_of_int (abs i''''''''''))
  vs)) s = SOME s' /\ (s',t) = st' /\ v = Rval (semanticPrimitives_Conv NONE
  [])))))) \/ (?(v2170:bool) (lnum'':num) (v2178:semanticPrimitives_v list)
  (i':int). op = ast_Aw8sub_unsafe /\ vs = CONS (semanticPrimitives_Loc v2170
  lnum'') (CONS (semanticPrimitives_Litv (ast_IntLit i')) v2178) /\ ~(int_lt
  i' (int_of_num (&0))) /\ (int_lt i' (int_of_num (&0)) \/ (?(ws:(8 word)
  list). v2178 = [] /\ store_lookup lnum'' s = SOME
  (semanticPrimitives_W8array ws) /\ ~(num_of_int (abs i') >= LENGTH ws)
  /\ (num_of_int (abs i') >= LENGTH ws \/ (s,t) = st' /\ Rval
  (semanticPrimitives_Litv (ast_Word8 (EL (num_of_int (abs i')) ws))) = v))))
  \/ (?(v2250:bool) (lnum'''':num) (v2262:semanticPrimitives_v list) (w'''':8
  word) (i''':int). op = ast_Aw8update_unsafe /\ vs = CONS
  (semanticPrimitives_Loc v2250 lnum'''') (CONS (semanticPrimitives_Litv
  (ast_IntLit i''')) (CONS (semanticPrimitives_Litv (ast_Word8 w''''))
  v2262)) /\ ~(int_lt i''' (int_of_num (&0))) /\ (int_lt i''' (int_of_num
  (&0)) \/ (?(ws:(8 word) list). v2262 = [] /\ store_lookup lnum'''' s = SOME
  (semanticPrimitives_W8array ws) /\ ~(num_of_int (abs i''') >= LENGTH ws)
  /\ (num_of_int (abs i''') >= LENGTH ws \/ (?(s':(semanticPrimitives_v
  store_v) list). store_assign lnum'''' (semanticPrimitives_W8array (LUPDATE
  w'''' (num_of_int (abs i''')) ws)) s = SOME s' /\ (s',t) = st' /\ v = Rval
  (semanticPrimitives_Conv NONE [])))))) \/ (?(th_op:ast_thunk_op). op =
  ast_ThunkOp th_op /\ semanticPrimitives_thunk_op (s,t) th_op vs = SOME
  (st',v)) \/ (?(x1:semanticPrimitives_v) (x2:semanticPrimitives_v)
  (xs:semanticPrimitives_v list) (ys:semanticPrimitives_v list). op =
  ast_ListAppend /\ vs = [x1; x2] /\ semanticPrimitives_v_to_list x1 = SOME
  xs /\ semanticPrimitives_v_to_list x2 = SOME ys /\ (s,t) = st' /\ Rval
  (semanticPrimitives_list_to_v (APPEND xs ys)) = v) \/ (?(j:int)
  (i''''''''''':int). op = ast_ConfigGC /\ vs = [semanticPrimitives_Litv
  (ast_IntLit i'''''''''''); semanticPrimitives_Litv (ast_IntLit j)] /\ (s,t)
  = st' /\ v = Rval (semanticPrimitives_Conv NONE [])) \/
  (?(n'''''':mlstring) (v2482:bool) (lnum''''''''':num) (conf:mlstring)
  (ws:(8 word) list). op = ast_FFI n'''''' /\ vs = [semanticPrimitives_Litv
  (ast_StrLit conf); semanticPrimitives_Loc v2482 lnum''''''''']
  /\ store_lookup lnum''''''''' s = SOME (semanticPrimitives_W8array ws)
  /\ (match call_FFI t (ffi_ExtCall n'''''') (MAP (n2w o ORD) (explode conf))
  ws with FFI_return t' ws' -> (match store_assign lnum'''''''''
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

let do_opapp_cases = prove
 (`!env' vs v.
    (semanticPrimitives_do_opapp vs = SOME (env',v)) =
   ((?v2 env'' n e.
    (vs = [semanticPrimitives_Closure env'' n e; v2]) /\
    (env' = sem_env_v_fupd (K (nsBind n v2 (sem_env_v env''))) env'') /\ (v
      = e)) \/
   (?v2 env'' funs n' n'' e.
    (vs = [semanticPrimitives_Recclosure env'' funs n'; v2]) /\
    (find_recfun n' funs = SOME (n'',e)) /\
    (ALL_DISTINCT (MAP (\(f,x,e). f) funs)) /\
    (env' = sem_env_v_fupd (K (nsBind n'' v2
      (semanticPrimitives_build_rec_env funs env'' (sem_env_v env'')))) env''
      /\ (v = e))))`,
  CHEAT_TAC);;

let do_app_NONE_ffi = prove
 (`semanticPrimitives_do_app (refs,ffi) op args = NONE ==>
   semanticPrimitives_do_app (refs,ffi') op args = NONE`,
  CHEAT_TAC);;

let do_app_SOME_ffi_same = prove
 (`semanticPrimitives_do_app (refs,ffi) op args = SOME ((refs',ffi),r)
  /\ (!outcome. ~(r = Rerr (Rabort (Rffi_error outcome)))) ==>
   semanticPrimitives_do_app (refs,ffi') op args = SOME ((refs',ffi'),r)`,
  CHEAT_TAC);;

let do_app_ffi_unchanged = prove
 (`!st ffi op vs st' ffi' res.
     (!s. ~(op = ast_FFI s)) /\
     semanticPrimitives_do_app (st,ffi) op vs = SOME ((st',ffi'),res) ==>
       ffi = ffi'`,
  CHEAT_TAC);;

let do_app_ffi_changed = prove
 (`semanticPrimitives_do_app (st,ffi) op vs = SOME ((st',ffi'),res) /\ ~(ffi =
  ffi') ==>
   (?s conf lnum ws ffi_st ws' b.
     op = ast_FFI s /\
     vs = [semanticPrimitives_Litv (ast_StrLit conf); semanticPrimitives_Loc
       b lnum] /\
     store_lookup lnum st = SOME (semanticPrimitives_W8array ws) /\ ~(s =
       (implode "")) /\ ffi_state_oracle
     ffi
        (ffi_ExtCall s) (ffi_state_ffi_state
        ffi)
        (MAP (\c. n2w (ORD c)) (explode conf))
        ws =
     Oracle_return ffi_st ws' /\
     LENGTH ws = LENGTH ws' /\
     st' = LUPDATE (semanticPrimitives_W8array ws') lnum st
       /\ ffi_state_oracle
     ffi' = ffi_state_oracle ffi /\ ffi_state_ffi_state
     ffi' = ffi_st /\ ffi_state_io_events
     ffi' = APPEND (ffi_state_io_events
       ffi)
         [IO_event (ffi_ExtCall s) (MAP (\c. n2w (ORD c)) (explode conf))
                   (ZIP ws ws')])`,
  CHEAT_TAC);;

let do_app_not_timeout = prove
 (`semanticPrimitives_do_app s op vs = SOME (s',Rerr (Rabort a)) ==> ~(a =
  Rtimeout_error)`,
  CHEAT_TAC);;

let do_app_type_error = prove
 (`semanticPrimitives_do_app s op es = SOME (x,Rerr (Rabort a)) ==> x = s`,
  CHEAT_TAC);;

(* [local] *)
let build_rec_env_help_lem = prove
 (`!funs env funs'.
     ITLIST (\(f,x,e) env'. nsBind f (semanticPrimitives_Recclosure env
       funs' f) env') funs env' =
     nsAppend (alist_to_ns (MAP (\(f,n,e).
       (f,semanticPrimitives_Recclosure env funs' f)) funs)) env'`,
  CHEAT_TAC);;

(* Alternate definition for build_rec_env *)
let build_rec_env_merge = prove
 (`!funs funs' env env'.
    semanticPrimitives_build_rec_env funs env env' =
    nsAppend (alist_to_ns (MAP (\(f,n,e). (f,semanticPrimitives_Recclosure
      env funs f)) funs)) env'`,
  CHEAT_TAC);;

let do_con_check_build_conv = prove
 (`!tenvC cn vs l.
    do_con_check tenvC cn l ==> (?v. build_conv tenvC cn vs = SOME v)`,
  CHEAT_TAC);;

let map_error_result_def = define_cases
  `(map_error_result f (Rraise e) = Rraise (f e)) /\
   (map_error_result f (Rabort a) = Rabort a)`;;
add_simp map_error_result_def;;

let map_error_result_Rtype_error = prove
 (`map_error_result f e = (Rabort a) <=> e = Rabort a`,
  CHEAT_TAC);;
add_simp map_error_result_Rtype_error;;

let map_error_result_I = prove
 (`map_error_result I e = e`,
  CHEAT_TAC);;
add_simp map_error_result_I;;

let map_result_def = define_cases
  `(map_result f1 f2 (Rval v) = Rval (f1 v)) /\
   (map_result f1 f2 (Rerr e) = Rerr (map_error_result f2 e))`;;
add_simp map_result_def;;

let map_result_Rval = prove
 (`map_result f1 f2 e = Rval x <=> (?y. e = Rval y /\ x = f1 y)`,
  CHEAT_TAC);;
add_simp map_result_Rval;;

let map_result_Rerr = prove
 (`map_result f1 f2 e = Rerr e' <=> (?a. e = Rerr a /\ map_error_result f2 a
  = e')`,
  CHEAT_TAC);;
add_simp map_result_Rerr;;

let exc_rel_def = new_definition
  `exc_rel R' x2 x3 =
     match (x2,x3) with
       (Rraise v1,Rraise v2) -> R' v1 v2
     | (Rabort a1,Rabort a2) -> a1 = a2
     | (_,_) -> F`;;
add_simp exc_rel_def;;

let exc_rel_raise1 = prove
 (`exc_rel R (Rraise v) e = (?v'. (e = Rraise v') /\ R v v')`,
  CHEAT_TAC);;
add_simp exc_rel_raise1;;
let exc_rel_raise2 = prove
 (`exc_rel R e (Rraise v) = (?v'. (e = Rraise v') /\ R v' v)`,
  CHEAT_TAC);;
add_simp exc_rel_raise2;;
let exc_rel_type_error1 = prove
 (`(exc_rel R (Rabort a) e = (e = Rabort a))`,
  CHEAT_TAC);;
add_simp exc_rel_type_error1;;
let exc_rel_type_error2 = prove
 (`(exc_rel R e (Rabort a) = (e = Rabort a))`,
  CHEAT_TAC);;
add_simp exc_rel_type_error2;;

let exc_rel_refl = prove
 (`(!x. R x x) ==> (!x. exc_rel R x x)`,
  CHEAT_TAC);;
add_simp exc_rel_refl;;

let exc_rel_trans = prove
 (`(!x y z. R x y /\ R y z ==> R x z) ==> (!x y z. exc_rel R x y /\ exc_rel R
  y z ==> exc_rel R x z)`,
  CHEAT_TAC);;

let result_rel_def = new_definition
  `semanticPrimitivesProps_result_rel R1 R2 x3' x4 =
     match (x3',x4) with
       (Rval v1,Rval v2) -> R1 v1 v2
     | (Rerr e1,Rerr e2) -> exc_rel R2 e1 e2
     | (_,_) -> F`;;
add_simp result_rel_def;;

let result_rel_Rval = prove
 (`semanticPrimitivesProps_result_rel R1 R2 (Rval v) r = (?v'. (r = Rval v')
  /\ R1 v v')`,
  CHEAT_TAC);;
add_simp result_rel_Rval;;
let result_rel_Rerr1 = prove
 (`semanticPrimitivesProps_result_rel R1 R2 (Rerr e) r = (?e'. (r = Rerr e')
  /\ exc_rel R2 e e')`,
  CHEAT_TAC);;
add_simp result_rel_Rerr1;;
let result_rel_Rerr2 = prove
 (`semanticPrimitivesProps_result_rel R1 R2 r (Rerr e) = (?e'. (r = Rerr e')
  /\ exc_rel R2 e' e)`,
  CHEAT_TAC);;
add_simp result_rel_Rerr2;;

let result_rel_refl = prove
 (`(!x. R1 x x) /\ (!x. R2 x x) ==> (!x. semanticPrimitivesProps_result_rel
  R1 R2 x x)`,
  CHEAT_TAC);;
add_simp result_rel_refl;;

let result_rel_trans = prove
 (`(!x y z. R1 x y /\ R1 y z ==> R1 x z) /\ (!x y z. R2 x y /\ R2 y z ==> R2
  x z) ==> (!x y z. semanticPrimitivesProps_result_rel R1 R2 x y
  /\ semanticPrimitivesProps_result_rel R1 R2 y z ==>
  semanticPrimitivesProps_result_rel R1 R2 x z)`,
  CHEAT_TAC);;

let every_error_result_def = define_cases
  `(every_error_result P (Rraise e) = P e) /\
   (every_error_result P (Rabort a) = T)`;;
add_simp every_error_result_def;;

let every_result_def = define_cases
  `(every_result P1 P2 (Rval v) = (P1 v)) /\
   (every_result P1 P2 (Rerr e) = (every_error_result P2 e))`;;
add_simp every_result_def;;

let map_sv_def = define_cases
  `(map_sv f (semanticPrimitives_Refv v) = semanticPrimitives_Refv (f v)) /\
   (map_sv _ (semanticPrimitives_W8array w) = (semanticPrimitives_W8array
    w)) /\
   (map_sv f (semanticPrimitives_Varray vs) = (semanticPrimitives_Varray
    (MAP f vs))) /\
   (map_sv f (semanticPrimitives_Thunk m v) = (semanticPrimitives_Thunk m
    (f v)))`;;
add_simp map_sv_def;;

let dest_Refv_def = define_general
  `dest_Refv (semanticPrimitives_Refv v) = v`;;
add_simp dest_Refv_def;;
let is_Refv_def = new_definition
  `is_Refv x1 =
   match x1 with
     semanticPrimitives_Refv _ -> T
   | _ -> F`;;
add_simp is_Refv_def;;

let sv_every_def = new_definition
  `sv_every P x2 =
   match x2 with
     semanticPrimitives_Refv v -> P v
   | semanticPrimitives_Varray vs -> ALL P vs
   | semanticPrimitives_Thunk m v -> P v
   | _ -> T`;;
add_simp sv_every_def;;

let sv_rel_def = new_definition
  `semanticPrimitivesProps_sv_rel R' x2' x3 =
   match (x2',x3) with
     (semanticPrimitives_Refv v1,semanticPrimitives_Refv v2) -> R' v1 v2
   | (semanticPrimitives_W8array w1,semanticPrimitives_W8array w2) -> (w1 =
     w2)
   | (semanticPrimitives_Varray vs1,semanticPrimitives_Varray vs2) -> ALL2
     R' vs1 vs2
   | (semanticPrimitives_Thunk m1 v1,semanticPrimitives_Thunk m2 v2) -> (m1
     = m2 /\ R' v1 v2)
   | (_,_) -> F`;;
add_simp sv_rel_def;;

let sv_rel_refl = prove
 (`!R' x. (!x. R' x x) ==> semanticPrimitivesProps_sv_rel R' x x`,
  CHEAT_TAC);;
add_simp sv_rel_refl;;

let sv_rel_trans = prove
 (`!R'. (!x y z. R' x y /\ R' y z ==> R' x z) ==> (!x y z.
  semanticPrimitivesProps_sv_rel R' x y /\ semanticPrimitivesProps_sv_rel R'
  y z ==> semanticPrimitivesProps_sv_rel R' x z)`,
  CHEAT_TAC);;

let sv_rel_cases = prove
 (`!x y.
    semanticPrimitivesProps_sv_rel R x y <=>
    (?v1 v2. x = semanticPrimitives_Refv v1 /\ y = semanticPrimitives_Refv
      v2 /\ R v1 v2) \/
    (?w. x = semanticPrimitives_W8array w /\ y = semanticPrimitives_W8array
      w) \/
    (?m v1 v2. x = semanticPrimitives_Thunk m v1 /\ y =
      semanticPrimitives_Thunk m v2 /\ R v1 v2) \/
    (?vs1 vs2. x = semanticPrimitives_Varray vs1 /\ y =
      semanticPrimitives_Varray vs2 /\ ALL2 R vs1 vs2)`,
  CHEAT_TAC);;

let sv_rel_O = prove
 (`!R1 R2. semanticPrimitivesProps_sv_rel (O R1 R2) = O
  (semanticPrimitivesProps_sv_rel R1) (semanticPrimitivesProps_sv_rel R2)`,
  CHEAT_TAC);;

let sv_rel_mono = prove
 (`(!x y. P x y ==> Q x y) ==> semanticPrimitivesProps_sv_rel P x y ==>
  semanticPrimitivesProps_sv_rel Q x y`,
  CHEAT_TAC);;

let store_v_vs_def = define_cases
  `(semanticPrimitivesProps_store_v_vs (semanticPrimitives_Refv v) = [v]) /\
   (semanticPrimitivesProps_store_v_vs (semanticPrimitives_Varray vs) = vs) /\
   (semanticPrimitivesProps_store_v_vs (semanticPrimitives_W8array _) = []) /\
   (semanticPrimitivesProps_store_v_vs (semanticPrimitives_Thunk _ v) =
    [v])`;;
add_simp store_v_vs_def;;

let store_vs_def = new_definition
  `store_vs s = FLAT (MAP semanticPrimitivesProps_store_v_vs s)`;;

let EVERY_sv_every_MAP_map_sv = prove
 (`!P f ls. ALL P (MAP f (store_vs ls)) ==> ALL (sv_every P) (MAP (map_sv f)
  ls)`,
  CHEAT_TAC);;

let LIST_REL_store_vs_intro = prove
 (`!P l1 l2. ALL2 (semanticPrimitivesProps_sv_rel P) l1 l2 ==> ALL2 P
  (store_vs l1) (store_vs l2)`,
  CHEAT_TAC);;

let EVERY_sv_every_EVERY_store_vs = prove
 (`!P ls. ALL (sv_every P) ls <=> ALL P (store_vs ls)`,
  CHEAT_TAC);;

let EVERY_store_vs_intro = prove
 (`!P ls. ALL (sv_every P) ls ==> ALL P (store_vs ls)`,
  CHEAT_TAC);;

let map_sv_compose = prove
 (`map_sv f (map_sv g x) = map_sv (f o g) x`,
  CHEAT_TAC);;

let map_match_def = new_definition
  `map_match f x =
     match x with
       Match env -> Match (f env)
     | x -> x`;;
add_simp map_match_def;;

let find_recfun_ALOOKUP = prove
 (`!funs n. find_recfun n funs = ALOOKUP funs n`,
  CHEAT_TAC);;

let find_recfun_el = prove
 (`!f funs x e n.
    ALL_DISTINCT (MAP (\(f,x,e). f) funs) /\
    n < LENGTH funs /\
    EL n funs = (f,x,e) ==>
    find_recfun f funs = SOME (x,e)`,
  CHEAT_TAC);;

let ctors_of_tdef_def = new_definition
  `ctors_of_tdef (_,_,condefs) = MAP FST condefs`;;
add_simp ctors_of_tdef_def;;

let ctors_of_dec_def = new_definition
  `ctors_of_dec x1 =
   match x1 with
     Dtype locs tds -> FLAT (MAP ctors_of_tdef tds)
   | Dexn locs s _ -> [s]
   | _ -> []`;;
add_simp ctors_of_dec_def;;

(* free vars *)

(* the clauses in three quotations: defs is ((varN # varN # exp) list),
   (_)list, (_#_)list and (_#_#_)list; es is (exp list) and (_)list; ls is
   (exp list) and (_)list; pes is ((pat # exp) list), (_)list and (_#_)list,
   which one quotation cannot typecheck *)
let FV_def,FV_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(FV (ast_Raise e) = FV e) /\
    (FV (ast_Handle e pes) = FV e UNION FV_pes pes) /\
    (FV (ast_Lit _) = {}) /\
    (FV (ast_Var id) = {id}) /\
    (FV (ast_Fun x e) = FV e DIFF {Short x}) /\
    (FV (ast_Log _ e1 e2) = FV e1 UNION FV e2) /\
    (FV (ast_If e1 e2 e3) = FV e1 UNION FV e2 UNION FV e3) /\
    (FV (ast_Mat e pes) = FV e UNION FV_pes pes) /\
    (FV (ast_Let xo e b) = FV e UNION (FV b DIFF (match xo with NONE -> {} |
    SOME x -> {Short x}))) /\
    (FV (ast_Tannot e t) = FV e) /\
    (FV (ast_Lannot e l) = FV e) /\
    (FV_list [] = {}) /\
    (FV_pes [] = {}) /\
    (FV_pes (CONS (p,e) pes) =
         (FV e DIFF (IMAGE Short (set_of_list (ast_pat_bindings p))))
             UNION FV_pes pes) /\
    (FV_defs [] = {})`;
   `(FV (ast_Con _ ls) = FV_list ls) /\
    (FV (ast_App _ es) = FV_list es) /\
    (FV_list (CONS e es) = FV e UNION FV_list es)`;
   `(FV (ast_Letrec defs b) = (FV_defs defs UNION FV b) DIFF set_of_list
    (MAP (Short o FST) defs)) /\
    (FV_defs (CONS (_,x,e) defs) =
         (FV e DIFF {Short x}) UNION FV_defs defs)`];;
add_simp FV_def;;

(* HOL4 semanticPrimitivesPropsScript.sml:663: the overload SFV, which the
   port expands *)

let FV_pes_MAP = prove
 (`FV_pes pes = UNIONS (IMAGE (\(p,e). FV e DIFF (IMAGE Short (set_of_list
  (ast_pat_bindings p)))) (set_of_list pes))`,
  CHEAT_TAC);;

let FV_defs_MAP = prove
 (`!ls. FV_defs ls = UNIONS (IMAGE (\(f,x,e). FV e DIFF {Short x})
  (set_of_list ls))`,
  CHEAT_TAC);;

let FV_dec_def = define_general
  `(FV_dec (Dlet locs p e) = FV (ast_Mat e [(p,ast_Lit ARB)])) /\
   (FV_dec (Dletrec locs defs) = FV (ast_Letrec defs (ast_Lit ARB))) /\
   (FV_dec (Dtype _ _) = {}) /\
   (FV_dec (Dtabbrev _ _ _ _) = {}) /\
   (FV_dec (Dexn _ _ _) = {})`;;
add_simp FV_dec_def;;

let nat_to_v_11 = prove
 (`!i j. nat_to_v i = nat_to_v j <=> i = j`,
  CHEAT_TAC);;
add_simp nat_to_v_11;;

let concrete_v_list = prove
 (`!xs. concrete_v_list xs = ALL concrete_v xs`,
  CHEAT_TAC);;
add_simp concrete_v_list;;

let concrete_v_simps = prove
 (`(concrete_v (semanticPrimitives_Litv l) = T) /\
   (concrete_v (semanticPrimitives_Loc b n) = T) /\
   (concrete_v (semanticPrimitives_Conv stmp xs) = ALL concrete_v xs) /\
   (concrete_v (semanticPrimitives_Vectorv xs) = ALL concrete_v xs) /\
   (concrete_v (semanticPrimitives_Env id e) = F) /\
   (concrete_v (semanticPrimitives_Closure e2 nm x) = F) /\
   (concrete_v (semanticPrimitives_Recclosure e3 funs nm2) = F)`,
  CHEAT_TAC);;
add_simp concrete_v_simps;;

let prim_type_cases = prove
 (`!ty.
     ty = ast_BoolT \/
     ty = ast_IntT \/
     ty = ast_CharT \/
     ty = ast_StrT \/
     ty = ast_WordT ast_W8 \/
     ty = ast_WordT ast_W64 \/
     ty = ast_Float64T`,
  CHEAT_TAC);;

let do_conversion_check_type = prove
 (`do_conversion v ty1 ty2 = SOME (INR res) ==>
   semanticPrimitives_check_type ty2 res`,
  CHEAT_TAC);;

let do_arith_check_type = prove
 (`semanticPrimitives_do_arith a ty vs = SOME (INR res) ==>
   semanticPrimitives_check_type ty res`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["id"];;

(* and the interface *)
let _ = unhide_overloads ();;
