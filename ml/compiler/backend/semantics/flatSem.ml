(* ======================================================== *)
(*  flatSem: ported from HOL4's
    compiler/backend/semantics/flatSemScript.sml
    A definition theory, with 40 definitions, 5 datatypes and 10
    theorems.  Needed by 6 files of the port.  *)
(* ======================================================== *)

(*
  The formal semantics of flatLang
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/flatLang.ml";;
needs "lib/lprefix_lub.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;
needs "semantics/evaluate.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/fpSem.ml";;
needs "semantics/proofs/semanticPrimitivesProps.ml";;
needs "semantics/semanticPrimitives.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "flatSem"
  ["evaluate"; "flatLang"; "fpSem"; "semanticPrimitivesProps"];;

(* The values of flatLang differ from source semantic values in that
 * the closures do not carry environments for global definitions.
 *
 * The semantics of flatLang differ from source in that there is no
 * module environment menv, nor are top-level bindings added to the
 * normal env, thus when a closure is created, only locals bindings
 * are put into it. There is a global environment genv, which is just
 * a list of the top-level bindings seen so far, with the older
 * bindings nearer the head. Global variable reference expressions
 * simply index into global environment. Top-level let rec
 * declarations evaluate to closures, rather than to recursive
 * closures, since the recursion can be handled through the genv. The
 * expressions bound to top-level lets must evaluate to a tuple with
 * exactly as many things in it as the number of bindings that the let
 * will bind.
 *)

let flatSem_environment_FIELDS = define_record "flatSem_environment"
  ["v","(mlstring#'v) list"];;

let flatSem_v_INDUCT,flatSem_v_RECURSION = define_datatype
  "flatSem_v =
     flatSem_Litv lit
   | flatSem_Conv ((ctor_id#type_id) option) (flatSem_v list)
   | flatSem_Closure (flatSem_v flatSem_environment) varN flat_exp
   | flatSem_Recclosure (flatSem_v flatSem_environment) ((varN#varN#flat_exp)
       list) varN
   | flatSem_Loc bool num
   | flatSem_Vectorv (flatSem_v list)";;

let install_config_FIELDS = define_record "install_config"
  ["compile","'c->flat_exp list->(word8 list#word64 list#'c) option";
   "compile_oracle","num->'c#flat_exp list"];;

let flatSem_state_FIELDS = define_record "flatSem_state"
  ["clock","num";
   "refs","(flatSem_v store_v) list";
   "ffi","'ffi ffi_state";
   "globals","(flatSem_v option) list";
   (* eval or install mode *)
   "eval_config","'c install_config"];;

(* HOL4 flatSemScript.sml:66: the ML values that the definitions below
   antiquote *)

let list_id_def = new_definition
  `list_id = 1`;;

let flatSem_Boolv_def = new_definition
  `flatSem_Boolv b = flatSem_Conv (SOME ((if b then true_tag else
  false_tag),SOME bool_id)) []`;;

let unitv_def = new_definition
  `Unitv = flatSem_Conv NONE []`;;

let flatSem_bind_exn_v_def = new_definition
  `flatSem_bind_exn_v = flatSem_Conv (SOME (bind_tag,NONE)) []`;;

let flatSem_chr_exn_v_def = new_definition
  `flatSem_chr_exn_v = flatSem_Conv (SOME (chr_tag,NONE)) []`;;

let flatSem_div_exn_v_def = new_definition
  `flatSem_div_exn_v = flatSem_Conv (SOME (div_tag,NONE)) []`;;

let subscript_exn_v_def = new_definition
  `subscript_exn_v = flatSem_Conv (SOME (subscript_tag,NONE)) []`;;

let flatSem_build_rec_env_def = new_definition
  `flatSem_build_rec_env funs cl_env add_to_env =
     ITLIST (\(f,x,e) env'. CONS (f,flatSem_Recclosure cl_env funs f) env')
       funs
       add_to_env`;;

let flatSem_ctor_same_type_def = new_definition
  `flatSem_ctor_same_type x1 x2 =
     match (x1,x2) with
       (SOME (_,t),SOME (_,t')) -> t = t'
     | (NONE,NONE) -> T
     | (_,_) -> F`;;

(* the clauses in two quotations: l1 is lit and num; l2 is lit and num; vs1
   is (v list) and (_)list; vs2 is (v list) and (_)list, which one quotation
   cannot typecheck *)
(* the clauses of do_eq_list overlap -- the last one says Eq_val F
   of the two lists that the first two have already given a value
   -- and HOL4 takes the first that matches, so the port writes
   them as a match, which takes the first arm (see ml/lib/define.ml,
   "A definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
let flatSem_do_eq_def,flatSem_do_eq_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`flatSem_do_eq (flatSem_Litv l1) (flatSem_Litv l2) =
       (if lit_same_type l1 l2 then Eq_val (l1 = l2)
       else Eq_type_error)`;
   `(flatSem_do_eq (flatSem_Loc b1 l1) (flatSem_Loc b2 l2) =
        (if b1 /\ b2 then Eq_val (l1 = l2) else Eq_type_error)) /\
    (flatSem_do_eq (flatSem_Conv cn1 vs1) (flatSem_Conv cn2 vs2) =
       if (cn1 = cn2) /\ (LENGTH vs1 = LENGTH vs2) then
         flatSem_do_eq_list vs1 vs2
       else if flatSem_ctor_same_type cn1 cn2 then
         Eq_val F
       else Eq_type_error) /\
    (flatSem_do_eq (flatSem_Vectorv vs1) (flatSem_Vectorv vs2) =
       if LENGTH vs1 = LENGTH vs2 then
         flatSem_do_eq_list vs1 vs2
       else Eq_val F) /\
    (flatSem_do_eq (flatSem_Closure _ _ _) (flatSem_Closure _ _ _) = Eq_val
    T) /\
    (flatSem_do_eq (flatSem_Closure _ _ _) (flatSem_Recclosure _ _ _) =
    Eq_val T) /\
    (flatSem_do_eq (flatSem_Recclosure _ _ _) (flatSem_Closure _ _ _) =
    Eq_val T) /\
    (flatSem_do_eq (flatSem_Recclosure _ _ _) (flatSem_Recclosure _ _ _) =
    Eq_val T) /\
    (flatSem_do_eq _ _ = Eq_type_error) /\
    (flatSem_do_eq_list x1 x2 =
      match (x1,x2) with
        ([],[]) -> Eq_val T
      | (CONS v1 vs1,CONS v2 vs2) ->
       (match flatSem_do_eq v1 v2 with Eq_type_error -> Eq_type_error
        | Eq_val r ->
          if r then
            flatSem_do_eq_list vs1 vs2
          else Eq_val F)
      | (_,_) -> Eq_val F)`];;

(* Do an application *)
let flatSem_do_opapp_def = new_definition
  `flatSem_do_opapp vs =
   match vs with [flatSem_Closure env n e; v] ->
       SOME (flatSem_environment_v_fupd (\env. CONS (n,v) env) env,e)
     | [flatSem_Recclosure env funs n; v] ->
       if ALL_DISTINCT (MAP FST funs) then
         (match find_recfun n funs with SOME (n,e) -> SOME
           (flatSem_environment_v_fupd (K (CONS (n,v) (flatSem_build_rec_env
           funs env (flatSem_environment_v env)))) env,e)
          | NONE -> NONE)
       else NONE
     | _ -> NONE`;;

make_size "flatSem_v";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let flatSem_v_to_list_def,flatSem_v_to_list_ind = define_wf
  `MEASURE (\x0. flatSem_v_size x0)`
  `flatSem_v_to_list x1' =
     match x1' with
       flatSem_Conv (SOME (cid,tid)) [] ->
      if cid = nil_tag /\ tid = SOME list_id then
        SOME []
      else NONE
     | flatSem_Conv (SOME (cid,tid)) [v1; v2] ->
      if cid = cons_tag /\ tid = SOME list_id then
        (match flatSem_v_to_list v2 with SOME vs -> SOME (CONS v1 vs)
         | NONE -> NONE)
      else NONE
     | _ -> NONE`;;

let flatSem_list_to_v_def,flatSem_list_to_v_ind = define_rec
  `(flatSem_list_to_v [] = flatSem_Conv (SOME (nil_tag,SOME list_id)) []) /\
   (flatSem_list_to_v (CONS x xs) =
        flatSem_Conv (SOME (cons_tag,SOME list_id)) [x;
            flatSem_list_to_v xs])`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let flatSem_v_to_char_list_def,flatSem_v_to_char_list_ind = define_wf
  `MEASURE (\x0. flatSem_v_size x0)`
  `flatSem_v_to_char_list x1 =
     match x1 with
       flatSem_Conv (SOME (cid,tid)) [] ->
     if cid = nil_tag /\ tid = SOME list_id then
       SOME []
     else NONE
     | flatSem_Conv (SOME (cid,tid)) [flatSem_Litv (ast_Char c); v] ->
     if cid = cons_tag /\ tid = SOME list_id then
       (match flatSem_v_to_char_list v with SOME cs -> SOME (CONS c cs)
        | NONE -> NONE)
     else NONE
     | _ -> NONE`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let flatSem_vs_to_string_def,flatSem_vs_to_string_ind = define_wf
  `MEASURE (\x0. flatSem_v_size2 x0)`
  `flatSem_vs_to_string x1' =
     match x1' with
       [] -> SOME (implode "")
     | CONS (flatSem_Litv (ast_StrLit s1)) vs ->
      (match flatSem_vs_to_string vs with SOME s2 -> SOME (strcat s1 s2)
      | _ -> NONE)
     | _ -> NONE`;;

let flatSem_v_to_bytes_def = new_definition
  `flatSem_v_to_bytes lv = some (\ns. flatSem_v_to_list lv = SOME (MAP
  (flatSem_Litv o ast_Word8) ns))`;;

let flatSem_v_to_words_def = new_definition
  `flatSem_v_to_words lv = some (\ns. flatSem_v_to_list lv = SOME (MAP
  (flatSem_Litv o ast_Word64) ns))`;;

let flatSem_check_type_def = new_definition
  `flatSem_check_type x1'' v =
   match x1'' with
     ast_BoolT -> (v = flatSem_Boolv T \/ v = flatSem_Boolv F)
   | ast_IntT -> (?i. v = flatSem_Litv (ast_IntLit i))
   | ast_CharT -> (?c. v = flatSem_Litv (ast_Char c))
   | ast_StrT -> (?s. v = flatSem_Litv (ast_StrLit s))
   | ast_WordT ast_W8 -> (?w. v = flatSem_Litv (ast_Word8 w))
   | ast_WordT ast_W64 -> (?w. v = flatSem_Litv (ast_Word64 w))
   | ast_Float64T -> (?w. v = flatSem_Litv (ast_Float64 w))`;;

let flatSem_dest_Litv_def = new_definition
  `flatSem_dest_Litv x1''' =
   match x1''' with
     flatSem_Litv v -> SOME v
   | _ -> NONE`;;

let flatSem_the_Litv_Float64_def = define_general
  `flatSem_the_Litv_Float64 (flatSem_Litv (ast_Float64 w)) = w`;;

let flatSem_do_test_def = define_cases
  `(flatSem_do_test ast_Equal ty v1 v2 =
      (if flatSem_check_type ty v1 /\ flatSem_check_type ty v2 then
         (if ty = ast_Float64T then Eq_val (fp64_equal
             (flatSem_the_Litv_Float64 v1) (flatSem_the_Litv_Float64 v2))
          else flatSem_do_eq v1 v2)
       else Eq_type_error)) /\
   (flatSem_do_test (ast_Compare cmp) ty v1 v2 =
      (match (ty,flatSem_dest_Litv v1,flatSem_dest_Litv v2) with
          (ast_IntT,SOME (ast_IntLit i),SOME (ast_IntLit j)) -> Eq_val
          (semanticPrimitives_int_cmp cmp i j)
       | (ast_CharT,SOME (ast_Char c),SOME (ast_Char d)) -> Eq_val
           (semanticPrimitives_num_cmp cmp (ORD c) (ORD d))
       | (ast_WordT ast_W8,SOME (ast_Word8 w),SOME (ast_Word8 v)) -> Eq_val
           (semanticPrimitives_num_cmp cmp (w2n w) (w2n v))
       | (ast_Float64T,SOME (ast_Float64 w),SOME (ast_Float64 v)) -> Eq_val
           (fp_cmp cmp w v)
       | (ast_StrT,SOME (ast_StrLit s),SOME (ast_StrLit t)) -> Eq_val
           (str_cmp F cmp s t)
       | _ -> Eq_type_error)) /\
   (flatSem_do_test (ast_AltCompare cmp) ty v1 v2 =
      (match (ty,flatSem_dest_Litv v1,flatSem_dest_Litv v2) with
          (ast_StrT,SOME (ast_StrLit s),SOME (ast_StrLit t)) -> Eq_val (str_cmp
          T cmp s t)
       | _ -> Eq_type_error))`;;

let v_to_flat_def = new_definition
  `v_to_flat x1 =
      match x1 with
        semanticPrimitives_Litv v -> flatSem_Litv v
      | (semanticPrimitives_Conv x y) ->
     (if semanticPrimitives_Conv x y = semanticPrimitives_Boolv T then
       flatSem_Boolv T else
      if semanticPrimitives_Conv x y = semanticPrimitives_Boolv F then
        flatSem_Boolv F else flatSem_Vectorv [])
      | _67 -> flatSem_Vectorv []`;;

let flat_to_v_def = new_definition
  `flat_to_v x1 =
      match x1 with
        flatSem_Litv v -> semanticPrimitives_Litv v
      | (flatSem_Conv x y) ->
     (if flatSem_Conv x y = flatSem_Boolv T then
       semanticPrimitives_Boolv T else
      if flatSem_Conv x y = flatSem_Boolv F then
        semanticPrimitives_Boolv F else
          semanticPrimitives_Vectorv [])
      | _68 -> semanticPrimitives_Vectorv []`;;

let flatSem_dest_thunk_ret_INDUCT,flatSem_dest_thunk_ret_RECURSION =
  define_datatype
  "flatSem_dest_thunk_ret =
     flatSem_BadRef
   | flatSem_NotThunk
   | flatSem_IsThunk thunk_mode flatSem_v";;

let flatSem_dest_thunk_def = new_definition
  `flatSem_dest_thunk vs st =
   match vs with
     [flatSem_Loc b n] ->
     (match store_lookup n st with NONE -> flatSem_BadRef
      | SOME (semanticPrimitives_Thunk Evaluated v) ->
          if b then flatSem_BadRef else flatSem_IsThunk Evaluated v
      | SOME (semanticPrimitives_Thunk NotEvaluated v) ->
          if b then flatSem_BadRef else flatSem_IsThunk NotEvaluated v
      | SOME _ -> flatSem_NotThunk)
   | vs -> flatSem_NotThunk`;;

let flatSem_update_thunk_def = new_definition
  `flatSem_update_thunk x1 st x3 =
   match (x1,x3) with
     ([flatSem_Loc F n],[v]) ->
     (match flatSem_dest_thunk [v] st with flatSem_NotThunk -> store_assign
       n (semanticPrimitives_Thunk Evaluated v) st
      | _ -> NONE)
   | (_,_) -> NONE`;;

let flatSem_bad_thunk_update_def = new_definition
  `flatSem_bad_thunk_update m v refs <=>
     m = Evaluated /\ ~(flatSem_dest_thunk [v] refs = flatSem_NotThunk)`;;

let flatSem_do_app_def = new_definition
  `flatSem_do_app s op (vs:flatSem_v list) =
   match (op,vs) with (flat_Src (ast_Shift wz sh n),[flatSem_Litv w]) ->
       (match do_shift sh n wz w with NONE -> NONE
          | SOME w -> SOME (s,Rval (flatSem_Litv w)))
   | (flat_Src ast_Equality,[v1; v2]) ->
     (match flatSem_do_eq v1 v2 with Eq_type_error -> NONE
      | Eq_val b -> SOME (s,Rval (flatSem_Boolv b)))
   | (flat_Src (ast_Test test test_ty),[v1; v2]) ->
     (match flatSem_do_test test test_ty v1 v2 with Eq_type_error -> NONE
      | Eq_val b -> SOME (s,Rval (flatSem_Boolv b)))
   | (flat_Src (ast_Arith a ty),vs) ->
     (let vs = MAP flat_to_v vs in
        if ALL (semanticPrimitives_check_type ty) vs then
          (match semanticPrimitives_do_arith a ty vs with SOME (INR res) ->
            SOME (s,Rval (v_to_flat res))
           | SOME (INL exn') -> SOME (s,Rerr (Rraise flatSem_div_exn_v))
           | NONE -> NONE)
        else NONE)
   | (flat_Src (ast_FromTo ty1 ty2),[v]) ->
     (let v = flat_to_v v in
        if semanticPrimitives_check_type ty1 v then
          (match do_conversion v ty1 ty2 with SOME (INR res) -> SOME (s,Rval
            (v_to_flat res))
           | SOME (INL exn') -> SOME (s,Rerr (Rraise flatSem_chr_exn_v))
           | NONE -> NONE)
        else NONE)
   | (flat_Src ast_Opassign,[flatSem_Loc _ lnum; v]) ->
     (match store_assign lnum (semanticPrimitives_Refv v)
       (flatSem_state_refs s) with SOME s' -> SOME (flatSem_state_refs_fupd (K
       s') s,Rval Unitv)
      | NONE -> NONE)
   | (flat_Src ast_Opref,[v]) ->
     let (s',n) = (store_alloc (semanticPrimitives_Refv v)
       (flatSem_state_refs s)) in
       SOME (flatSem_state_refs_fupd (K s') s,Rval (flatSem_Loc T n))
   | (flat_Src ast_Aw8alloc,[flatSem_Litv (ast_IntLit n); flatSem_Litv
     (ast_Word8 w)]) ->
     if n < (&0) then
       SOME (s,Rerr (Rraise subscript_exn_v))
     else let (s',lnum) =
         store_alloc (semanticPrimitives_W8array (REPLICATE (num_of_int (abs
           n)) w)) (flatSem_state_refs s) in
         SOME (flatSem_state_refs_fupd (K s') s,Rval (flatSem_Loc T lnum))
   | (flat_Src ast_Aw8sub,[flatSem_Loc _ lnum; flatSem_Litv (ast_IntLit i)])
     ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        if i < (&0) then
          SOME (s,Rerr (Rraise subscript_exn_v))
        else let n = (num_of_int (abs i)) in
            if n >= LENGTH ws then
              SOME (s,Rerr (Rraise subscript_exn_v))
            else SOME (s,Rval (flatSem_Litv (ast_Word8 (EL n ws))))
      | _ -> NONE)
   | (flat_Src ast_Aw8sub_unsafe,[flatSem_Loc _ lnum; flatSem_Litv
     (ast_IntLit i)]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        if i < (&0) then
          NONE
        else let n = (num_of_int (abs i)) in
            if n >= LENGTH ws then
              NONE
            else SOME (s,Rval (flatSem_Litv (ast_Word8 (EL n ws))))
      | _ -> NONE)
   | (flat_Src ast_Aw8length,[flatSem_Loc _ n]) ->
     (match store_lookup n (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        SOME (s,Rval (flatSem_Litv (ast_IntLit (int_of_num (LENGTH ws)))))
      | _ -> NONE)
   | (flat_Src ast_Aw8update,[flatSem_Loc _ lnum; flatSem_Litv (ast_IntLit
     i); flatSem_Litv (ast_Word8 w)]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        (if i < (&0) then
          SOME (s,Rerr (Rraise subscript_exn_v))
        else let n = (num_of_int (abs i)) in
            if n >= LENGTH ws then
              SOME (s,Rerr (Rraise subscript_exn_v))
            else (match store_assign lnum (semanticPrimitives_W8array
              (LUPDATE w n ws)) (flatSem_state_refs s) with NONE -> NONE
               | SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval
                 Unitv)))
      | _ -> NONE)
   | (flat_Src ast_Aw8update_unsafe,[flatSem_Loc _ lnum; flatSem_Litv
     (ast_IntLit i); flatSem_Litv (ast_Word8 w)]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        (if i < (&0) then
          NONE
        else let n = (num_of_int (abs i)) in
            if n >= LENGTH ws then
              NONE
            else (match store_assign lnum (semanticPrimitives_W8array
              (LUPDATE w n ws)) (flatSem_state_refs s) with NONE -> NONE
               | SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval
                 Unitv)))
      | _ -> NONE)
   | (flat_Src ast_CopyStrStr,[flatSem_Litv (ast_StrLit str); flatSem_Litv
     (ast_IntLit off); flatSem_Litv (ast_IntLit len)]) ->
       SOME (s,
       (match copy_array (explode str,off) len NONE with
         NONE -> Rerr (Rraise subscript_exn_v)
       | SOME cs -> Rval (flatSem_Litv (ast_StrLit (implode cs)))))
   | (flat_Src ast_CopyStrAw8,[flatSem_Litv (ast_StrLit str); flatSem_Litv
     (ast_IntLit off); flatSem_Litv (ast_IntLit len);
                   flatSem_Loc _ dst; flatSem_Litv (ast_IntLit dstoff)]) ->
       (match store_lookup dst (flatSem_state_refs s) with
         SOME (semanticPrimitives_W8array ws) ->
           (match copy_array (explode str,off) len (SOME (ws_to_chars
             ws,dstoff)) with
             NONE -> SOME (s,Rerr (Rraise subscript_exn_v))
           | SOME cs ->
             (match store_assign dst (semanticPrimitives_W8array
               (chars_to_ws cs)) (flatSem_state_refs s) with
               SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval Unitv)
             | _ -> NONE))
       | _ -> NONE)
   | (flat_Src ast_CopyAw8Str,[flatSem_Loc _ src; flatSem_Litv (ast_IntLit
     off); flatSem_Litv (ast_IntLit len)]) ->
     (match store_lookup src (flatSem_state_refs s) with
       SOME (semanticPrimitives_W8array ws) ->
       SOME (s,
         (match copy_array (ws,off) len NONE with
           NONE -> Rerr (Rraise subscript_exn_v)
         | SOME ws -> Rval (flatSem_Litv (ast_StrLit (implode (ws_to_chars
           ws))))))
     | _ -> NONE)
   | (flat_Src ast_CopyAw8Aw8,[flatSem_Loc _ src; flatSem_Litv (ast_IntLit
     off); flatSem_Litv (ast_IntLit len);
                   flatSem_Loc _ dst; flatSem_Litv (ast_IntLit dstoff)]) ->
     (match (store_lookup src (flatSem_state_refs s),store_lookup dst
       (flatSem_state_refs s)) with
       (SOME (semanticPrimitives_W8array ws),SOME
         (semanticPrimitives_W8array ds)) ->
         (match copy_array (ws,off) len (SOME (ds,dstoff)) with
           NONE -> SOME (s,Rerr (Rraise subscript_exn_v))
         | SOME ws ->
             (match store_assign dst (semanticPrimitives_W8array ws)
               (flatSem_state_refs s) with
               SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval Unitv)
             | _ -> NONE))
     | _ -> NONE)
   | (flat_Src ast_XorAw8Str_unsafe,[flatSem_Loc _ dst; flatSem_Litv
     (ast_StrLit str_arg)]) ->
     (match store_lookup dst (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ds) ->
          (match xor_bytes (MAP (n2w o ORD) (explode str_arg)) ds with NONE
            -> NONE
           | SOME new_bs ->
               (match store_assign dst (semanticPrimitives_W8array new_bs)
                 (flatSem_state_refs s) with NONE -> NONE
                | SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval
                  Unitv)))
      | _ -> NONE)
   | (flat_Src ast_Implode,[v]) ->
     (match flatSem_v_to_char_list v with SOME ls ->
        SOME (s,Rval (flatSem_Litv (ast_StrLit (implode ls))))
      | NONE -> NONE)
   | (flat_Src ast_Explode,[flatSem_Litv (ast_StrLit str)]) ->
     (SOME (s,Rval (flatSem_list_to_v (MAP (\c. flatSem_Litv (ast_Char c))
       (explode str)))))
   | (flat_Src ast_Strsub,[flatSem_Litv (ast_StrLit str); flatSem_Litv
     (ast_IntLit i)]) ->
     if i < (&0) then
       SOME (s,Rerr (Rraise subscript_exn_v))
     else let n = (num_of_int (abs i)) in
         if n >= strlen str then
           SOME (s,Rerr (Rraise subscript_exn_v))
         else SOME (s,Rval (flatSem_Litv (ast_Char (strsub str n))))
   | (flat_Src ast_Strlen,[flatSem_Litv (ast_StrLit str)]) ->
     SOME (s,Rval (flatSem_Litv (ast_IntLit (int_of_num (strlen str)))))
   | (flat_Src ast_Strcat,[v]) ->
       (match flatSem_v_to_list v with
         SOME vs ->
           (match flatSem_vs_to_string vs with
             SOME str ->
               SOME (s,Rval (flatSem_Litv (ast_StrLit str)))
           | _ -> NONE)
       | _ -> NONE)
   | (flat_Src ast_VfromList,[v]) ->
     (match flatSem_v_to_list v with SOME vs ->
        SOME (s,Rval (flatSem_Vectorv vs))
      | NONE -> NONE)
   | (flat_Src ast_Vsub,[flatSem_Vectorv vs; flatSem_Litv (ast_IntLit i)])
     ->
     if i < (&0) then
       SOME (s,Rerr (Rraise subscript_exn_v))
     else let n = (num_of_int (abs i)) in
         if n >= LENGTH vs then
           SOME (s,Rerr (Rraise subscript_exn_v))
         else SOME (s,Rval (EL n vs))
   | (flat_Src ast_Vsub_unsafe,[flatSem_Vectorv vs; flatSem_Litv (ast_IntLit
     i)]) ->
     if (&0) <= i /\ num_of_int i < LENGTH vs then
       SOME (s,Rval (EL (num_of_int i) vs))
     else NONE
   | (flat_Src ast_Vlength,[flatSem_Vectorv vs]) ->
     SOME (s,Rval (flatSem_Litv (ast_IntLit (int_of_num (LENGTH vs)))))
   | (flat_Src ast_Aalloc,[flatSem_Litv (ast_IntLit n); v]) ->
     if n < (&0) then
       SOME (s,Rerr (Rraise subscript_exn_v))
     else let (s',lnum) =
         store_alloc (semanticPrimitives_Varray (REPLICATE (num_of_int (abs
           n)) v)) (flatSem_state_refs s) in
         SOME (flatSem_state_refs_fupd (K s') s,Rval (flatSem_Loc T lnum))
   | (flat_Src ast_AallocFixed,vs) ->
     let (s',lnum) =
       store_alloc (semanticPrimitives_Varray vs) (flatSem_state_refs s) in
       SOME (flatSem_state_refs_fupd (K s') s,Rval (flatSem_Loc T lnum))
   | (flat_Src ast_Asub,[flatSem_Loc _ lnum; flatSem_Litv (ast_IntLit i)])
     ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_Varray vs) ->
      if i < (&0) then
        SOME (s,Rerr (Rraise subscript_exn_v))
      else let n = (num_of_int (abs i)) in
          if n >= LENGTH vs then
            SOME (s,Rerr (Rraise subscript_exn_v))
          else SOME (s,Rval (EL n vs))
      | _ -> NONE)
   | (flat_Src ast_Asub_unsafe,[flatSem_Loc _ lnum; flatSem_Litv (ast_IntLit
     i)]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_Varray vs) ->
      if i < (&0) then
        NONE
      else let n = (num_of_int (abs i)) in
          if n >= LENGTH vs then
            NONE
          else SOME (s,Rval (EL n vs))
      | _ -> NONE)
   | (flat_Src ast_Alength,[flatSem_Loc _ n]) ->
       (match store_lookup n (flatSem_state_refs s) with SOME
         (semanticPrimitives_Varray ws) ->
          SOME (s,Rval (flatSem_Litv (ast_IntLit (int_of_num (LENGTH ws)))))
        | _ -> NONE)
   | (flat_Src ast_Aupdate,[flatSem_Loc _ lnum; flatSem_Litv (ast_IntLit i);
     v]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_Varray vs) ->
      (if i < (&0) then
        SOME (s,Rerr (Rraise subscript_exn_v))
      else let n = (num_of_int (abs i)) in
          if n >= LENGTH vs then
            SOME (s,Rerr (Rraise subscript_exn_v))
          else (match store_assign lnum (semanticPrimitives_Varray (LUPDATE
            v n vs)) (flatSem_state_refs s) with NONE -> NONE
             | SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval
               Unitv)))
      | _ -> NONE)
   | (flat_Src ast_Aupdate_unsafe,[flatSem_Loc _ lnum; flatSem_Litv
     (ast_IntLit i); v]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_Varray vs) ->
      (if i < (&0) then
        NONE
      else let n = (num_of_int (abs i)) in
          if n >= LENGTH vs then
            NONE
          else (match store_assign lnum (semanticPrimitives_Varray (LUPDATE
            v n vs)) (flatSem_state_refs s) with NONE -> NONE
             | SOME s' -> SOME (flatSem_state_refs_fupd (K s') s,Rval
               Unitv)))
      | _ -> NONE)
   | (flat_Src ast_ListAppend,[x1; x2]) ->
     (match (flatSem_v_to_list x1,flatSem_v_to_list x2) with (SOME xs,SOME
       ys) -> SOME (s,Rval (flatSem_list_to_v (APPEND xs ys)))
      | _ -> NONE)
   | (flat_Src ast_ConfigGC,[flatSem_Litv (ast_IntLit n1); flatSem_Litv
     (ast_IntLit n2)]) ->
        SOME (s,Rval Unitv)
   | (flat_Src (ast_FFI n),[flatSem_Litv (ast_StrLit conf); flatSem_Loc _
     lnum]) ->
     (match store_lookup lnum (flatSem_state_refs s) with SOME
       (semanticPrimitives_W8array ws) ->
        (match call_FFI (flatSem_state_ffi s) (ffi_ExtCall n) (MAP (\c. n2w
          (ORD c)) (explode conf)) ws with FFI_final outcome -> SOME (s,Rerr
          (Rabort (Rffi_error outcome)))
         | FFI_return t' ws' ->
           (match store_assign lnum (semanticPrimitives_W8array ws')
             (flatSem_state_refs s) with SOME s' -> SOME
             (flatSem_state_ffi_fupd (K t') (flatSem_state_refs_fupd (K s')
             s),Rval Unitv)
            | NONE -> NONE))
      | _ -> NONE)
   | (flat_Src ast_Opapp,_) -> NONE
   | (
      // handled specially in evaluate
      flat_Src ast_Eval,_) -> NONE
   | (
      // handled specially in evaluate
      flat_Src (ast_ThunkOp th_op),vs) ->
      (match (th_op,vs) with (AllocThunk m,[v]) ->
           (if flatSem_bad_thunk_update m v (flatSem_state_refs s) then NONE
             else let (r,n) = store_alloc (semanticPrimitives_Thunk m v)
             (flatSem_state_refs s) in
              SOME (flatSem_state_refs_fupd (K r) s,Rval (flatSem_Loc F n)))
       | (UpdateThunk m,[flatSem_Loc F lnum; v]) ->
           (if flatSem_bad_thunk_update m v (flatSem_state_refs s) then NONE
             else match store_assign lnum (semanticPrimitives_Thunk m v)
             (flatSem_state_refs s) with SOME r -> SOME
             (flatSem_state_refs_fupd (K r) s,Rval (flatSem_Conv NONE []))
            | NONE -> NONE)
       | _ -> NONE)
   | (flat_Src _,_) -> NONE
   | (
      // remaining ast ops have no semantics in flatLang
      flat_GlobalVarAlloc n,[]) ->
     SOME (flatSem_state_globals_fupd (K (APPEND (flatSem_state_globals s)
       (REPLICATE n NONE))) s,Rval Unitv)
   | (flat_GlobalVarInit n,[v]) ->
     if n < LENGTH (flatSem_state_globals s) /\ IS_NONE (EL n
       (flatSem_state_globals s)) then
       SOME (flatSem_state_globals_fupd (K (LUPDATE (SOME v) n
         (flatSem_state_globals s))) s,Rval Unitv)
     else NONE
   | (flat_GlobalVarLookup n,[]) ->
     if n < LENGTH (flatSem_state_globals s) /\ IS_SOME (EL n
       (flatSem_state_globals s)) then
       SOME (s,Rval (THE (EL n (flatSem_state_globals s))))
     else NONE
   | (flat_TagLenEq n l,[flatSem_Conv (SOME (tag,_)) xs]) ->
     SOME (s,Rval (flatSem_Boolv (tag = n /\ LENGTH xs = l)))
   | (flat_LenEq l,[flatSem_Conv _ xs]) ->
     SOME (s,Rval (flatSem_Boolv (LENGTH xs = l)))
   | (flat_El n,[flatSem_Conv _ vs]) ->
     (if n < LENGTH vs then SOME (s,Rval (EL n vs)) else NONE)
   | (flat_El n,[flatSem_Loc _ p]) ->
     (if ~(n = 0) then NONE else match store_lookup p (flatSem_state_refs s)
       with SOME (semanticPrimitives_Refv v) -> SOME (s,Rval v)
        | _ -> NONE)
   | (flat_Id,[v1]) ->
     SOME (s,Rval v1)
   | _ -> NONE`;;

let flatSem_do_if_def = new_definition
  `(flatSem_do_if v e1 e2 =
    if v = flatSem_Boolv T then
      SOME e1
    else if v = flatSem_Boolv F then
      SOME e2
    else NONE)`;;

let do_if_either_or = prove
 (`flatSem_do_if v e1 e2 = SOME e ==> e = e1 \/ e = e2`,
  CHEAT_TAC);;

let pmatch_stamps_ok = cake_inductive
  `(
     // exception constructors
     pmatch_stamps_ok (SOME (cn,NONE)) (SOME (cn',NONE)) n_ps n_vs) /\
   (
         // constructors
         ty_id = ty_id' /\ MEM (cn,n_ps) ctor_set /\ MEM (cn',n_vs) ctor_set
           ==> pmatch_stamps_ok (SOME (cn,(SOME (ty_id,ctor_set))))
     (SOME (cn',SOME ty_id')) n_ps n_vs) /\
   (
     // tuples
     n_ps = n_vs ==> pmatch_stamps_ok NONE NONE n_ps n_vs)`;;

(* the clauses in 5 quotations: ps is (pat list) and (_)list; vs is (v list)
   and (_)list, which one quotation cannot typecheck *)
let flatSem_pmatch_def,flatSem_pmatch_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(flatSem_pmatch s (flat_Pvar x) v' bindings =
        (Match (CONS (x,v') bindings))) /\
    (flatSem_pmatch s flat_Pany v' bindings = Match bindings) /\
    (flatSem_pmatch s (flat_Plit l) (flatSem_Litv l') bindings =
        if l = l' then
          Match bindings
        else if lit_same_type l l' then
          No_match
        else Match_type_error)`;
   `flatSem_pmatch s (flat_Pcon stmp ps) (flatSem_Conv stmp' vs) bindings =
        if ~(pmatch_stamps_ok stmp stmp' (LENGTH ps) (LENGTH vs)) then
          Match_type_error
        else if OPTION_MAP FST stmp = OPTION_MAP FST stmp' /\
           LENGTH ps = LENGTH vs then
          flatSem_pmatch_list s ps vs bindings
        else No_match`;
   `(flatSem_pmatch s (flat_Pas p i) v bindings =
        flatSem_pmatch s p v (CONS (i,v) bindings)) /\
    (flatSem_pmatch s (flat_Pref p) (flatSem_Loc _ lnum) bindings =
        match store_lookup lnum (flatSem_state_refs s) with SOME
            (semanticPrimitives_Refv v) -> flatSem_pmatch s p v bindings
        | _ -> Match_type_error) /\
    (flatSem_pmatch _ _ _ bindings = Match_type_error) /\
    (flatSem_pmatch_list s [] [] bindings = Match bindings)`;
   `flatSem_pmatch_list s (CONS p ps) (CONS v vs) bindings =
        match flatSem_pmatch s p v bindings with Match_type_error ->
            Match_type_error
        | Match bindings' -> flatSem_pmatch_list s ps vs bindings'
        | No_match ->
          (match flatSem_pmatch_list s ps vs bindings with Match_type_error
              -> Match_type_error
          | _ -> No_match)`;
   `flatSem_pmatch_list s _ _ bindings = Match_type_error`];;

let pmatch_rows_def,pmatch_rows_ind = define_rec
  `(pmatch_rows [] s v = No_match) /\
   (pmatch_rows (CONS (p,e) pes) s v =
      match flatSem_pmatch s p v [] with Match_type_error ->
          Match_type_error
      | No_match -> pmatch_rows pes s v
      | Match env ->
         (match pmatch_rows pes s v with Match_type_error ->
             Match_type_error
         | _ -> Match (env,p,e)))`;;

let flatSem_dec_clock_def = new_definition
  `flatSem_dec_clock s = flatSem_state_clock_fupd (K (flatSem_state_clock s
  - 1)) s`;;

let flatSem_fix_clock_def = new_definition
  `flatSem_fix_clock s (s1,res) = (flatSem_state_clock_fupd (K (MIN
  (flatSem_state_clock s) (flatSem_state_clock s1))) s1,res)`;;

(* fix_clock_IMP[local] *)
let flatSem_fix_clock_IMP = prove
 (`flatSem_fix_clock s x = (s1,res) ==> flatSem_state_clock s1 <=
  flatSem_state_clock s`,
  CHEAT_TAC);;


let flatSem_do_eval_def = new_definition
  `flatSem_do_eval (vs:flatSem_v list) eval_config =
   (match vs with [v1; v2] ->
       (match (flatSem_v_to_bytes v1,flatSem_v_to_words v2) with (SOME
         bytes,SOME data) ->
          (let (st,decs) = install_config_compile_oracle eval_config 0 in
          let new_oracle = misc_shift_seq 1 (install_config_compile_oracle
            eval_config) in
          (match install_config_compile eval_config st decs with SOME
            (bytes',data',st') ->
             if bytes = bytes' /\ data = data' /\ ~(decs = []) /\
                 FST (new_oracle 0) = st' then
               SOME (decs,install_config_compile_oracle_fupd (K new_oracle)
                 eval_config,Unitv)
             else NONE
           | _ -> NONE))
        | _ -> NONE)
     | _ -> NONE)`;;

let flatSem_AppUnit_def = new_definition
  `flatSem_AppUnit x = flat_App backend_common_None (flat_Src ast_Opapp) [x;
  flat_Con backend_common_None NONE []]`;;

make_size "flat_op";;
make_size "flat_pat";;
make_size "lit";;
make_size "mlstring";;
make_size "tra";;
let flatSem_exp_alt_size_def,flatSem_exp_alt_size_ind = define_rec_clauses
  [`flatSem_exp_alt_size (flat_Raise a0 a1) = 1 + (tra_size a0 +
    flatSem_exp_alt_size a1)`;
   `flatSem_exp_alt_size (flat_Handle a0 a1 a2) =
    1 + (tra_size a0 + (flatSem_exp_alt_size a1 + flatSem_exp3_alt_size
        a2))`;
   `flatSem_exp_alt_size (flat_Lit a0 a1) = 1 + (tra_size a0 + lit_size a1)`;
   `flatSem_exp_alt_size (flat_Con a0 a1 a2) =
    1 +
    (tra_size a0 +
     (option_size (pair_size (\x. x) (option_size (\x. x))) a1 +
      exp6_alt_size a2))`;
   `flatSem_exp_alt_size (flat_Var_local a0 a1) = 1 + (tra_size a0 +
    mlstring_size a1)`;
   `flatSem_exp_alt_size (flat_Fun a0 a1 a2) =
    1 + (mlstring_size a0 + (mlstring_size a1 + flatSem_exp_alt_size
        a2))`;
   `flatSem_exp_alt_size (flat_App a0 a1 a2) =
    1 + (tra_size a0 + (flat_op_size a1 + exp6_alt_size a2)) + (if a1 =
        flat_Src (ast_ThunkOp ForceThunk) then 100 else 0)`;
   `flatSem_exp_alt_size (flat_If a0 a1 a2 a3) =
    1 + (tra_size a0 + (flatSem_exp_alt_size a1 + (flatSem_exp_alt_size
        a2 + flatSem_exp_alt_size a3)))`;
   `flatSem_exp_alt_size (flat_Mat a0 a1 a2) =
    1 + (tra_size a0 + (flatSem_exp_alt_size a1 + flatSem_exp3_alt_size
        a2))`;
   `flatSem_exp_alt_size (flat_Let a0 a1 a2 a3) =
    1 +
    (tra_size a0 +
     (option_size mlstring_size a1 + (flatSem_exp_alt_size a2 +
         flatSem_exp_alt_size a3)))`;
   `flatSem_exp_alt_size (flat_Letrec a0 a1 a2) =
    1 + (mlstring_size a0 + (flatSem_exp1_alt_size a1 +
        flatSem_exp_alt_size a2))`;
   `flatSem_exp1_alt_size [] = 0`;
   `flatSem_exp1_alt_size (CONS a0 a1) = 1 + (flatSem_exp2_alt_size a0 +
    flatSem_exp1_alt_size a1)`;
   `flatSem_exp2_alt_size (a0,a1) = 1 + (mlstring_size a0 + exp4_alt_size
    a1)`;
   `flatSem_exp3_alt_size [] = 0`;
   `flatSem_exp3_alt_size (CONS a0 a1) = 1 + (exp5_alt_size a0 +
    flatSem_exp3_alt_size a1)`;
   `exp4_alt_size (a0,a1) = 1 + (mlstring_size a0 + flatSem_exp_alt_size
    a1)`;
   `exp5_alt_size (a0,a1) = 1 + (flat_pat_size a0 + flatSem_exp_alt_size
    a1)`;
   `exp6_alt_size [] = 0`;
   `exp6_alt_size (CONS a0 a1) = 1 + (flatSem_exp_alt_size a0 +
    exp6_alt_size a1)`];;
add_simp flatSem_exp_alt_size_def;;

let exp6_alt_size = prove
 (`exp6_alt_size xs = LENGTH xs + SUM (MAP flatSem_exp_alt_size xs)`,
  CHEAT_TAC);;

let pmatch_rows_Match_exp_alt_size = prove
 (`!pes s v env e.
     pmatch_rows pes s v = Match (env',p,e) ==>
     flatSem_exp_alt_size e < flatSem_exp3_alt_size pes`,
  CHEAT_TAC);;

let dec_alt_size_def = new_definition
  `dec_alt_size a = 1 + flatSem_exp_alt_size a`;;
add_simp dec_alt_size_def;;

let flatSem_fix_clock_IMP =
  try prove
   (`!s x s1 res. flatSem_fix_clock s x = (s1,res)
                  ==> flatSem_state_clock s1 <= flatSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; flatSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "flatSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "flatSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nflatSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl flatSem_fix_clock_IMP <> `T` then
  cake_term_facts := flatSem_fix_clock_IMP :: (!cake_term_facts);;

(* the clauses in two quotations: funs is ((varN # varN # exp) list) and
   (_#_)list; n is varN and (varN option), which one quotation cannot
   typecheck *)
let flatSem_evaluate_def,flatSem_evaluate_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) ([]:flat_exp list) =
        (s,Rval [])) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) (CONS e1 (CONS e2 es)) =
        match flatSem_fix_clock s (flatSem_evaluate env s [e1]) with
            (s,Rval v) ->
            (match flatSem_evaluate env s (CONS e2 es) with (s,Rval vs) ->
                (s,Rval (CONS (HD v) vs))
             | res -> res)
        | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Lit _ l] = (s,Rval [flatSem_Litv l])) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Raise _ e] =
       match flatSem_evaluate env s [e] with (s,Rval v) -> (s,Rerr (Rraise
           (HD v)))
       | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Handle _ e pes] =
       match flatSem_fix_clock s (flatSem_evaluate env s [e]) with (s,Rerr
           (Rraise v)) ->
           (match pmatch_rows pes s v with Match_type_error -> (s,Rerr
               (Rabort Rtype_error))
            | No_match -> (s,Rerr (Rraise v))
            | Match (env',p',e') ->
               if ALL_DISTINCT (flat_pat_bindings p') then flatSem_evaluate
                   (flatSem_environment_v_fupd (K (APPEND env'
                   (flatSem_environment_v env))) env) s [e']
               else (s,Rerr (Rabort Rtype_error)))
       | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Con _ NONE es] =
        match flatSem_evaluate env s (REVERSE es) with (s,Rval vs) ->
            (s,Rval [flatSem_Conv NONE (REVERSE vs)])
          | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Con _ (SOME cn) es] =
        match flatSem_evaluate env s (REVERSE es) with (s,Rval vs) ->
            (s,Rval [flatSem_Conv (SOME cn) (REVERSE vs)])
          | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Var_local _ n] = (s,
       (match ALOOKUP (flatSem_environment_v env) n with SOME v -> Rval [v]
       | NONE -> Rerr (Rabort Rtype_error)))) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Fun _ n e] = (s,Rval [flatSem_Closure
    env n e])) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_App _ op es] =
       match flatSem_fix_clock s (flatSem_evaluate env s (REVERSE es)) with
           (s,Rval vs) ->
           (if op = flat_Src ast_Opapp then
             (match flatSem_do_opapp (REVERSE vs) with SOME (env',e) ->
                if flatSem_state_clock s = 0 then
                  (s,Rerr (Rabort Rtimeout_error))
                else flatSem_evaluate env' (flatSem_dec_clock s) [e]
              | NONE -> (s,Rerr (Rabort Rtype_error)))
           else if op = flat_Src ast_Eval then
             (match flatSem_do_eval (REVERSE vs) (flatSem_state_eval_config
                 s) with SOME (decs,eval_config,retv) ->
                  (let s = flatSem_state_eval_config_fupd (K eval_config) s
                      in
                  if flatSem_state_clock s = 0 then
                    (s,Rerr (Rabort Rtimeout_error))
                  else (match flatSem_evaluate_decs (flatSem_dec_clock s)
                      decs with (s,NONE) -> (s,Rval [retv])
                   | (s,SOME e) -> (s,Rerr e)))
              | NONE -> (s,Rerr (Rabort Rtype_error)))
           else if op = flat_Src (ast_ThunkOp ForceThunk) then
             (match flatSem_dest_thunk vs (flatSem_state_refs s) with
                 flatSem_BadRef -> (s,Rerr (Rabort Rtype_error))
              | flatSem_NotThunk -> (s,Rerr (Rabort Rtype_error))
              | flatSem_IsThunk Evaluated v -> (s,Rval [v])
              | flatSem_IsThunk NotEvaluated f ->
                 (match flatSem_evaluate (mk_flatSem_environment [((implode
                     "f"),f)]) s
                        [flatSem_AppUnit (flat_Var_local
                            backend_common_None (implode "f"))] with (s,Rval
                            vs2) ->
                      (match flatSem_update_thunk vs (flatSem_state_refs s)
                          vs2 with NONE -> (s,Rerr (Rabort Rtype_error))
                       | SOME refs -> (flatSem_state_refs_fupd (K refs)
                           s,Rval vs2))
                  | (s,Rerr e) -> (s,Rerr e)))
           else (match (flatSem_do_app s op (REVERSE vs)) with NONE ->
               (s,Rerr (Rabort Rtype_error))
             | SOME (s',r) -> (s',list_result r)))
       | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_If _ e1 e2 e3] =
       match flatSem_fix_clock s (flatSem_evaluate env s [e1]) with (s,Rval
           vs) ->
         (match flatSem_do_if (HD vs) e2 e3 with SOME e -> flatSem_evaluate
             env s [e]
          | NONE -> (s,Rerr (Rabort Rtype_error)))
       | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Mat _ e pes] =
       match flatSem_fix_clock s (flatSem_evaluate env s [e]) with (s,Rval
           v) ->
           (match pmatch_rows pes s (HD v) with Match_type_error -> (s,Rerr
               (Rabort Rtype_error))
            | No_match -> (s,Rerr (Rraise flatSem_bind_exn_v))
            | Match (env',p',e') ->
               if ALL_DISTINCT (flat_pat_bindings p') then flatSem_evaluate
                   (flatSem_environment_v_fupd (K (APPEND env'
                   (flatSem_environment_v env))) env) s [e']
               else (s,Rerr (Rabort Rtype_error)))
       | res -> res)`;
   `(flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Let _ n e1 e2] =
       match flatSem_fix_clock s (flatSem_evaluate env s [e1]) with (s,Rval
           vs) -> flatSem_evaluate (flatSem_environment_v_fupd (opt_bind n (HD
           vs)) env) s [e2]
       | res -> res) /\
    (flatSem_evaluate (env:flatSem_v flatSem_environment)
    (s:('c,'ffi)flatSem_state) [flat_Letrec _ funs e] =
       if ALL_DISTINCT (MAP FST funs) then flatSem_evaluate
           (flatSem_environment_v_fupd (K (flatSem_build_rec_env funs env
           (flatSem_environment_v env))) env) s [e]
       else (s,Rerr (Rabort Rtype_error))) /\
    (evaluate_dec (s:('c,'ffi)flatSem_state) e =
       match flatSem_evaluate (mk_flatSem_environment []) s [e] with
           (s,Rval x) ->
         if x = [Unitv] then
           (s,NONE)
         else (s,SOME (Rabort Rtype_error))
       | (s,Rerr e) -> (s,SOME e)) /\
    (flatSem_evaluate_decs (s:('c,'ffi)flatSem_state) [] = (s,NONE)) /\
    (flatSem_evaluate_decs (s:('c,'ffi)flatSem_state) (CONS d ds) =
       match flatSem_fix_clock s (evaluate_dec s d) with (s,NONE) ->
           flatSem_evaluate_decs s ds
       | (s,SOME e) -> (s,SOME e))`];;

(* HOL4 flatSemScript.sml:947-950: ML code, not ported *)

(* HOL4 flatSemScript.sml:952-953: HOL4 computes this statement *)
(* case_eq_thms *)
let flatSem_case_eq_thms = prove
 (`((match (x10:flat_op) with flat_Src y1 -> (f19:ast_op->'a) y1 |
  flat_GlobalVarAlloc y1 -> (f16:num->'a) y1 | flat_GlobalVarInit y1 ->
  (f23:num->'a) y1 | flat_GlobalVarLookup y1 -> (f33:num->'a) y1 |
  flat_TagLenEq y1 y2 -> (f42:num->num->'a) y1 y2 | flat_LenEq y1 ->
  (f52:num->'a) y1 | flat_El y1 -> (f6:num->'a) y1 | flat_Id -> (v2:'a)) =
  (v':'a) <=> (?(o1:ast_op). x10 = flat_Src o1 /\ f19 o1 = v') \/ (?(n:num).
  x10 = flat_GlobalVarAlloc n /\ f16 n = v') \/ (?(n:num). x10 =
  flat_GlobalVarInit n /\ f23 n = v') \/ (?(n:num). x10 =
  flat_GlobalVarLookup n /\ f33 n = v') \/ (?(n:num) (n0:num). x10 =
  flat_TagLenEq n n0 /\ f42 n n0 = v') \/ (?(n:num). x10 = flat_LenEq n
  /\ f52 n = v') \/ (?(n:num). x10 = flat_El n /\ f6 n = v') \/ x10 = flat_Id
  /\ v2 = v') /\ ((match (x9:'a list) with [] -> (v:'b) | (CONS y1 y2) ->
  (f18:'a->'a list->'b) y1 y2) = (v4:'b) <=> x9 = [] /\ v = v4 \/ (?(a1:'a)
  (l1:'a list). x9 = CONS a1 l1 /\ f18 a1 l1 = v4)) /\ ((match (x8:'a option)
  with NONE -> v | SOME y1 -> (f:'a->'b) y1) = v4 <=> x8 = NONE /\ v = v4 \/
  (?(a1:'a). x8 = SOME a1 /\ f a1 = v4)) /\ ((match (x7:flatSem_v) with
  flatSem_Litv y1 -> (f17:lit->'a) y1 | flatSem_Conv y1 y2 -> (f15:(num#num
  option) option->flatSem_v list->'a) y1 y2 | flatSem_Closure y1 y2 y3 ->
  (f22:flatSem_v flatSem_environment->mlstring->flat_exp->'a) y1 y2 y3 |
  flatSem_Recclosure y1 y2 y3 -> (f32:flatSem_v
  flatSem_environment->(mlstring#mlstring#flat_exp) list->mlstring->'a) y1 y2
  y3 | flatSem_Loc y1 y2 -> (f41:bool->num->'a) y1 y2 | flatSem_Vectorv y1 ->
  (f51:flatSem_v list->'a) y1) = v2 <=> (?(l4:lit). x7 = flatSem_Litv l4
  /\ f17 l4 = v2) \/ (?(o':(num#num option) option) (l2:flatSem_v list). x7 =
  flatSem_Conv o' l2 /\ f15 o' l2 = v2) \/ (?(e1:flatSem_v
  flatSem_environment) (m:mlstring) (e0:flat_exp). x7 = flatSem_Closure e1 m
  e0 /\ f22 e1 m e0 = v2) \/ (?(e1:flatSem_v flatSem_environment)
  (l3:(mlstring#mlstring#flat_exp) list) (m:mlstring). x7 =
  flatSem_Recclosure e1 l3 m /\ f32 e1 l3 m = v2) \/ (?(b:bool) (n:num). x7 =
  flatSem_Loc b n /\ f41 b n = v2) \/ (?(l2:flatSem_v list). x7 =
  flatSem_Vectorv l2 /\ f51 l2 = v2)) /\ ((match (x6:'a store_v) with
  semanticPrimitives_Refv y1 -> f y1 | semanticPrimitives_W8array y1 ->
  (f14:(8 word) list->'b) y1 | semanticPrimitives_Varray y1 -> (f21:'a
  list->'b) y1 | semanticPrimitives_Thunk y1 y2 -> (f31:thunk_mode->'a->'b)
  y1 y2) = v <=> (?(a1:'a). x6 = semanticPrimitives_Refv a1 /\ f a1 = v) \/
  (?(l:(8 word) list). x6 = semanticPrimitives_W8array l /\ f14 l = v) \/
  (?(l1:'a list). x6 = semanticPrimitives_Varray l1 /\ f21 l1 = v) \/
  (?(t:thunk_mode) (a1:'a). x6 = semanticPrimitives_Thunk t a1 /\ f31 t a1 =
  v)) /\ ((match (x5:lit) with ast_IntLit y1 -> (f10:int->'a) y1 | ast_Char
  y1 -> (f13:char->'a) y1 | ast_StrLit y1 -> (f2:mlstring->'a) y1 | ast_Word8
  y1 -> (f3:8 word->'a) y1 | ast_Word64 y1 -> (f4:64 word->'a) y1 |
  ast_Float64 y1 -> (f5:64 word->'a) y1) = v2 <=> (?(i:int). x5 = ast_IntLit
  i /\ f10 i = v2) \/ (?(c2:char). x5 = ast_Char c2 /\ f13 c2 = v2) \/
  (?(m:mlstring). x5 = ast_StrLit m /\ f2 m = v2) \/ (?(c1:8 word). x5 =
  ast_Word8 c1 /\ f3 c1 = v2) \/ (?(c:64 word). x5 = ast_Word64 c /\ f4 c =
  v2) \/ (?(c:64 word). x5 = ast_Float64 c /\ f5 c = v2)) /\ ((match
  (x4:eq_result) with Eq_val y1 -> (f9:bool->'a) y1 | Eq_type_error -> v2) =
  v' <=> (?(b:bool). x4 = Eq_val b /\ f9 b = v') \/ x4 = Eq_type_error /\ v2
  = v') /\ ((match (x3:word_size) with ast_W8 -> (v0:'a) | ast_W64 ->
  (v1:'a)) = v2 <=> x3 = ast_W8 /\ v0 = v2 \/ x3 = ast_W64 /\ v1 = v2)
  /\ ((match (x2:('a,'b)semanticPrimitives_result) with Rval y1 ->
  (f8:'a->'c) y1 | Rerr y1 -> (f12:'b error_result->'c) y1) = (v3:'c) <=>
  (?(a1:'a). x2 = Rval a1 /\ f8 a1 = v3) \/ (?(e:'b error_result). x2 = Rerr
  e /\ f12 e = v3)) /\ ((match (x1:'ffi ffi_ffi_result) with FFI_return y1 y2
  -> (f7:'ffi ffi_state->(8 word) list->'a) y1 y2 | FFI_final y1 ->
  (f11:final_event->'a) y1) = v2 <=> (?(f20:'ffi ffi_state) (l:(8 word)
  list). x1 = FFI_return f20 l /\ f7 f20 l = v2) \/ (?(f':final_event). x1 =
  FFI_final f' /\ f11 f' = v2)) /\ ((match (x:'a error_result) with Rraise y1
  -> f y1 | Rabort y1 -> (f1:semanticPrimitives_abort->'b) y1) = v <=>
  (?(a1:'a). x = Rraise a1 /\ f a1 = v) \/ (?(a:semanticPrimitives_abort). x
  = Rabort a /\ f1 a = v))`,
  CHEAT_TAC);;

(* do_app_const *)
let flatSem_do_app_const = prove
 (`flatSem_do_app s op vs = SOME (s',r) ==> flatSem_state_clock s =
  flatSem_state_clock s'`,
  CHEAT_TAC);;

(* evaluate_clock *)
let flatSem_evaluate_clock = prove
 (`(!env (s:('c,'ffi)flatSem_state) e r s2. flatSem_evaluate env s e = (s2,r)
  ==> flatSem_state_clock s2 <= flatSem_state_clock s) /\
   (!(s:('c,'ffi)flatSem_state) e r s2. evaluate_dec s e = (s2,r) ==>
     flatSem_state_clock s2 <= flatSem_state_clock s) /\
   (!(s:('c,'ffi)flatSem_state) e r s2. flatSem_evaluate_decs s e = (s2,r)
     ==> flatSem_state_clock s2 <= flatSem_state_clock s)`,
  CHEAT_TAC);;

(* fix_clock_evaluate *)
let flatSem_fix_clock_evaluate = prove
 (`flatSem_fix_clock s (flatSem_evaluate env s e) = flatSem_evaluate env s e /\
   flatSem_fix_clock s (evaluate_dec s d) = evaluate_dec s d /\
   flatSem_fix_clock s (flatSem_evaluate_decs s ds) =
     flatSem_evaluate_decs s ds`,
  CHEAT_TAC);;

(* [compute,allow_rebind] *)
let flatSem_evaluate_def =
  REWRITE_RULE [flatSem_fix_clock_evaluate] flatSem_evaluate_def;;

(* [allow_rebind] *)
let flatSem_evaluate_ind =
  REWRITE_RULE [flatSem_fix_clock_evaluate] flatSem_evaluate_ind;;

let flatSem_initial_state_def = new_definition
  `flatSem_initial_state ffi k ec =
     (mk_flatSem_state k [] ffi [] ec:('c,'ffi)flatSem_state)`;;

let flatSem_semantics_def = new_definition
  `flatSem_semantics (ec:'c install_config) (ffi:'ffi ffi_state) prog =
     if ?k.
            SND (flatSem_evaluate_decs (flatSem_initial_state ffi k ec)
              prog) = SOME (Rabort Rtype_error) then ffi_Fail
     else match some (\res.
       ?k s r outcome.
         flatSem_evaluate_decs (flatSem_initial_state ffi k ec) prog = (s,r)
           /\
         (match r with SOME (Rabort (Rffi_error e)) -> outcome =
           ffi_FFI_outcome e
          | SOME (Rabort _) -> F
          | _ -> outcome = ffi_Success) /\
         res = ffi_Terminate outcome (ffi_state_io_events (flatSem_state_ffi
           s))) with SOME res -> res
      | NONE ->
        ffi_Diverge
          (build_lprefix_lub
            (IMAGE (\k. fromList (ffi_state_io_events (flatSem_state_ffi
              (FST (flatSem_evaluate_decs (flatSem_initial_state ffi k ec)
                prog)))))
                UNIV))`;;

(* HOL4 flatSemScript.sml:1025-1027: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
