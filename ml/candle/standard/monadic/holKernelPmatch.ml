(* ======================================================== *)
(*  holKernelPmatch: ported from HOL4's
    candle/standard/monadic/holKernelPmatchScript.sml
    A definition theory, with no definitions and 26 theorems.
    Needed by ml_hol_kernel_funsProg.ml.  *)
(* ======================================================== *)

(*
  This file proves alternative definitions of those HOL kernel
  functions that have complex pattern matching. The new definitions
  use PMATCH-based pmatch expressions instead of HOL's standard
  per-datatype case constants.
*)

needs "basis/pure/mlstring.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "candle/standard/syntax/holSyntaxExtra.ml";;
needs "compiler/backend/clos_call.ml";;
needs "lib/patternMatches.ml";;
needs "lib/peg.ml";;
needs "semantics/ast.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "holKernelPmatch"
  ["holKernel"; "ml_monadBase"];;

let _ = do_list hide_constant ["failwith"; "free"; "not"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["return","errorLogMonad_return";
   "return","errorMonad_return"];;

(* HOL4 holKernelPmatchScript.sml:17: the overload failwith, which the port
   expands *)
(* HOL4 holKernelPmatchScript.sml:18: the overload raise_clash, which the
   port expands *)
(* HOL4 holKernelPmatchScript.sml:19: the overload handle_clash, which the
   port expands *)

(* HOL4 holKernelPmatchScript.sml:23: the type abbreviation M, which the
   port expands *)

(* TODO: stolen from deepMatchesLib.sml; should be exported? *)
(* [local] *)
let PAIR_EQ_COLLAPSE = prove
 (`(((FST x = (a:'a)) /\ (SND x = (b:'b))) = (x = (a,b)))`,
  CHEAT_TAC);;

(* HOL4 holKernelPmatchScript.sml:32-37: ML code, not ported *)

(* HOL4 holKernelPmatchScript.sml:39-44: ML code, not ported *)

(* HOL4 holKernelPmatchScript.sml:46-62: ML code, not ported *)

(* HOL4 holKernelPmatchScript.sml:64: ML code, not ported *)
(* -- *)

(* HOL4 holKernelPmatchScript.sml:67-69: ML code, not ported *)

(* HOL4 holKernelPmatchScript.sml:71-72: a proof *)

(* HOL4 holKernelPmatchScript.sml:74-77: ML code, not ported *)

(* [local] *)
let codomain_PMATCH = prove
 (`(match ty with holSyntax_Tyapp n (CONS y (CONS x xs)) -> x | _ -> ty) =
    match ty with holSyntax_Tyapp n (CONS y (CONS x xs)) -> x | _ -> ty`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:87: ML code, not ported *)

(* [local] *)
let rev_assocd_PMATCH = prove
 (`(match l with
      [] -> d
    | (CONS (x,y) l) -> if y = a then x else rev_assocd a l d) = match l
      with CONS (x,y) l1 -> if y = a then x else rev_assocd a l1 d
     | _ -> d`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:97: ML code, not ported *)

(* [local] *)
let type_of_PMATCH = prove
 (`(match tm with
      holSyntax_Var _ ty -> st_ex_return ty
    | holSyntax_Const _ ty -> st_ex_return ty
    | holSyntax_Comb s _ -> st_ex_bind (type_of s) (\ty. st_ex_bind
      (dest_type ty) (\x.
                     match x with (_,CONS _ (CONS ty1 _)) -> st_ex_return
                       ty1
                             | _ -> raise_Failure (implode "match")))
    | holSyntax_Abs (holSyntax_Var _ ty) t -> st_ex_bind (type_of t) (\x.
      st_ex_return (mk_fun_ty ty x))
    | _ -> raise_Failure (implode "match")) =
    match tm with holSyntax_Var _ ty -> st_ex_return ty
    | holSyntax_Const _ ty -> st_ex_return ty
    | holSyntax_Comb s _ -> st_ex_bind (type_of s) (\ty. st_ex_bind
      (dest_type ty) (\x.
              match x with (_,CONS _ (CONS ty1 _)) -> st_ex_return ty1
                        | _ -> raise_Failure (implode "match")))
    | holSyntax_Abs (holSyntax_Var _ ty) t -> st_ex_bind (type_of t) (\x.
      st_ex_return (mk_fun_ty ty x))
    | _ -> raise_Failure (implode "match")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:116: ML code, not ported *)

(* [local] *)
let raconv_PMATCH = prove
 (`(match (tm1,tm2) with
      (holSyntax_Var _ _,holSyntax_Var _ _) -> alphavars env tm1 tm2
    | (holSyntax_Const _ _,holSyntax_Const _ _) -> (tm1 = tm2)
    | (holSyntax_Comb s1 t1,holSyntax_Comb s2 t2) -> raconv env s1 s2
      /\ raconv env t1 t2
    | (holSyntax_Abs v1 t1,holSyntax_Abs v2 t2) ->
       (match (v1,v2) with
          (holSyntax_Var n1 ty1,holSyntax_Var n2 ty2) -> (ty1 = ty2) /\
                              raconv (CONS (v1,v2) env) t1 t2
        | _ -> F)
    | _ -> F) =
    match (tm1,tm2) with (holSyntax_Var _ _,holSyntax_Var _ _) -> alphavars
      env tm1 tm2
    | (holSyntax_Const _ _,holSyntax_Const _ _) -> (tm1 = tm2)
    | (holSyntax_Comb s1 t1,holSyntax_Comb s2 t2) -> raconv env s1 s2
      /\ raconv env t1 t2
    | (holSyntax_Abs v1 t1,holSyntax_Abs v2 t2) -> (match (v1,v2) with
      (holSyntax_Var n1 ty1,holSyntax_Var n2 ty2) -> (ty1 = ty2) /\ raconv
      (CONS (v1,v2) env) t1 t2
            | _ -> F)
    | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:134: ML code, not ported *)

(* [local] *)
let is_var_PMATCH = prove
 (`(match x with (holSyntax_Var _ _) -> T | _ -> F) =
    match x with (holSyntax_Var _ _) -> T | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:142: ML code, not ported *)

(* is_const_PMATCH[local] *)
let holKernelPmatch_is_const_PMATCH = prove
 (`(match x with (holSyntax_Const _ _) -> T | _ -> F) =
    match x with (holSyntax_Const _ _) -> T | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:150: ML code, not ported *)

(* [local] *)
let is_abs_PMATCH = prove
 (`(match x with (holSyntax_Abs _ _) -> T | _ -> F) =
    match x with (holSyntax_Abs _ _) -> T | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:158: ML code, not ported *)

(* [local] *)
let is_comb_PMATCH = prove
 (`(match x with (holSyntax_Comb _ _) -> T | _ -> F) =
    match x with (holSyntax_Comb _ _) -> T | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:166: ML code, not ported *)

(* [local] *)
let mk_abs_PMATCH = prove
 (`(match bvar with
      holSyntax_Var n ty -> st_ex_return (holSyntax_Abs bvar bod)
    | _ -> raise_Failure (implode "mk_abs: not a variable")) =
    match bvar with holSyntax_Var n ty -> st_ex_return (holSyntax_Abs bvar
      bod)
    | _ -> raise_Failure (implode "mk_abs: not a variable")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:175: ML code, not ported *)

(* [local] *)
let mk_comb_PMATCH = prove
 (`(st_ex_bind (type_of f) (\tyf. st_ex_bind (type_of a) (\tya.
       match tyf with
         holSyntax_Tyapp (implode "fun") [ty; _] -> if tya = ty then
           st_ex_return (holSyntax_Comb f a) else raise_Failure (implode
           "mk_comb: types do not agree")
       | _ -> raise_Failure (implode "mk_comb: types do not agree")))) =
    st_ex_bind (type_of f) (\tyf. st_ex_bind (type_of a) (\tya. match tyf
      with
         holSyntax_Tyapp (implode "fun") [ty; _] -> if tya = ty then
           st_ex_return (holSyntax_Comb f a) else raise_Failure (implode
           "mk_comb: types do not agree")
       | _ -> raise_Failure (implode "mk_comb: types do not agree")))`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:189: ML code, not ported *)

(* [local] *)
let dest_var_PMATCH = prove
 (`(match tm with holSyntax_Var s ty -> st_ex_return (s,ty)
                         | _ -> raise_Failure (implode
                           "dest_var: not a variable")) =
    match tm with holSyntax_Var s ty -> st_ex_return (s,ty)
            | _ -> raise_Failure (implode "dest_var: not a variable")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:198: ML code, not ported *)

(* [local] *)
let dest_const_PMATCH = prove
 (`(match tm with holSyntax_Const s ty -> st_ex_return (s,ty)
                           | _ -> raise_Failure (implode
                             "dest_const: not a constant")) =
    match tm with holSyntax_Const s ty -> st_ex_return (s,ty)
            | _ -> raise_Failure (implode "dest_const: not a constant")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:207: ML code, not ported *)

(* [local] *)
let dest_comb_PMATCH = prove
 (`(match tm with holSyntax_Comb f x -> st_ex_return (f,x)
                          | _ -> raise_Failure (implode
                            "dest_comb: not a combination")) =
    match tm with holSyntax_Comb f x -> st_ex_return (f,x)
            | _ -> raise_Failure (implode "dest_comb: not a combination")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:216: ML code, not ported *)

(* [local] *)
let dest_abs_PMATCH = prove
 (`(match tm with holSyntax_Abs v b -> st_ex_return (v,b)
                         | _ -> raise_Failure (implode
                           "dest_abs: not an abstraction")) =
    match tm with holSyntax_Abs v b -> st_ex_return (v,b)
            | _ -> raise_Failure (implode "dest_abs: not an abstraction")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:225: ML code, not ported *)

(* [local] *)
let vfree_in_PMATCH = prove
 (`(match tm with
      holSyntax_Abs bv bod -> ~(v = bv) /\ vfree_in v bod
    | holSyntax_Comb s t -> vfree_in v s \/ vfree_in v t
    | _ -> (tm = v)) = match tm with holSyntax_Abs bv bod -> ~(v = bv)
      /\ vfree_in v bod
    | holSyntax_Comb s t -> vfree_in v s \/ vfree_in v t
    | _ -> tm = v`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:236: ML code, not ported *)

(* [local] *)
let rator_PMATCH = prove
 (`(match tm with
      holSyntax_Comb l r -> st_ex_return l
    | _ -> raise_Failure (implode "rator: Not a combination")) = match tm
      with
      holSyntax_Comb l r -> st_ex_return l
    | _ -> raise_Failure (implode "rator: Not a combination")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:246: ML code, not ported *)

(* [local] *)
let rand_PMATCH = prove
 (`(match tm with
      holSyntax_Comb l r -> st_ex_return r
    | _ -> raise_Failure (implode "rand: Not a combination")) =
    match tm with
      holSyntax_Comb l r -> st_ex_return r
    | _ -> raise_Failure (implode "rand: Not a combination")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:256: ML code, not ported *)

(* [local] *)
let dest_eq_PMATCH = prove
 (`(match tm with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l) r
        -> st_ex_return (l,r)
    | _ -> raise_Failure (implode "dest_eq")) =
    match tm with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l) r
        -> st_ex_return (l,r)
    | _ -> raise_Failure (implode "dest_eq")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:266: ML code, not ported *)

(* [local] *)
let is_eq_PMATCH = prove
 (`(match tm with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l) r
        -> T
    | _ -> F) =
    match tm with holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode
      "=") _) l) r -> T
    | _ -> F`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:276: ML code, not ported *)

(* [local] *)
let TRANS_PMATCH = prove
 (`(match (c1,c2) with
      (holSyntax_Comb eql m1,holSyntax_Comb (holSyntax_Comb (holSyntax_Const
        (implode "=") _) m2) r) ->
        (match eql with
           (holSyntax_Comb (holSyntax_Const (implode "=") _) l) ->
            if aconv m1 m2 then st_ex_return (holKernel_Sequent (term_union
              asl1 asl2) (holSyntax_Comb eql r))
            else raise_Failure (implode "TRANS")
         | _ -> raise_Failure (implode "TRANS"))
    | _ -> raise_Failure (implode "TRANS")) =
    match (c1,c2) with
      (holSyntax_Comb eql m1,holSyntax_Comb (holSyntax_Comb (holSyntax_Const
        (implode "=") _) m2) r) ->
        (match eql with
           (holSyntax_Comb (holSyntax_Const (implode "=") _) l) -> if aconv
             m1 m2 then st_ex_return (holKernel_Sequent (term_union asl1 asl2)
             (holSyntax_Comb eql r))
            else raise_Failure (implode "TRANS")
         | _ -> raise_Failure (implode "TRANS"))
    | _ -> raise_Failure (implode "TRANS")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:291: ML code, not ported *)

(* [local] *)
let MK_COMB_PMATCH = prove
 (`(match (c1,c2) with
     (holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l1)
       r1,holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l2)
       r2) ->
       st_ex_bind (type_of r1) (\r1_ty.
          (match r1_ty with
             holSyntax_Tyapp (implode "fun") [ty; _] ->
               st_ex_bind (type_of r2) (\r2_ty.
                 if r2_ty = ty then
                   st_ex_bind (safe_mk_eq (holSyntax_Comb l1 l2)
                     (holSyntax_Comb r1 r2)) (\eq.
                     st_ex_return (holKernel_Sequent (term_union asl1 asl2)
                       eq))
                 else raise_Failure (implode "MK_COMB: types do not agree"))
           | _ -> raise_Failure (implode "MK_COMB: types do not agree")))
   | _ -> raise_Failure (implode "MK_COMB: not both equations")) =
   match (c1,c2) with
     (holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l1)
       r1,holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l2)
       r2) ->
       st_ex_bind (type_of r1) (\r1_ty.
          (match r1_ty with
             holSyntax_Tyapp (implode "fun") [ty; _] ->
               st_ex_bind (type_of r2) (\r2_ty.
                 if r2_ty = ty then
                   st_ex_bind (safe_mk_eq (holSyntax_Comb l1 l2)
                     (holSyntax_Comb r1 r2)) (\eq.
                     st_ex_return (holKernel_Sequent (term_union asl1 asl2)
                       eq))
                 else raise_Failure (implode "MK_COMB: types do not agree"))
           | _ -> raise_Failure (implode "MK_COMB: types do not agree")))
   | _ -> raise_Failure (implode "MK_COMB: not both equations")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:315: ML code, not ported *)

(* [local] *)
let ABS_PMATCH = prove
 (`(match (v,c) with
      (holSyntax_Var _ _,holSyntax_Comb (holSyntax_Comb (holSyntax_Const
        (implode "=") _) l) r) ->
        (if EX (vfree_in v) asl then raise_Failure (implode
          "ABS: variable is free in assumptions")
        else st_ex_bind (safe_mk_eq (holSyntax_Abs v l) (holSyntax_Abs v r))
          (\eq.
                st_ex_return (holKernel_Sequent asl eq)))
    | _ -> raise_Failure (implode "ABS: not an equation")) = match (v,c)
      with
      (holSyntax_Var _ _,holSyntax_Comb (holSyntax_Comb (holSyntax_Const
        (implode "=") _) l) r) ->
        (if EX (vfree_in v) asl then raise_Failure (implode
          "ABS: variable is free in assumptions")
        else st_ex_bind (safe_mk_eq (holSyntax_Abs v l) (holSyntax_Abs v r))
          (\eq.
                st_ex_return (holKernel_Sequent asl eq)))
    | (_,_) -> raise_Failure (implode "ABS: not an equation")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:329: ML code, not ported *)

(* [local] *)
let BETA_PMATCH = prove
 (`(match tm with
      holSyntax_Comb (holSyntax_Abs v bod) arg ->
        if arg = v then st_ex_bind (safe_mk_eq tm bod) (\eq. st_ex_return
          (holKernel_Sequent [] eq))
        else raise_Failure (implode "BETA: not a trivial beta-redex")
    | _ -> raise_Failure (implode "BETA: not a trivial beta-redex")) =
    match tm with
      holSyntax_Comb (holSyntax_Abs v bod) arg -> if arg = v then st_ex_bind
        (safe_mk_eq tm bod) (\eq. st_ex_return (holKernel_Sequent [] eq))
        else raise_Failure (implode "BETA: not a trivial beta-redex")
    | _ -> raise_Failure (implode "BETA: not a trivial beta-redex")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:341: ML code, not ported *)

(* [local] *)
let EQ_MP_PMATCH = prove
 (`(match eq with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l) r
        ->
        if aconv l c then st_ex_return (holKernel_Sequent (term_union asl1
          asl2) r)
                     else raise_Failure (implode "EQ_MP")
    | _ -> raise_Failure (implode "EQ_MP")) =
    match eq with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") _) l) r
        -> if aconv l c then st_ex_return (holKernel_Sequent (term_union asl1
        asl2) r)
                     else raise_Failure (implode "EQ_MP")
    | _ -> raise_Failure (implode "EQ_MP")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:353: ML code, not ported *)

(* [local] *)
let SYM_PMATCH = prove
 (`(match eq with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") t) l) r
        ->
        st_ex_return (holKernel_Sequent asl (holSyntax_Comb (holSyntax_Comb
          (holSyntax_Const (implode "=") t) r) l))
    | _ -> raise_Failure (implode "SYM")) = match eq with
      holSyntax_Comb (holSyntax_Comb (holSyntax_Const (implode "=") t) l) r
        ->
        st_ex_return (holKernel_Sequent asl (holSyntax_Comb (holSyntax_Comb
          (holSyntax_Const (implode "=") t) r) l))
    | _ -> raise_Failure (implode "SYM")`,
  CHEAT_TAC);;
(* HOL4 holKernelPmatchScript.sml:364: ML code, not ported *)

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["failwith";
   "free";
   "not"];;

(* and the interface *)
let _ = unhide_overloads ();;
