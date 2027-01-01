(* ======================================================== *)
(*  print_thm: ported from HOL4's
    candle/standard/ml_kernel/print_thmScript.sml
    A definition theory, with 12 definitions and 8 theorems.  Needed
    by candle_kernelProg.ml, candle_kernel_vals.ml and
    x64BootstrapProof.ml.  *)
(* ======================================================== *)

(*
  Defines functions for turning a ctxt & thm to a string and back
*)

needs "basis/pure/mlint.ml";;
needs "basis/pure/mlsexp.ml";;
needs "basis/pure/mlstring.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "print_thm"
  ["holKernel"; "mlint"; "mlsexp"; "mlstring"];;

(* encoding into v *)

(* the termination relation that HOL4 gives is
     MEASURE type_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
let ty_to_v_def,ty_to_v_ind = define_guess
  `(ty_to_v (holSyntax_Tyvar s) = Expr [Atom (implode "Tyvar"); Atom s]) /\
   (ty_to_v (holSyntax_Tyapp s tys) = Expr (CONS (Atom (implode "Tyapp"))
    (CONS (Atom s) (MAP ty_to_v tys))))`;;

let term_to_v_def,term_to_v_ind = define_guess
  `(term_to_v (holSyntax_Var s ty) = Expr [Atom (implode "Var"); Atom s;
    ty_to_v ty]) /\
   (term_to_v (holSyntax_Const s ty) = Expr [Atom (implode "Const"); Atom
    s; ty_to_v ty]) /\
   (term_to_v (holSyntax_Comb f x) = Expr [Atom (implode "Comb"); term_to_v
    f; term_to_v x]) /\
   (term_to_v (holSyntax_Abs f x) = Expr [Atom (implode "Abs"); term_to_v
    f; term_to_v x])`;;

let thm_to_v_def = new_definition
  `thm_to_v (holKernel_Sequent ts t) =
     Expr [Atom (implode "Sequent"); Expr (MAP term_to_v ts); term_to_v
       t]`;;

let update_to_v_def = define_cases
  `(update_to_v (ConstSpec xs t) =
      Expr [Atom (implode "ConstSpec");
            Expr (MAP (\(s,t). Expr [Atom s; term_to_v t]) xs);
            term_to_v t]) /\
   (update_to_v (TypeDefn s1 t s2 s3) =
      Expr [Atom (implode "TypeDefn");
            Atom s1; term_to_v t; Atom s2; Atom s3]) /\
   (update_to_v (NewType s n) =
      Expr [Atom (implode "NewType"); Atom s; Atom (num_to_str n)]) /\
   (update_to_v (NewConst s ty) =
      Expr [Atom (implode "NewConst"); Atom s; ty_to_v ty]) /\
   (update_to_v (NewAxiom t) =
      Expr [Atom (implode "NewAxiom"); term_to_v t])`;;

(* decoding from v *)

make_size "mlsexp_sexp";;
let MEM_IMP_sexp_size_LESS = prove
 (`!xs a. MEM a xs ==> mlsexp_sexp_size a < list_size mlsexp_sexp_size xs`,
  CHEAT_TAC);;

let v_to_str_def = new_definition
  `v_to_str (Atom s) = s`;;
add_simp v_to_str_def;;

(* the termination relation that HOL4 gives is
     MEASURE mlsexp_sexp_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 print_thmScript.sml:65-70: the tactic that proves the termination *)
let v_to_ty_def,v_to_ty_ind = define_guess
  `v_to_ty (Expr xs) =
     if HD xs = Atom (implode "Tyvar") then
       holSyntax_Tyvar (v_to_str (EL 1 xs))
     else if LENGTH xs < 2 then ARB else holSyntax_Tyapp (v_to_str (EL 1
       xs)) (MAP v_to_ty (TL (TL xs)))`;;

(* the termination relation that HOL4 gives is
     MEASURE mlsexp_sexp_size
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 print_thmScript.sml:83-86: the tactic that proves the termination *)
let v_to_term_def,v_to_term_ind = define_guess
  `v_to_term (Expr xs) =
     if LENGTH xs < 3 then ARB
     else if HD xs = Atom (implode "Comb") then
       holSyntax_Comb (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
     else if HD xs = Atom (implode "Abs") then
       holSyntax_Abs (v_to_term (EL 1 xs)) (v_to_term (EL 2 xs))
     else if HD xs = Atom (implode "Var") then
       holSyntax_Var (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
     else holSyntax_Const (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))`;;

let v_to_thm_def = new_definition
  `v_to_thm (Expr xs) =
     holKernel_Sequent
       (match EL 1 xs with Expr ys -> MAP v_to_term ys)
       (v_to_term (EL 2 xs))`;;

let v_to_update_def = new_definition
  `v_to_update (Expr xs) =
     if HD xs = Atom (implode "ConstSpec") then
       ConstSpec
         (match EL 1 xs with Expr ys ->
            MAP (\y. match y with Expr zs ->
                      (v_to_str (EL 0 zs),v_to_term (EL 1 zs))) ys)
         (v_to_term (EL 2 xs))
     else if HD xs = Atom (implode "TypeDefn") then
       TypeDefn (v_to_str (EL 1 xs))
                (v_to_term (EL 2 xs))
                (v_to_str (EL 3 xs))
                (v_to_str (EL 4 xs))
     else if HD xs = Atom (implode "NewType") then
       NewType (v_to_str (EL 1 xs)) (THE (fromNatString (v_to_str (EL 2
         xs))))
     else if HD xs = Atom (implode "NewConst") then
       NewConst (v_to_str (EL 1 xs)) (v_to_ty (EL 2 xs))
     else NewAxiom (v_to_term (EL 1 xs))`;;

let ty_to_v_thm = prove
 (`!ty. v_to_ty (ty_to_v ty) = ty`,
  CHEAT_TAC);;
add_simp ty_to_v_thm;;

let term_to_v_thm = prove
 (`!t. v_to_term (term_to_v t) = t`,
  CHEAT_TAC);;
add_simp term_to_v_thm;;

let thm_to_v_thm = prove
 (`!th. v_to_thm (thm_to_v th) = th`,
  CHEAT_TAC);;
add_simp thm_to_v_thm;;

let update_to_v_update = prove
 (`!u. v_to_update (update_to_v u) = u`,
  CHEAT_TAC);;
add_simp update_to_v_update;;

(* main definition *)

let thm_to_string_def = new_definition
  `thm_to_string (ctxt:holSyntax_update list) (th:thm) =
     mlstring_concat
       (APPEND (APPEND (APPEND [(implode (APPEND
         "# The following is a theorem of higher-order logic" "\n\n"))]
        [sexp_to_pretty_string (thm_to_v th)])
        [(implode "\n# which is proved in the following context\n")])
        (FLAT (MAP (\def. [(implode "\n"); sexp_to_pretty_string
          (update_to_v def)]) ctxt)))`;;

(* it has an inverse: *)

(* the termination relation that HOL4 gives is
     MEASURE LENGTH
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 print_thmScript.sml:164-167: the tactic that proves the termination *)
let char_list_to_defs_def,char_list_to_defs_ind = define_guess
  `char_list_to_defs input =
     match mlsexp_parse input with INL _ -> []
     | INR (x,rest) -> CONS (v_to_update x) (char_list_to_defs rest)`;;

let string_to_thm_def = new_definition
  `string_to_thm s =
     let rest = dropWhile (\c. ~(c = (CHR 10))) (explode s) in
     let (th_v,rest) = OUTR (mlsexp_parse rest) in
     let rest = dropWhile (\c. ~(c = (CHR 10))) (TL (TL rest)) in
       (char_list_to_defs rest,v_to_thm th_v)`;;

(* [local] *)
let to_explode = prove
 (`(match s with implode t -> t) = explode s`,
  CHEAT_TAC);;

let string_to_thm_thm_to_string = prove
 (`string_to_thm (thm_to_string ctxt th) = (ctxt,th)`,
  CHEAT_TAC);;

let thm_to_string_injective = prove
 (`thm_to_string ctxt1 th1 = thm_to_string ctxt2 th2 ==>
   ctxt1 = ctxt2 /\ th1 = th2`,
  CHEAT_TAC);;

(* HOL4 print_thmScript.sml:208: ML code, not ported *)

(* HOL4 print_thmScript.sml:210-215: the ML values that the definitions
   below antiquote *)

(* HOL4 print_thmScript.sml:217: the overload Eq, which the port expands *)

(* HOL4 print_thmScript.sml:219-221: the ML values that the definitions
   below antiquote *)

(* HOL4 print_thmScript.sml:223: ML code, not ported *)

(* HOL4 print_thmScript.sml:225-228: the ML values that the definitions
   below antiquote *)

(* HOL4 print_thmScript.sml:230: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
