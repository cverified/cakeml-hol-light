(* ======================================================== *)
(*  camlPtreeConversion: ported from HOL4's
    compiler/parsing/ocaml/camlPtreeConversionScript.sml
    A definition theory, with 109 definitions, 3 datatypes and 6
    theorems.  Needed by caml_parser.ml and caml_parserProg.ml.  *)
(* ======================================================== *)

(*
  A theory for converting OCaml parse trees to abstract syntax.
 *)

needs "basis/CommandLineProof.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/pure/mlprettyprinter.ml";;
needs "basis/pure/mlstring.ml";;
needs "basis/pure/mlvector.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/syntax/holBoolSyntax.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "characteristic/cfApp.ml";;
needs "compiler/backend/closLang.ml";;
needs "compiler/backend/clos_known.ml";;
needs "compiler/backend/db_vars.ml";;
needs "compiler/backend/jsonLang.ml";;
needs "compiler/backend/pattern_matching/pattern_semantics.ml";;
needs "compiler/backend/semantics/wordSem.ml";;
needs "compiler/parsing/cmlPEG.ml";;
needs "compiler/parsing/cmlParse.ml";;
needs "compiler/parsing/lexer_impl.ml";;
needs "compiler/parsing/ocaml/camlPEG.ml";;
needs "compiler/parsing/ocaml/caml_lex.ml";;
needs "lib/binary_ieee.ml";;
needs "lib/grammar.ml";;
needs "lib/location.ml";;
needs "lib/peg.ml";;
needs "lib/pegexec.ml";;
needs "lib/precparser.ml";;
needs "lib/sorting.ml";;
needs "lib/term.ml";;
needs "misc/misc.ml";;
needs "pancake/panLang.ml";;
needs "semantics/ast.ml";;
needs "semantics/cmlPtreeConversion.ml";;
needs "semantics/gram.ml";;
needs "semantics/lexer_fun.ml";;
needs "semantics/namespace.ml";;
needs "semantics/tokens.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "camlPtreeConversion"
  ["ast"; "camlPEG"; "caml_lex"; "cmlParse"; "lexer_impl"; "misc"; "mllist"];;

let _ = do_list hide_constant ["id"; "pmatch"];;
(* HOL4 ancestors outside the port: sum *)

(* HOL4 camlPtreeConversionScript.sml:12-13: an overload that the source
   brings to the front: destResult, written out as pegexec_destResult *)

(* -------------------------------------------------------------------------
 * Sum monad syntax
 * ------------------------------------------------------------------------- *)

let camlPtreeConversion_bind_def = define_cases
  `(camlPtreeConversion_bind (INL e) f = INL e) /\
   (camlPtreeConversion_bind (INR x) f = f x)`;;
add_simp camlPtreeConversion_bind_def;;

let ignore_bind_def = new_definition
  `ignore_bind m1 m2 = camlPtreeConversion_bind m1 (\u. m2)`;;
add_simp ignore_bind_def;;

let choice_def = define_cases
  `(camlPtreeConversion_choice (INL e) b = b) /\
   (camlPtreeConversion_choice (INR x) b = INR x)`;;
add_simp choice_def;;

let camlPtreeConversion_return_def = new_definition
  `camlPtreeConversion_return = INR`;;
add_simp camlPtreeConversion_return_def;;

let camlPtreeConversion_fail_def = new_definition
  `camlPtreeConversion_fail = INL`;;
add_simp camlPtreeConversion_fail_def;;

(* HOL4 camlPtreeConversionScript.sml:43-50: ML code, not ported *)

let mapM_def,mapM_ind = define_guess
  `(camlPtreeConversion_mapM f [] = (camlPtreeConversion_return []:'a+'b
    list)) /\
   (camlPtreeConversion_mapM f (CONS x xs) =
      ((camlPtreeConversion_bind (f x) (\y. camlPtreeConversion_bind
          (camlPtreeConversion_mapM f xs) (\ys.
        camlPtreeConversion_return (CONS y ys)))):'a+'b list))`;;

(* [defncong] *)
let mapM_cong = prove
 (`!xs ys f g.
     xs = ys /\
     (!x. MEM x xs ==> f x = g x) ==>
       (camlPtreeConversion_mapM f xs:'a+'b list) =
         camlPtreeConversion_mapM g ys`,
  CHEAT_TAC);;

let option_def = define_cases
  `(camlPtreeConversion_option NONE = INL (unknown_loc,(implode "option"))) /\
   (camlPtreeConversion_option (SOME x) = INR x)`;;
add_simp option_def;;

let fmap_def = define_cases
  `(camlPtreeConversion_fmap f (INR x) = INR (f x)) /\
   (camlPtreeConversion_fmap f (INL err) = INL err)`;;
add_simp fmap_def;;

(* Builds the n-ary cartesian product of n lists (of any lengths).
 *)

let list_cart_prod_def,list_cart_prod_ind = define_guess
  `(list_cart_prod [] = [[]]) /\
   (list_cart_prod (CONS xs xss) =
      FLAT (MAP (\x. MAP (\y. CONS x y) (list_cart_prod xss)) xs))`;;

(* -------------------------------------------------------------------------
 * Compatibility layer
 * ------------------------------------------------------------------------- *)

(* Resolving precedences and lifting or-patterns to the top at the same time
 * is just too annoying. Until the CakeML syntax supports the latter, we can
 * use this pre-pattern type.
 *
 * Pp_prod and Pp_as correspond to Pp_con NONE and Pp_alias, and are used to
 * trick the precparser into producing n-ary tuples and suffixes (i.e. the
 * as-patterns).
 *)

let ppat_INDUCT,ppat_RECURSION = define_datatype
  "ppat =
     Pp_any
   | Pp_var varN
   | Pp_lit lit
   | Pp_con (((modN,conN)namespace_id) option) (ppat list)
   | Pp_record ((modN,conN)namespace_id) (varN list)
   | Pp_prod (ppat list)
   | Pp_or ppat ppat
   | Pp_tannot ppat ast_t
   | Pp_alias ppat (varN list)
   | Pp_as ppat varN";;

make_size "mlstring";;
make_size "ppat";;
(* the clauses in 7 quotations: a is varN and lit; x is ((modN , conN) id
   option), ((modN , conN) id) and ppat; xs is (ppat list) and (varN list); y
   is ppat, ast_t, (varN list) and varN, which one quotation cannot typecheck
   *)
let ppat_size'_def = define_cases_clauses
  [`(ppat_size' Pp_any = 0) /\
    (ppat_size' (Pp_var a) = 1)`;
   `(ppat_size' (Pp_lit a) = 1) /\
    (ppat_size' (Pp_con x xs) = (1 + list_size ppat_size' xs))`;
   `ppat_size' (Pp_record x xs) = (1 + list_size mlstring_size xs)`;
   `(ppat_size' (Pp_prod xs) = (1 + list_size ppat_size' xs)) /\
    (ppat_size' (Pp_or x y) = (1 + ppat_size' x + ppat_size' y))`;
   `ppat_size' (Pp_tannot x y) = (1 + ppat_size' x)`;
   `ppat_size' (Pp_alias x y) = (1 + ppat_size' x)`;
   `ppat_size' (Pp_as x y) = (1 + ppat_size' x)`];;

(* Convert ppat patterns to CakeML patterns by distributing or-patterns at the
 * top-level (returning a list of patterns).
 *
 * Record patterns don't fit this very well, as there is no syntax for them. To
 * make things simple, we only allow them at the top-level, and this function
 * will bail out if it finds one.
 *)

(* the clauses in two quotations: id is ((modN , conN) id option) and ((modN
   , conN) id); pps is (ppat list) and (_)list, which one quotation cannot
   typecheck *)
(* the termination relation that HOL4 gives is
     MEASURE sum_size ppat_size (list_size ppat_size)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
let ppat_to_pat_def,ppat_to_pat_ind = define_guess_clauses
  [`(ppat_to_pat Pp_any =
      camlPtreeConversion_return [ast_Pany]) /\
    (ppat_to_pat (Pp_var v) =
      camlPtreeConversion_return [ast_Pvar v]) /\
    (ppat_to_pat (Pp_lit l) =
      camlPtreeConversion_return [ast_Plit l]) /\
    (ppat_to_pat (Pp_tannot pp t) =
      camlPtreeConversion_fmap (MAP (\p. ast_Ptannot p t)) (ppat_to_pat
          pp)) /\
    (ppat_to_pat (Pp_con id pps) =
      camlPtreeConversion_bind (ppat_to_pats pps) (\qs.
        camlPtreeConversion_return (MAP (\ps. ast_Pcon id ps)
            (list_cart_prod qs))))`;
   `(ppat_to_pat (Pp_record id fs) =
      camlPtreeConversion_fail (unknown_loc,(implode ""))) /\
    (ppat_to_pat (Pp_prod pps) =
      camlPtreeConversion_bind (ppat_to_pats pps) (\qs.
        camlPtreeConversion_return (MAP (\ps. ast_Pcon NONE ps)
            (list_cart_prod qs)))) /\
    (ppat_to_pat (Pp_alias pp ns) =
      camlPtreeConversion_fmap (MAP (\p. FOLDL ast_Pas p ns))
          (ppat_to_pat pp)) /\
    (ppat_to_pat (Pp_as pp n) =
      camlPtreeConversion_fmap (MAP (\p. ast_Pas p n)) (ppat_to_pat pp)) /\
    (ppat_to_pat (Pp_or p1 p2) =
      camlPtreeConversion_bind (ppat_to_pat p1) (\ps1.
          camlPtreeConversion_bind (ppat_to_pat p2) (\ps2.
        camlPtreeConversion_return (APPEND ps1 ps2)))) /\
    (ppat_to_pats [] = camlPtreeConversion_return []) /\
    (ppat_to_pats (CONS p ps) =
      camlPtreeConversion_bind (ppat_to_pat p) (\p1.
          camlPtreeConversion_bind (ppat_to_pats ps) (\ps1.
        camlPtreeConversion_return (CONS p1 ps1))))`];;

(* Fix some constructor applications that needs to be in CakeML's curried
 * style. These are things from basis and Candle; all new constructors will
 * get tupled arguments.
 *)

let compatCurryP_def = new_definition
  `compatCurryP id pat =
     match id with
       Long mn vn ->
         if mn = (implode "PrettyPrinter") /\ vn = Short (implode "PP_Data")
           then
           match pat with
             Pp_con NONE ps -> Pp_con (SOME id) ps
           | _ -> Pp_con (SOME id) [pat]
         else Pp_con (SOME id) [pat]
     | Short nm ->
         if nm = (implode "Abs") \/ nm = (implode "Var") \/ nm = (implode
           "Const") \/ nm = (implode "Comb") \/
            nm = (implode "Tyapp") \/ nm = (implode "Sequent") \/ nm =
              (implode "Append") then
           match pat with Pp_any -> Pp_con (SOME id) [Pp_any; Pp_any]
           | Pp_con NONE ps -> Pp_con (SOME id) ps
           | _ -> Pp_con (SOME id) [pat]
         else Pp_con (SOME id) [pat]`;;

let compatCurryE_def = new_definition
  `compatCurryE id exp =
     match id with
       Long mn vn ->
         if mn = (implode "PrettyPrinter") /\ vn = Short (implode "PP_Data")
           then
           match exp with
             ast_Con NONE xs -> ast_Con (SOME id) xs
           | _ -> ast_Con (SOME id) [exp]
         else ast_Con (SOME id) [exp]
     | Short nm ->
         if nm = (implode "Abs") \/ nm = (implode "Var") \/ nm = (implode
           "Const") \/ nm = (implode "Comb") \/
            nm = (implode "Tyapp") \/ nm = (implode "Sequent") \/ nm =
              (implode "Append") then
           match exp with
             ast_Con NONE xs -> ast_Con (SOME id) xs
           | _ -> ast_Con (SOME id) [exp]
         else if nm = (implode "Ref") then
           ast_App ast_Opref [exp]
         else ast_Con (SOME id) [exp]`;;

(* Rename some constructors from basis that Candle needs (but otherwise cannot
 * parse).
 *)

let compatCons_def = new_definition
  `compatCons cn =
     if cn = (implode "Bad_file_name") then (implode "BadFileName")
     else if cn = (implode "Pp_data") then (implode "PP_Data")
     else cn`;;

(* Rename some module names from basis that Candle needs (but otherwise cannot
 * parse).
 *)

let compatModName_def = new_definition
  `compatModName mn =
     if mn = (implode "Text_io") then (implode "TextIO")
     else if mn = (implode "Pretty_printer") then (implode "PrettyPrinter")
     else if mn = (implode "Command_line") then (implode "CommandLine")
     else if mn = (implode "Word8_array") then (implode "Word8Array")
     else mn`;;

(* -------------------------------------------------------------------------
 * Parse tree conversion
 * ------------------------------------------------------------------------- *)

(* HOL4 camlPtreeConversionScript.sml:264: the overload psize, which the
   port expands *)

(* HOL4 camlPtreeConversionScript.sml:266: the overload p1size, which the
   port expands *)

make_size "parsetree";;
(* [local] *)
let parsetree_size_lemma = prove
 (`p1size = list_size (parsetree_size (K 0) (K 0) (K 0))`,
  CHEAT_TAC);;

let camlPtreeConversion_destLf_def = define_cases
  `(camlPtreeConversion_destLf (Lf x) = camlPtreeConversion_return x) /\
   (camlPtreeConversion_destLf (Nd (nterm,locs) _) =
    camlPtreeConversion_fail (locs,(implode "destLf")))`;;

let expect_tok_def = new_definition
  `expect_tok symb (token:caml_lex_token) =
     camlPtreeConversion_bind (camlPtreeConversion_destLf symb) (\lf.
       camlPtreeConversion_bind (camlPtreeConversion_option (grammar_destTOK
       lf)) (\tk.
       if tk = token then
         camlPtreeConversion_return tk
       else camlPtreeConversion_fail (SND lf,(implode
         "Unexpected token"))))`;;

let path_to_ns_def,path_to_ns_ind = define_guess
  `path_to_ns locs x2 =
   match x2 with
     [] -> camlPtreeConversion_fail (locs,(implode "Empty path"))
   | [i] -> camlPtreeConversion_return (Short i)
   | CONS m ms ->
     camlPtreeConversion_bind (path_to_ns locs ms) (\id.
       camlPtreeConversion_return (Long m id))`;;

let ptree_Ident_def = define_cases
  `(ptree_Ident (Lf (_,locs)) = camlPtreeConversion_fail (locs,(implode
    "Expected ident non-terminal"))) /\
   (ptree_Ident (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nIdent then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_option (destIdent tk)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nIdent"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected ident non-terminal")))`;;

(* Returns a (function) name corresponding to the operator.
 *)

let camlPtreeConversion_ptree_Op_def = define_cases
  `(camlPtreeConversion_ptree_Op (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected operator non-terminal"))) /\
   (camlPtreeConversion_ptree_Op (Nd (nterm,locs) args) =
      match args with
        [arg] ->
          camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
              camlPtreeConversion_bind (camlPtreeConversion_option
              (grammar_destTOK lf)) (\tk.
            if nterm = INL camlPEG_nShiftOp then
              if tk = caml_lex_LslT then
                camlPtreeConversion_return (implode "lsl")
              else if tk = caml_lex_LsrT then
                camlPtreeConversion_return (implode "lsr")
              else if tk = caml_lex_AsrT then
                camlPtreeConversion_return (implode "asr")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nShiftOp"))
            else if nterm = INL camlPEG_nMultOp then
              if tk = caml_lex_StarT then
                camlPtreeConversion_return (implode "*")
              else if tk = caml_lex_ModT then
                camlPtreeConversion_return (implode "mod")
              else if tk = caml_lex_LandT then
                camlPtreeConversion_return (implode "land")
              else if tk = caml_lex_LorT then
                camlPtreeConversion_return (implode "lor")
              else if tk = caml_lex_LxorT then
                camlPtreeConversion_return (implode "lxor")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nMultOp"))
            else if nterm = INL camlPEG_nAddOp then
              if tk = caml_lex_PlusT then
                camlPtreeConversion_return (implode "+")
              else if tk = caml_lex_MinusT then
                camlPtreeConversion_return (implode "-")
              else if tk = caml_lex_MinusFT then
                camlPtreeConversion_return (implode "-.")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nAddOp"))
            else if nterm = INL camlPEG_nRelOp then
              if tk = caml_lex_LessT then
                camlPtreeConversion_return (implode "<")
              else if tk = caml_lex_GreaterT then
                camlPtreeConversion_return (implode ">")
              else if tk = caml_lex_EqualT then
                camlPtreeConversion_return (implode "=")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nRelOp"))
            else if nterm = INL camlPEG_nAndOp then
              if tk = caml_lex_AndalsoT then
                camlPtreeConversion_return (implode "&&")
              else if tk = caml_lex_AmpT then
                camlPtreeConversion_return (implode "&")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nAndOp"))
            else if nterm = INL camlPEG_nOrOp then
              if tk = caml_lex_OrelseT then
                camlPtreeConversion_return (implode "||")
              else if tk = caml_lex_OrT then
                camlPtreeConversion_return (implode "|")
              else if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nOrOp"))
            else if nterm = INL camlPEG_nHolInfixOp then
              if tk = caml_lex_FuncompT then
                camlPtreeConversion_return (implode "o")
              else if tk = caml_lex_F_FT then
                camlPtreeConversion_return (implode "F_F")
              else if tk = caml_lex_THEN_T then
                camlPtreeConversion_return (implode "THEN")
              else if tk = caml_lex_THENC_T then
                camlPtreeConversion_return (implode "THENC")
              else if tk = caml_lex_THENL_T then
                camlPtreeConversion_return (implode "THENL")
              else if tk = caml_lex_THEN_TCL_T then
                camlPtreeConversion_return (implode "THEN_TCL")
              else if tk = caml_lex_ORELSE_T then
                camlPtreeConversion_return (implode "ORELSE")
              else if tk = caml_lex_ORELSEC_T then
                camlPtreeConversion_return (implode "ORELSEC")
              else if tk = caml_lex_ORELSE_TCL_T then
                camlPtreeConversion_return (implode "ORELSE_TCL")
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nHolInfixOp"))
            else if nterm = INL camlPEG_nCatOp then
              if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nCatOp"))
            else if nterm = INL camlPEG_nPrefixOp then
              if caml_lex_isSymbol tk then
                let s = THE (destSymbol tk) in
                  camlPtreeConversion_return s
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nPrefixOp"))
            else if nterm = INL camlPEG_nAssignOp then
              if tk = caml_lex_LarrowT then
                camlPtreeConversion_return (implode "<-")
              else if tk = caml_lex_UpdateT then
                camlPtreeConversion_return (implode ":=")
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nAssignOp"))
            else camlPtreeConversion_fail (locs,(implode
                "Expected operator non-terminal"))))
      | _ -> camlPtreeConversion_fail (locs,(implode
          "Expected operator non-terminal")))`;;

let ptree_OperatorName_def = define_cases
  `(ptree_OperatorName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected operator-name non-terminal"))) /\
   (ptree_OperatorName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nOperatorName then
        match args with
          [arg] -> camlPtreeConversion_ptree_Op arg
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nOperatorName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected operator-name non-terminal")))`;;

let ptree_ValueName_def = define_cases
  `(ptree_ValueName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected value-name non-terminal"))) /\
   (ptree_ValueName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nValueName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_option (destIdent tk)))
        | [lpar; opn; rpar] ->
              ignore_bind (expect_tok lpar caml_lex_LparT) (
              ignore_bind (expect_tok rpar caml_lex_RparT) (
              ptree_OperatorName opn))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nValueName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected value-name non-terminal")))`;;

let ptree_ConstrName_def = define_cases
  `(ptree_ConstrName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected constr-name non-terminal"))) /\
   (ptree_ConstrName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nConstrName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_fmap compatCons
                  (camlPtreeConversion_option (destIdent tk))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nConstrName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected constr-name non-terminal")))`;;

let ptree_TypeConstrName_def = define_cases
  `(ptree_TypeConstrName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected typeconstr-name non-terminal"))) /\
   (ptree_TypeConstrName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeConstrName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_option (destIdent tk)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeConstrName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected typeconstr-name non-terminal")))`;;

let ptree_FieldName_def = define_cases
  `(ptree_FieldName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected fieldname non-terminal"))) /\
   (ptree_FieldName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nFieldName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_option (destIdent tk)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nFieldName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected fieldname non-terminal")))`;;

let ptree_ModuleName_def = define_cases
  `(ptree_ModuleName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected modulename non-terminal"))) /\
   (ptree_ModuleName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nModuleName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_fmap compatModName
                  (camlPtreeConversion_option (destIdent tk))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nModuleName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected modulename non-terminal")))`;;

let ptree_ModTypeName_def = define_cases
  `(ptree_ModTypeName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected modtypename non-terminal"))) /\
   (ptree_ModTypeName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nModTypeName then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              camlPtreeConversion_option (destIdent tk)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nModTypeName"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected modtypename non-terminal")))`;;

let ptree_ModulePath_def,ptree_ModulePath_ind = define_guess
  `(ptree_ModulePath (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected module-path non-terminal"))) /\
   (ptree_ModulePath (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nModulePath then
        match args with
          [arg] -> camlPtreeConversion_fmap (\x. [x]) (ptree_ModuleName
              arg)
        | [arg; dot; path] ->
              ignore_bind (expect_tok dot caml_lex_DotT)
                  (camlPtreeConversion_bind (ptree_ModulePath path) (\vp.
                  camlPtreeConversion_bind (ptree_ModuleName arg) (\vn.
              camlPtreeConversion_return (CONS vn vp))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nModulePath"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected module-path non-terminal")))`;;

let ptree_ValuePath_def = define_cases
  `(ptree_ValuePath (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected value-path non-terminal"))) /\
   (ptree_ValuePath (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nValuePath then
        match args with
          [arg] -> camlPtreeConversion_fmap (\x. [x]) (ptree_ValueName arg)
        | [path; dot; arg] ->
              ignore_bind (expect_tok dot caml_lex_DotT)
                  (camlPtreeConversion_bind (ptree_ModulePath path) (\vp.
                  camlPtreeConversion_bind (ptree_ValueName arg) (\vn.
              camlPtreeConversion_return (APPEND vp [vn]))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nValuePath"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected value-path non-terminal")))`;;

let ptree_Constr_def,ptree_Constr_ind = define_guess
  `(ptree_Constr (Lf (_,locs)) = camlPtreeConversion_fail (locs,(implode
    "Expected constr non-terminal"))) /\
   (ptree_Constr (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nConstr then
        match args with
          [arg] -> camlPtreeConversion_fmap (\x. [x]) (ptree_ConstrName
              arg)
        | [name; dot; rest] ->
              ignore_bind (expect_tok dot caml_lex_DotT)
                  (camlPtreeConversion_bind (ptree_ModuleName name) (\vp.
                  camlPtreeConversion_bind (ptree_Constr rest) (\vn.
              camlPtreeConversion_return (CONS vp vn))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nConstr"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected constr non-terminal")))`;;

let ptree_TypeConstr_def = define_cases
  `(ptree_TypeConstr (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected typeconstr non-terminal"))) /\
   (ptree_TypeConstr (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeConstr then
        match args with
          [arg] -> camlPtreeConversion_fmap (\x. [x]) (ptree_TypeConstrName
              arg)
        | [path; dot; arg] ->
              ignore_bind (expect_tok dot caml_lex_DotT)
                  (camlPtreeConversion_bind (ptree_ModulePath path) (\vp.
                  camlPtreeConversion_bind (ptree_TypeConstrName arg) (\vn.
              camlPtreeConversion_return (APPEND vp [vn]))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeConstr"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected typeconstr non-terminal")))`;;

let ptree_ModTypePath_def,ptree_ModTypePath_ind = define_guess
  `(ptree_ModTypePath (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected modtypepath non-terminal"))) /\
   (ptree_ModTypePath (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nModTypePath then
        match args with
          [arg] -> camlPtreeConversion_fmap (\vn. [vn]) (ptree_ModTypeName
              arg)
        | [name; dot; rest] ->
              ignore_bind (expect_tok dot caml_lex_DotT)
                  (camlPtreeConversion_bind (ptree_ModuleName name) (\vm.
                  camlPtreeConversion_bind (ptree_ModTypePath rest) (\vp.
              camlPtreeConversion_return (CONS vm vp))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nModTypePath"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected typeconstr non-terminal")))`;;

let ptree_TVar_def = define_cases
  `(ptree_TVar (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected type variable non-terminal"))) /\
   (ptree_TVar (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTVar then
        match args with
          [tick; id] ->
              ignore_bind (expect_tok tick caml_lex_TickT)
                  (camlPtreeConversion_bind (ptree_Ident id) (\nm.
              camlPtreeConversion_return (Atvar nm)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTVar"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected type variable non-terminal")))`;;

(* the clauses in three quotations: args is (parsetree list) and parsetree,
   which one quotation cannot typecheck *)
(* the termination relation that HOL4 gives is
     MEASURE (sum_size (parsetree_size (K 0) (K 0) (K 0))
                                (sum_size (parsetree_size (K 0) (K 0) (K 0))
                                  (list_size (parsetree_size (K 0) (K 0) (K
                                    0)))))
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 camlPtreeConversionScript.sml:784-788: the tactic that proves the
   termination *)
let camlPtreeConversion_ptree_Type_def,camlPtreeConversion_ptree_Type_ind =
  define_guess_clauses
  [`camlPtreeConversion_ptree_Type (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a type non-terminal"))`;
   `camlPtreeConversion_ptree_Type (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nType then
          match args with
            [ty] -> camlPtreeConversion_ptree_Type ty
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nType"))
        else if nterm = INL camlPEG_nTBase then
          match args with
            [lpar; args; rpar; ctor] ->
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT)
                    (camlPtreeConversion_bind (ptree_TypeList args) (\ts.
                    camlPtreeConversion_bind (ptree_TypeConstr ctor) (\nm.
                    camlPtreeConversion_bind (path_to_ns locs nm) (\ns.
                camlPtreeConversion_return (Atapp ts ns))))))
          | [lpar; arg; rpar] ->
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT) (
                camlPtreeConversion_ptree_Type arg))
          | [arg] ->
              ptree_TVar arg
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTBase"))
        else if nterm = INL camlPEG_nTConstr then
          match args with CONS arg rest -> camlPtreeConversion_choice
              (camlPtreeConversion_bind (camlPtreeConversion_ptree_Type arg)
              (\ty. camlPtreeConversion_bind (camlPtreeConversion_mapM
              ptree_TypeConstr rest) (\ids. camlPtreeConversion_bind
              (camlPtreeConversion_mapM (path_to_ns locs) ids) (\cns.
                camlPtreeConversion_return (FOLDL (\t id. Atapp [t] id) ty
                    cns)))))
              (camlPtreeConversion_bind (ptree_TypeConstr arg) (\id.
                  camlPtreeConversion_bind (path_to_ns locs id) (\cn.
                  camlPtreeConversion_bind (camlPtreeConversion_mapM
                  ptree_TypeConstr rest) (\ids. camlPtreeConversion_bind
                  (camlPtreeConversion_mapM (path_to_ns locs) ids) (\cns.
                camlPtreeConversion_return (FOLDL (\t id. Atapp [t] id)
                    (Atapp [] cn) cns))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTConstr"))
        else if nterm = INL camlPEG_nTProd then
          match args with
            [arg] -> camlPtreeConversion_ptree_Type arg
          | CONS arg rest ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Type arg)
                  (\ty. camlPtreeConversion_bind (ptree_StarTypes rest) (\ts.
                camlPtreeConversion_return (Attup (CONS ty ts))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTProd"))
        else if nterm = INL camlPEG_nTFun then
          match args with
            [arg] -> camlPtreeConversion_ptree_Type arg
          | [arg; rarrow; fun'] ->
                ignore_bind (expect_tok rarrow caml_lex_RarrowT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    arg) (\ty1. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Type fun') (\ty2.
                camlPtreeConversion_return (Atfun ty1 ty2))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTFun"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected type non-terminal"))`;
   `(ptree_TypeList (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a type list non-terminal"))) /\
    (ptree_TypeList (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nTypeList then
          match args with
            [typ; comma; tlist] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Type typ)
                  (\t.
                ignore_bind (expect_tok comma caml_lex_CommaT)
                    (camlPtreeConversion_bind (ptree_TypeList tlist) (\ts.
                camlPtreeConversion_return (CONS t ts))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTypeList"))
        else if nterm = INL camlPEG_nTypeLists then
          match args with
            [typ; comma; tlist] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Type typ)
                  (\t.
                ignore_bind (expect_tok comma caml_lex_CommaT)
                    (camlPtreeConversion_bind (ptree_TypeList tlist) (\ts.
                camlPtreeConversion_return (CONS t ts))))
          | [typ] -> camlPtreeConversion_fmap (\t. [t])
              (camlPtreeConversion_ptree_Type typ)
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTypeLists"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a type list non-terminal"))) /\
    (ptree_StarTypes [] = camlPtreeConversion_return []) /\
    (ptree_StarTypes (CONS x xs) = camlPtreeConversion_choice (
          ignore_bind (expect_tok x caml_lex_StarT) (
          ptree_StarTypes xs))
        (camlPtreeConversion_bind (camlPtreeConversion_ptree_Type x) (\t.
            camlPtreeConversion_bind (ptree_StarTypes xs) (\ts.
          camlPtreeConversion_return (CONS t ts)))))`];;

let ptree_Literal_def = define_cases
  `(ptree_Literal (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a literal non-terminal"))) /\
   (ptree_Literal (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nLiteral then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              if caml_lex_isInt tk then
                camlPtreeConversion_return (ast_IntLit (THE (destInt tk)))
              else if isChar tk then
                camlPtreeConversion_return (ast_Char (THE (destChar tk)))
              else if caml_lex_isString tk then
                camlPtreeConversion_return (ast_StrLit (THE (destString
                    tk)))
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nLiteral"))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nLiteral"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a literal non-terminal")))`;;

let bool2id_def = new_definition
  `bool2id b = Short (if b then (implode "True") else (implode "False"))`;;

let ptree_Bool_def = define_cases
  `(ptree_Bool (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a boolean literal non-terminal"))) /\
   (ptree_Bool (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nLiteral then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              if tk = caml_lex_TrueT \/ tk = caml_lex_FalseT then
                camlPtreeConversion_return (bool2id (tk = caml_lex_TrueT))
              else camlPtreeConversion_fail (locs,(implode
                  "not a boolean literal"))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nLiteral (bool)"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a boolean literal non-terminal")))`;;

let ptree_Double_def = define_cases
  `(ptree_Double (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a float literal non-terminal"))) /\
   (ptree_Double (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nLiteral then
        match args with
          [arg] ->
            camlPtreeConversion_bind (camlPtreeConversion_destLf arg) (\lf.
                camlPtreeConversion_bind (camlPtreeConversion_option
                (grammar_destTOK lf)) (\tk.
              if isFloat tk then
                camlPtreeConversion_return (ast_Lit (ast_StrLit (THE
                    (destFloat tk))))
              else camlPtreeConversion_fail (locs,(implode
                  "not a float literal"))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nLiteral (float)"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a float literal non-terminal")))`;;

let nterm_of_def,nterm_of_ind = define_guess
  `(nterm_of (Lf (_,locs)) = camlPtreeConversion_fail (locs,(implode
    "nterm_of: Not a parsetree node"))) /\
   (nterm_of (Nd (nterm,_) args) = camlPtreeConversion_return nterm)`;;

(* This code was adapted from the following parser code in the pure repository:
 * github.com/CakeML/pure/blob/master/compiler/parsing/cst_to_astScript.sml
 *)

(* HOL4 camlPtreeConversionScript.sml:867: ML code, not ported *)

let prec_INDUCT,prec_RECURSION = define_datatype
  "prec =
     Left
   | Right
   | NonAssoc";;

let pp_op_INDUCT,pp_op_RECURSION = define_datatype
  "pp_op =
     po_cons
   | po_prod
   | po_or
   | po_alias";;

let tokprec_def = new_definition
  `(tokprec op:(num#prec) option) = SOME
     (match op with
       po_cons -> (3,Right)
     | po_prod -> (2,Left)
     | po_or -> (1,Left)
     | po_alias -> (0,NonAssoc))`;;

let tok_action_def = new_definition
  `tok_action x1 =
   match x1 with
     INL stktok,INL inptok ->
     OPTION_BIND (tokprec stktok) (\(stkprec,stka). OPTION_BIND (tokprec
       inptok) (\(inpprec,inpa).
       if stka = NonAssoc then SOME precparser_Reduce
       else
        // only po_alias
        if inpprec < stkprec then SOME precparser_Reduce
       else if stkprec < inpprec then SOME precparser_Shift
       else if ~(stka = inpa) \/ stka = NonAssoc then NONE
       else if stka = Left then SOME precparser_Reduce
       else SOME precparser_Shift))
   | _ -> NONE`;;

(* HOL4 camlPtreeConversionScript.sml:901: ML code, not ported *)

(* Alias-patterns collapse into a pattern, an operator, and an identifier list.
 *)

let dest_alias_def = new_definition
  `dest_alias pp =
     match pp with
       Pp_alias pp ns -> SOME (pp,ns)
     | _ -> NONE`;;

let tok2ppo = new_definition
  `tok2ppo pt =
     camlPtreeConversion_bind (camlPtreeConversion_destLf pt) (\lf.
       camlPtreeConversion_bind (camlPtreeConversion_option (grammar_destTOK
       lf)) (\tk.
       if tk = caml_lex_ColonsT then
         camlPtreeConversion_return po_cons
       else if tk = caml_lex_CommaT then
         camlPtreeConversion_return po_prod
       else if tk = caml_lex_BarT then
         camlPtreeConversion_return po_or
       else camlPtreeConversion_fail (unknown_loc,(implode
         "ppatOp: impossible"))))`;;

(* tok: pp_op + (ppat + varN list)
 * trm: ppat + varN list
 *)

let ppat_close_def = new_definition
  `ppat_close pps =
   match pps with
     Pp_prod pps -> Pp_con NONE pps
   | Pp_alias pp vs -> FOLDL Pp_as pp vs
   | pps -> pps`;;

let ppat_reduce_def = new_definition
  `ppat_reduce a op b =
     match op with
       INL po_or ->
         (match (a,b) with
            (INL x,INL y) -> SOME (INL (Pp_or (ppat_close x) y))
          | _ -> NONE)
     | INL po_prod ->
         (match (a,b) with
            (INL (Pp_prod ps),INL y) -> SOME (INL (Pp_prod (APPEND ps [y])))
          | (INL x,INL y) -> SOME (INL (Pp_prod [x; y]))
          | _ -> NONE)
     | INL po_cons ->
         (match (a,b) with
            (INL x,INL y) ->
              SOME (INL (Pp_con (SOME (Short (implode "::"))) [ppat_close x;
                y]))
          | _ -> NONE)
     | INL po_alias ->
         (match (a,b) with
            (INL x,INR y) -> SOME (INL (Pp_alias (ppat_close x) y))
          | _ -> NONE)
     | _ -> NONE`;;

let resolve_precs_def,resolve_precs_ind = define_guess
  `resolve_precs xs =
     match precparse (mk_pMachine (\x. tok_action x) (\x op y. ppat_reduce x
       op y) (\x. match x with INR y -> y | _ -> INR []) (\x. ISL x) (\x y.
       NONE)) ([],xs) with
       SOME (INL ppat) -> camlPtreeConversion_return (ppat_close ppat)
     | _ -> camlPtreeConversion_fail (unknown_loc,(implode "resolve_precs"))
   // All x's should be INR's`;;

let ptree_AsIds_def,ptree_AsIds_ind = define_guess
  `(ptree_AsIds [] = camlPtreeConversion_return []) /\
   (ptree_AsIds [_] = camlPtreeConversion_fail (unknown_loc,(implode
    "Impossible: ptree_AsIds"))) /\
   (ptree_AsIds (CONS x (CONS y xs)) =
        ignore_bind (expect_tok x caml_lex_AsT) (camlPtreeConversion_bind
            (ptree_Ident y) (\n. camlPtreeConversion_bind (ptree_AsIds xs)
            (\ns.
        camlPtreeConversion_return (CONS n ns)))))`;;

(* Turns a list literal pattern “[x; y; z]” into the
 * constructor pattern “x::y::z::[]”.
 *)

let build_list_ppat_def = new_definition
  `build_list_ppat =
     FOLDR (\t p. Pp_con (SOME (Short (implode "::"))) [t; p])
           (Pp_con (SOME (Short (implode "[]"))) [])`;;

let ptree_FieldsList_def,ptree_FieldsList_ind = define_guess
  `ptree_FieldsList x1 =
     match x1 with
       [rbrace] ->
         ignore_bind (expect_tok rbrace caml_lex_RbraceT) (
         camlPtreeConversion_return [])
     | [semi; rbrace] ->
         ignore_bind (expect_tok semi caml_lex_SemiT) (
         ignore_bind (expect_tok rbrace caml_lex_RbraceT) (
         camlPtreeConversion_return []))
     | CONS semi (CONS fname fs) ->
         ignore_bind (expect_tok semi caml_lex_SemiT)
           (camlPtreeConversion_bind (ptree_FieldName fname) (\fn.
           camlPtreeConversion_bind (ptree_FieldsList fs) (\fns.
         camlPtreeConversion_return (CONS fn fns))))
     | [] -> camlPtreeConversion_fail (unknown_loc,(implode
       "Impossible: ptree_FieldsList"))`;;

let ptree_PRecFields_def = define_cases
  `(ptree_PRecFields (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a pattern record fields non-terminal"))) /\
   (ptree_PRecFields (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nPRecFields then
          match args with CONS lbrace (CONS fname rest) ->
                ignore_bind (expect_tok lbrace caml_lex_LbraceT)
                    (camlPtreeConversion_bind (ptree_FieldName fname) (\fn.
                    camlPtreeConversion_bind (ptree_FieldsList rest) (\fns.
                camlPtreeConversion_return (CONS fn fns))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPRecFields"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a pattern record fields non-terminal")))`;;

(* the termination relation that HOL4 gives is
     MEASURE
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (list_size (parsetree_size (K 0) (K 0)
                                (K 0))) (pair_size ((K 0)) (list_size
                                (parsetree_size (K 0) (K 0) (K 0))))))
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 camlPtreeConversionScript.sml:1201-1206: the tactic that proves the
   termination *)
let ptree_PPattern_def,ptree_PPattern_ind = define_guess
  `(ptree_PPattern (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a pattern non-terminal"))) /\
   (ptree_PPattern (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nPAny then
          match args with
            [arg] ->
                ignore_bind (expect_tok arg caml_lex_AnyT) (
                camlPtreeConversion_return Pp_any)
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPAny"))
        else if nterm = INL camlPEG_nPList then
          match args with CONS lbrack rest ->
                ignore_bind (expect_tok lbrack caml_lex_LbrackT)
                    (camlPtreeConversion_bind (ptree_PPatternList rest) (\ps.
                camlPtreeConversion_return (build_list_ppat ps)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPList"))
        else if nterm = INL camlPEG_nPPar then
          match args with
            [l; r] ->
                ignore_bind (expect_tok l caml_lex_LparT) (
                ignore_bind (expect_tok r caml_lex_RparT) (
                camlPtreeConversion_return (Pp_con NONE [])))
          | [l; p; r] ->
                ignore_bind (expect_tok l caml_lex_LparT) (
                ignore_bind (expect_tok r caml_lex_RparT) (
                ptree_PPattern p))
          | [lpar; pat; colon; typ; rpar] ->
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT) (
                ignore_bind (expect_tok colon caml_lex_ColonT)
                    (camlPtreeConversion_bind (ptree_PPattern pat) (\p.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    typ) (\ty.
                camlPtreeConversion_return (Pp_tannot p ty))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPPar"))
        else if nterm = INL camlPEG_nPatLiteral then
          match args with
            [arg] -> camlPtreeConversion_choice (camlPtreeConversion_fmap
                Pp_lit (ptree_Literal arg))
              (camlPtreeConversion_fmap (\b. Pp_con (SOME b) [])
                  (ptree_Bool arg))
          | [minus'; arg] ->
                ignore_bind (expect_tok minus' caml_lex_MinusT)
                    (camlPtreeConversion_bind (camlPtreeConversion_destLf arg)
                    (\lf. camlPtreeConversion_bind (camlPtreeConversion_option
                    (grammar_destTOK lf)) (\tk.
                if caml_lex_isInt tk then
                  camlPtreeConversion_return (Pp_lit (ast_IntLit (--(THE
                      (destInt tk)))))
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nPatLiteral")))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPatLiteral"))
        else if nterm = INL camlPEG_nPBase then
          match args with
            [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\n.
                if n = INL camlPEG_nValueName then
                  camlPtreeConversion_fmap Pp_var (ptree_ValueName arg)
                else if n = INL camlPEG_nConstr then
                  camlPtreeConversion_bind (ptree_Constr arg) (\cns.
                      camlPtreeConversion_bind (path_to_ns locs cns) (\id.
                    camlPtreeConversion_return (Pp_con (SOME id) [])))
                else if n = INL camlPEG_nPatLiteral \/ n = INL
                    camlPEG_nPAny \/ n = INL camlPEG_nPList \/
                        n = INL camlPEG_nPPar then
                  ptree_PPattern arg
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nPBase")))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPBase"))
        else if nterm = INL camlPEG_nPCons then
          match args with
            [cn] -> camlPtreeConversion_choice (camlPtreeConversion_bind
                (ptree_Constr cn) (\cns. camlPtreeConversion_bind (path_to_ns
                locs cns) (\id.
                camlPtreeConversion_return (Pp_con (SOME id) []))))
                    (ptree_PPattern cn)
          | [cn; arg] -> camlPtreeConversion_choice
              (camlPtreeConversion_bind (ptree_Constr cn) (\cns.
              camlPtreeConversion_bind (path_to_ns locs cns) (\id.
              camlPtreeConversion_bind (ptree_PRecFields arg) (\fs.
                camlPtreeConversion_return (Pp_record id fs)))))
              (camlPtreeConversion_bind (ptree_Constr cn) (\cns.
                  camlPtreeConversion_bind (path_to_ns locs cns) (\id.
                  camlPtreeConversion_bind (ptree_PPattern arg) (\p.
                camlPtreeConversion_return (compatCurryP id p)))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPCons"))
        else if nterm = INL camlPEG_nPAs then
          match args with CONS pat asids ->
              camlPtreeConversion_bind (ptree_PPattern pat) (\p.
                  camlPtreeConversion_bind (ptree_AsIds asids) (\nms.
                match nms with
                  [] -> camlPtreeConversion_return p
                | _ -> camlPtreeConversion_return (Pp_alias p nms)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPAs"))
        else if nterm = INL camlPEG_nPOps then
          match args with
            [] -> camlPtreeConversion_fail (locs,(implode
                "Impossible: nPOps"))
          | CONS pat rest ->
              camlPtreeConversion_bind (ptree_PPattern pat) (\p. let
                start' = (match dest_alias p with
                            NONE -> [INR (INL p)]
                          | SOME (pp,ns) ->
                              [INR (INR ns); INL po_alias; INR (INL pp)])
                                  in camlPtreeConversion_bind (grabPairs start'
                                  rest) (\precs.
                resolve_precs precs))
        else if nterm = INL camlPEG_nPattern then
          match args with
            [pat] -> ptree_PPattern pat
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPattern"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a pattern non-terminal"))) /\
   (ptree_PPatternList [] =
        camlPtreeConversion_fail (unknown_loc,(implode
            "Pattern lists cannot be empty"))) /\
   (ptree_PPatternList [t] =
           ignore_bind (expect_tok t caml_lex_RbrackT) (
           camlPtreeConversion_return [])) /\
   (ptree_PPatternList (CONS p ps) = camlPtreeConversion_choice (
           ignore_bind (expect_tok p caml_lex_SemiT) (
           ptree_PPatternList ps))
         (camlPtreeConversion_bind (ptree_PPattern p) (\q.
             camlPtreeConversion_bind (ptree_PPatternList ps) (\qs.
           camlPtreeConversion_return (CONS q qs))))) /\
   (grabPairs A [] = camlPtreeConversion_return (REVERSE A)) /\
   (grabPairs A [_] = camlPtreeConversion_fail (unknown_loc,(implode
    "grabPairs"))) /\
   (grabPairs A (CONS pt1 (CONS pt2 rest)) =
        camlPtreeConversion_bind (tok2ppo pt1) (\opv.
            camlPtreeConversion_bind (ptree_PPattern pt2) (\v.
          match dest_alias v with
            SOME (pp,ns) ->
              grabPairs (CONS (INR (INR ns)) (CONS (INL po_alias) (CONS
                  (INR (INL pp)) (CONS (INL opv) A))))
                        rest
          | _ -> grabPairs (CONS (INR (INL v)) (CONS (INL opv) A))
              rest)))`;;

(* HOL4 camlPtreeConversionScript.sml:1208-1209: HOL4 computes this
   statement *)
(* [allow_rebind] *)
let ptree_PPattern_ind = prove
 (`!(P0:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P1:((caml_lex_token,camlNT,locs)parsetree) list->bool)
  (P2:(pp_op+ppat+mlstring list)
  list->((caml_lex_token,camlNT,locs)parsetree) list->bool).
  (!(v03:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P0 (Lf
  (v03,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (rest:((caml_lex_token,camlNT,locs)parsetree) list) (p1:ppat). nterm = INL
  camlPEG_nPOps /\ args = CONS pat rest ==> P2 (match dest_alias p1 with NONE
  -> [INR (INL p1)] | SOME v2 -> (match v2 with (pp,ns) -> [INR (INR ns); INL
  po_alias; INR (INL pp)])) rest)
  /\ (!(l:(caml_lex_token,camlNT,locs)parsetree)
  (r:(caml_lex_token,camlNT,locs)parsetree)
  (r':(caml_lex_token,camlNT,locs)parsetree)
  (typ:(caml_lex_token,camlNT,locs)parsetree)
  (rpar:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nPPar
  /\ args = [l; r; r'; typ; rpar] ==> P0 r)
  /\ (!(l:(caml_lex_token,camlNT,locs)parsetree)
  (r:(caml_lex_token,camlNT,locs)parsetree)
  (r':(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nPPar
  /\ args = [l; r; r'] ==> P0 r)
  /\ (!(cn:(caml_lex_token,camlNT,locs)parsetree)
  (arg:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nPCons
  /\ args = [cn; arg] ==> P0 arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree) (n:camlNT+num). nterm =
  INL camlPEG_nPBase /\ args = [arg] /\ ~(n = INL camlPEG_nValueName) /\ ~(n
  = INL camlPEG_nConstr) /\ (n = INL camlPEG_nPatLiteral \/ n = INL
  camlPEG_nPAny \/ n = INL camlPEG_nPList \/ n = INL camlPEG_nPPar) ==> P0
  arg) /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPattern /\ args = [pat] ==> P0 pat)
  /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (rest:((caml_lex_token,camlNT,locs)parsetree) list). nterm = INL
  camlPEG_nPOps /\ args = CONS pat rest ==> P0 pat)
  /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (asids:((caml_lex_token,camlNT,locs)parsetree) list). nterm = INL
  camlPEG_nPAs /\ args = CONS pat asids ==> P0 pat)
  /\ (!(cn:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nPCons
  /\ args = [cn] ==> P0 cn)
  /\ (!(lbrack:(caml_lex_token,camlNT,locs)parsetree)
  (rest:((caml_lex_token,camlNT,locs)parsetree) list). nterm = INL
  camlPEG_nPList /\ args = CONS lbrack rest ==> P1 rest) ==> P0 (Nd
  (nterm,locs) args)) /\ P1 []
  /\ (!(t:(caml_lex_token,camlNT,locs)parsetree). P1 [t])
  /\ (!(p:(caml_lex_token,camlNT,locs)parsetree)
  (v25:(caml_lex_token,camlNT,locs)parsetree)
  (v26:((caml_lex_token,camlNT,locs)parsetree) list). P0 p /\ P1 (CONS v25
  v26) ==> P1 (CONS p (CONS v25 v26))) /\ (!(A:(pp_op+ppat+mlstring list)
  list). P2 A []) /\ (!(A:(pp_op+ppat+mlstring list) list)
  (v11:(caml_lex_token,camlNT,locs)parsetree). P2 A [v11])
  /\ (!(A:(pp_op+ppat+mlstring list) list)
  (pt1:(caml_lex_token,camlNT,locs)parsetree)
  (pt2:(caml_lex_token,camlNT,locs)parsetree)
  (rest:((caml_lex_token,camlNT,locs)parsetree) list). (!(v:ppat)
  (opv:pp_op). dest_alias v = NONE ==> P2 (CONS (INR (INL v)) (CONS (INL opv)
  A)) rest) /\ (!(v:ppat) (pp:ppat) (ns:mlstring list) (opv:pp_op).
  dest_alias v = SOME (pp,ns) ==> P2 (CONS (INR (INR ns)) (CONS (INL
  po_alias) (CONS (INR (INL pp)) (CONS (INL opv) A)))) rest) /\ P0 pt2 ==> P2
  A (CONS pt1 (CONS pt2 rest))) ==>
  (!(v02:(caml_lex_token,camlNT,locs)parsetree). P0 v02)
  /\ (!(v01:((caml_lex_token,camlNT,locs)parsetree) list). P1 v01)
  /\ (!(v0:(pp_op+ppat+mlstring list) list)
  (v1:((caml_lex_token,camlNT,locs)parsetree) list). P2 v0 v1)`,
  CHEAT_TAC);;

(* The pattern parser functions return INL for record patterns, and INR for
 * real patterns. Record patterns do not have a counterpart in the :pat type,
 * so we perform some bookkeeping here.
 *
 * To simplify matters, we don't accept record patterns anywhere but at the
 * top-level. The function ppat_to_pat fails if it encounters a record pattern.
 * We convert record patterns directly in this function instead.
 *)

let camlPtreeConversion_ptree_Pattern_def = new_definition
  `camlPtreeConversion_ptree_Pattern p =
     camlPtreeConversion_bind (ptree_PPattern p) (\pp.
       match pp with
         Pp_record id fs -> camlPtreeConversion_return [INL (id,fs)]
       |
         // record
         _ -> camlPtreeConversion_choice (camlPtreeConversion_bind
           (ppat_to_pat pp) (\ps.
           camlPtreeConversion_return (MAP INR ps)))
         (camlPtreeConversion_fail (unknown_loc,(implode
           "Record patterns may only appear at the top level"))))`;;

let ptree_Patterns_def,ptree_Patterns_ind = define_guess
  `(ptree_Patterns (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected pattern list non-terminal"))) /\
   (ptree_Patterns (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nPatterns then
        match args with
          [pat] -> camlPtreeConversion_fmap (\p. [p])
              (camlPtreeConversion_ptree_Pattern pat)
        | [pat; rest] ->
            camlPtreeConversion_bind (camlPtreeConversion_ptree_Pattern
                pat) (\p. camlPtreeConversion_bind (ptree_Patterns rest) (\ps.
              camlPtreeConversion_return (CONS p ps)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nPatterns"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected pattern list non-terminal")))`;;

(* Builds a binary operation based on the output from “ptree_Op”.
 *)

let build_binop_def = new_definition
  `build_binop symb x y =
     if symb = (implode "&&") then
       ast_Log Andalso x y
     else if symb = (implode "||") then
       ast_Log Orelse x y
     else ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (Short symb); x];
       y]`;;

(* Turns a list literal expression “[x; y; z]” into the
 * constructor application “x::y::z::[]”.
 *)

let build_list_exp_def = new_definition
  `build_list_exp =
     FOLDR (\t e. ast_Con (SOME (Short (implode "::"))) [t; e])
           (ast_Con (SOME (Short (implode "[]"))) [])`;;

let build_funapp_def = new_definition
  `build_funapp f xs =
     FOLDL (\a b.
       match a with
         ast_Var (Short id) ->
           if id = (implode "raise") then
             ast_Raise b
           else ast_App ast_Opapp [a; b]
       | _ -> ast_App ast_Opapp [a; b]) f xs`;;

(* Functions for records.
 * TODO Make it so that the names include the constructor function, so that we
 *      can have the same record field name defined for different record types.
 *)

let mk_record_update_name_def = new_definition
  `mk_record_update_name field' cons =
     mlstring_concat [strcat (strcat (strcat (strcat (implode
       "{record_update(") cons) (implode ".")) field') (implode ")}")]`;;

let id_map_def,id_map_ind = define_guess
  `(id_map f (Long mn id) = Long mn (id_map f id)) /\
   (id_map f (Short nm) = Short (f nm))`;;

let build_record_upd_def = new_definition
  `build_record_upd cons b (f,x) =
     ast_App ast_Opapp [ast_App ast_Opapp [ast_Var (id_map
       (mk_record_update_name f) cons); b]; x]`;;

let mk_record_proj_name_def = new_definition
  `mk_record_proj_name field' cons =
     mlstring_concat [strcat (strcat (strcat (strcat (implode
       "{record_projection(") cons) (implode ".")) field') (implode ")}")]`;;

let build_record_proj_def = new_definition
  `build_record_proj cons f x =
     ast_App ast_Opapp [ast_Var (id_map (mk_record_proj_name f) cons); x]`;;

let mk_record_constr_name_def = new_definition
  `mk_record_constr_name constr fields' =
     mlstring_concat (APPEND (APPEND [(implode "{record_constructor(");
       constr; (implode ")")]
             (MAP (\fn. strcat (strcat (implode "(") fn) (implode ")"))
               fields')) [(implode "}")])`;;

let build_record_cons_id_def,build_record_cons_id_ind = define_guess
  `build_record_cons_id fns x2 =
   match x2 with
     [] ->
     camlPtreeConversion_fail (unknown_loc,(implode
       "build_record_cons_id: empty path"))
   | [cn] ->
     camlPtreeConversion_return (Short (mk_record_constr_name cn fns))
   | CONS c cs ->
     camlPtreeConversion_bind (build_record_cons_id fns cs) (\id.
       camlPtreeConversion_return (Long c id))`;;

let build_record_cons_def = new_definition
  `build_record_cons path upds =
     let (names,exprs) = UNZIP (sort (\(f,_) (g,_). mlstring_lt f g) upds)
       in
       camlPtreeConversion_bind (build_record_cons_id names path) (\id.
         camlPtreeConversion_return (build_funapp (ast_Var id) exprs))`;;

(* Pattern match on a record: first pattern match on the constructor (with
 * a wildcard for the pattern that would otherwise contain the argument tuple)
 * and then generate a let-binding for each field name matched on. Example:
 *
 *   type a = Foo of { a: int; b: bool; c: string };;
 *   match x with
 *   | Foo { a, b } -> f a b
 *
 * becomes
 *
 *   type a = Foo of int * bool * string;;
 *   match x with
 *   | Foo _ -> let a = <build_record_proj(Foo,a)>(x) in
 *              let b = <build_record_proj(Foo,a)>(x) in
 *                f a b
 *)

let mk_record_match_aux_def,mk_record_match_aux_ind = define_guess
  `(mk_record_match_aux recv constr body [] = body) /\
   (mk_record_match_aux recv constr body (CONS f fs) =
      ast_Let (SOME f) (build_record_proj constr f (ast_Var (Short recv)))
                   (mk_record_match_aux recv constr body fs))`;;

let mk_record_match_def = new_definition
  `mk_record_match constr fs recv body =
     ast_Mat (ast_Var (Short recv))
         [ast_Pcon (SOME constr) [ast_Pany],mk_record_match_aux recv
           constr body fs]`;;

(* Turns a curried lambda with patterns, e.g. “fun a [3;4] c -> e”
 * into a sequence of lambdas, possibly with pattern matches:
 * “fun a -> fun fresh -> match fresh with [3;4] -> fun c -> e”.
 *)

let build_fun_lam_def = new_definition
  `build_fun_lam body pats =
       ITLIST (\p b. match p with
                      INL (c,fs) -> ast_Fun (implode "") (mk_record_match c
                        fs (implode "") b)
                    | INR (ast_Pvar x) -> ast_Fun x b
                    | INR p -> ast_Fun (implode "") (ast_Mat (ast_Var (Short
                      (implode ""))) [p,b])) pats
             body`;;

(*
 * build_letrec is given a list of entries consisting of:
 * - a function name
 * - a list of patterns
 * - a body expression.
 *
 * A letrec in the CakeML AST is made from a function name, a variable name, and
 * a body expression. If there is no pattern in the list given to build_letrec,
 * then we use the empty variable name ("") and apply the body expression to
 * this variable (like eta expansion). This enables us to write things like:
 *   let rec f = function ... -> ...
 * or
 *   let rec f x y = ...
 *   and g = ...
 *
 * As a consequence, the parser will turn this:
 *   let rec f x = ...
 *   and y = 5
 * into this:
 *   let rec f x = ...
 *   and y x = 5 x
 * which is different from what OCaml generates (it correctly binds the value 5
 * to y with a let).
 *
 * Patterns are turned into variables using pattern match expressions:
 * - If the first pattern is not a variable, invent a variable name and
 *   match on it using the first pattern.
 * - If the first pattern is a variable, create a lambda.
 *)

let build_letrec_def = new_definition
  `build_letrec =
     MAP (\(f,ps,x).
            match ps with
              [] ->
                (f,(implode ""),ast_App ast_Opapp [x; ast_Var (Short
                  (implode ""))])
            | CONS (INL (c,fs)) ps ->
                (f,(implode ""),mk_record_match c fs (implode "")
                  (build_fun_lam x ps))
            | CONS (INR (ast_Pvar v)) ps ->
                (f,v,build_fun_lam x ps)
            | CONS (INR p) ps ->
                (f,(implode ""),ast_Mat (ast_Var (Short (implode "")))
                  [(p,build_fun_lam x ps)]))`;;

(* Builds a sequence of lets out of a list of let bindings.
 *
 * N.B. The sum type determines whether we're building a regular let (INL), or
 * a let rec (INR).
 *)

let build_lets_def = new_definition
  `build_lets binds body =
     ITLIST (\bind' rest.
              match bind' with
                INL (INL (c,fs),x) ->
                  ast_Let (SOME (implode " r")) x (mk_record_match c fs
                    (implode " r") rest)
              | INL (INR (ast_Pvar v),x) ->
                  ast_Let (SOME v) x rest
              | INL (INR ast_Pany,x) ->
                  ast_Let NONE x rest
              | INL (INR p,x) ->
                  ast_Mat x [p,rest]
              | INR (f,ps,bd) ->
                  ast_Let (SOME f) (build_fun_lam bd ps) rest) body
           binds`;;

(* N.B. The match-building functions do not accept mixing value definitions
 * (i.e., with no function arguments) with recursive definitions (let rec y =
 * ...). For example, the parser won't accept this:
 *
 *   let rec f x = y
 *   and z = 5;;
 *)

(* Build pattern match rows from lists of patterns that contain record matches.
 *)

let build_match_row_def = define_cases
  `(build_match_row mvar (INL (c,fs),x) =
       (ast_Pcon (SOME c) [ast_Pany],mk_record_match c fs mvar x)) /\
   (build_match_row y (INR p,x) =
       (p,x))`;;

(* I don't remember what was smart about this? *)

let SmartMat_def = new_definition
  `SmartMat mvar rows =
   match rows with
     [INR ast_Pany,y] -> y
   | rows ->
     ast_Mat (ast_Var (Short mvar)) (MAP (build_match_row mvar) rows)`;;

(* Builds a pattern match expression that allocates a closure each time a guard
 * expression is encountered. N.B. this expects a call with pattern rows in
 * reverse order.
 *)

let build_pmatch_def,build_pmatch_ind = define_guess
  `(build_pmatch mvar acc [] =
      SmartMat mvar acc) /\
   (build_pmatch mvar acc (CONS (pat,exp,NONE) ps) =
      build_pmatch mvar (CONS (pat,exp) acc) ps) /\
   (build_pmatch mvar acc (CONS (pat,exp,SOME guard) ps) =
      let mexp = SmartMat mvar acc in
      let clos = ast_Let (SOME (implode " p")) (ast_Fun (implode " u")
          mexp) in
      let call = ast_App ast_Opapp [ast_Var (Short (implode " p")); ast_Con
          NONE []] in
      let mat = SmartMat mvar [(pat,ast_If guard exp call); (INR
          ast_Pany,call)] in
        build_pmatch mvar [INR ast_Pany,clos mat] ps)`;;

let build_match_def = new_definition
  `build_match x rows =
     let mvar = (implode " m") in
     ast_Let (SOME mvar) x
       (if EX (\(p,x,g). match g with SOME _ -> T | _ -> F) rows then
          build_pmatch mvar [] (REVERSE rows)
        else (ast_Mat (ast_Var (Short mvar))
               (MAP (\(p,x,g). build_match_row mvar (p,x)) rows)))`;;

let build_handle_def = new_definition
  `build_handle x rows =
     // Save the handled exception in a variable by first matching with Handle
     // * on a single variable, and then applying Mat to the variable. Reraise the
     // * exception in case of no match.
     // *
     // * This trickery is used to support pattern guards and fake records.
     let mvar = (implode " e") in
     let rows' = CONS (INR ast_Pany,ast_Raise (ast_Var (Short mvar)),NONE)
       (REVERSE rows) in
     ast_Handle x [ast_Pvar mvar,build_pmatch mvar [] rows']`;;

let build_function_def = new_definition
  `build_function rows =
     ast_Fun (implode "") (build_pmatch (implode "") [] (REVERSE rows))`;;

(* Flatten the row-alternatives in a pattern-match.
 *)

let flatten_pmatch_def = new_definition
  `flatten_pmatch pss = FLAT (MAP (\(ps,x,w). MAP (\p. (p,x,w)) ps) pss)`;;

(* the termination relation that HOL4 gives is
     MEASURE
                              (sum_size (pair_size camlNT_size (parsetree_size
                                (K
                                0) (K 0) (K 0)))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                              (sum_size (SUC o list_size (parsetree_size (K 0)
                                (K
                                0) (K 0)))
                              (sum_size (SUC o list_size (parsetree_size (K 0)
                                (K
                                0) (K 0)))
                              (sum_size (parsetree_size (K 0) (K 0) (K 0))
                                (sum_size (parsetree_size (K 0) (K 0) (K 0))
                                (parsetree_size (K 0) (K 0) (K 0)))))))))))))
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 camlPtreeConversionScript.sml:2343-2356: the tactic that proves the
   termination *)
let camlPtreeConversion_ptree_Expr_def,camlPtreeConversion_ptree_Expr_ind =
  define_guess
  `(camlPtreeConversion_ptree_Expr et (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected an expression non-terminal"))) /\
   (camlPtreeConversion_ptree_Expr et (Nd (nterm,locs) args) =
        if ~(INL et = nterm) then
          camlPtreeConversion_fail (locs,(implode "ptree_Expr"))
        else if nterm = INL camlPEG_nExpr then
          match args with
            [arg] -> camlPtreeConversion_ptree_Expr camlPEG_nESeq arg
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nExpr"))
        else if nterm = INL camlPEG_nEUnclosed then
          match args with
            [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\n.
                if n = INL camlPEG_nELet then
                  camlPtreeConversion_ptree_Expr camlPEG_nELet arg
                else if n = INL camlPEG_nELetRec then
                  camlPtreeConversion_ptree_Expr camlPEG_nELetRec arg
                else if n = INL camlPEG_nEMatch then
                  camlPtreeConversion_ptree_Expr camlPEG_nEMatch arg
                else if n = INL camlPEG_nEFun then
                  camlPtreeConversion_ptree_Expr camlPEG_nEFun arg
                else if n = INL camlPEG_nEFunction then
                  camlPtreeConversion_ptree_Expr camlPEG_nEFunction arg
                else if n = INL camlPEG_nETry then
                  camlPtreeConversion_ptree_Expr camlPEG_nETry arg
                else if n = INL camlPEG_nEWhile then
                  camlPtreeConversion_ptree_Expr camlPEG_nEWhile arg
                else if n = INL camlPEG_nEFor then
                  camlPtreeConversion_ptree_Expr camlPEG_nEFor arg
                else if n = INL camlPEG_nEApp then
                  camlPtreeConversion_ptree_Expr camlPEG_nEApp arg
                else camlPtreeConversion_fail (locs,(implode
                    "Expected an expression non-terminal")))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEUnclosed"))
        else if nterm = INL camlPEG_nEList then
          match args with CONS lbrack rest ->
                ignore_bind (expect_tok lbrack caml_lex_LbrackT)
                    (camlPtreeConversion_bind (ptree_ExprList rest) (\exps.
                camlPtreeConversion_return (build_list_exp exps)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEList"))
        else if nterm = INL camlPEG_nEBase then
          match args with
            [lpar; rpar] -> camlPtreeConversion_choice (
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT) (
                camlPtreeConversion_return (ast_Con NONE []))))
              (
                ignore_bind (expect_tok lpar caml_lex_BeginT) (
                ignore_bind (expect_tok rpar caml_lex_EndT) (
                camlPtreeConversion_return (ast_Con NONE []))))
          | [lpar; expr; rpar] -> camlPtreeConversion_choice (
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT) (
                camlPtreeConversion_ptree_Expr camlPEG_nExpr expr)))
              (
                ignore_bind (expect_tok lpar caml_lex_BeginT) (
                ignore_bind (expect_tok rpar caml_lex_EndT) (
                camlPtreeConversion_ptree_Expr camlPEG_nExpr expr)))
          | [lpar; expr; colon; typ; rpar] ->
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT) (
                ignore_bind (expect_tok colon caml_lex_ColonT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    typ) (\ty. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr) (\x.
                camlPtreeConversion_return (ast_Tannot x ty))))))
          | [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\n.
                if n = INL camlPEG_nERecUpdate then
                  camlPtreeConversion_ptree_Expr camlPEG_nERecUpdate arg
                else if n = INL camlPEG_nLiteral then
                    camlPtreeConversion_choice (camlPtreeConversion_fmap (\id.
                    ast_Con (SOME id) []) (ptree_Bool arg))
                  (camlPtreeConversion_fmap ast_Lit (ptree_Literal arg))
                else if n = INL camlPEG_nValuePath then
                  camlPtreeConversion_bind (ptree_ValuePath arg) (\cns.
                      camlPtreeConversion_bind (path_to_ns locs cns) (\ns.
                    camlPtreeConversion_return (ast_Var ns)))
                else if n = INL camlPEG_nConstr then
                  camlPtreeConversion_bind (ptree_Constr arg) (\cns.
                      camlPtreeConversion_bind (path_to_ns locs cns) (\ns.
                    camlPtreeConversion_return (ast_Con (SOME ns) [])))
                else if n = INL camlPEG_nEList then
                  camlPtreeConversion_ptree_Expr camlPEG_nEList arg
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nEBase")))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEBase"))
        else if nterm = INL camlPEG_nERecUpdate then
          match args with
            [arg; lb; x; witht; upds; semi; rb] ->
                ignore_bind (expect_tok lb caml_lex_LbraceT) (
                ignore_bind (expect_tok witht caml_lex_WithT) (
                ignore_bind (expect_tok semi caml_lex_SemiT) (
                ignore_bind (expect_tok rb caml_lex_RbraceT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr x) (\e. camlPtreeConversion_bind
                    (ptree_Updates upds) (\us. camlPtreeConversion_bind
                    (ptree_Constr arg) (\cns. camlPtreeConversion_bind
                    (path_to_ns locs cns) (\ns.
                camlPtreeConversion_return (FOLDL (build_record_upd ns) e
                    us)))))))))
          | [arg; lb; x; witht; upds; rb] ->
                ignore_bind (expect_tok lb caml_lex_LbraceT) (
                ignore_bind (expect_tok witht caml_lex_WithT) (
                ignore_bind (expect_tok rb caml_lex_RbraceT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr x) (\e. camlPtreeConversion_bind
                    (ptree_Updates upds) (\us. camlPtreeConversion_bind
                    (ptree_Constr arg) (\cns. camlPtreeConversion_bind
                    (path_to_ns locs cns) (\ns.
                camlPtreeConversion_return (FOLDL (build_record_upd ns) e
                    us))))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nERecUpdate"))
        else if nterm = INL camlPEG_nEIndex then
          match args with
            [arg] -> camlPtreeConversion_ptree_Expr camlPEG_nEPrefix arg
          | [arg; idx] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEPrefix arg) (\pfx. camlPtreeConversion_bind
                  (ptree_Index idx) (\idx_expr.
                match idx_expr with
                  INL str_idx ->
                    camlPtreeConversion_return (build_funapp (ast_Var (Long
                        (implode "String") (Short (implode "get"))))
                              [pfx; str_idx])
                | INR arr_idx ->
                    camlPtreeConversion_return (build_funapp (ast_Var (Long
                        (implode "Array") (Short (implode "get"))))
                              [pfx; arr_idx])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEIndex"))
        else if nterm = INL camlPEG_nERecProj then
          match args with
            [arg] -> camlPtreeConversion_ptree_Expr camlPEG_nEIndex arg
          | [arg; dot1; cons; dot2; fn] ->
                ignore_bind (expect_tok dot1 caml_lex_DotT) (
                ignore_bind (expect_tok dot2 caml_lex_DotT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nEIndex arg) (\x. camlPtreeConversion_bind
                    (ptree_FieldName fn) (\f. camlPtreeConversion_bind
                    (ptree_Constr cons) (\cns. camlPtreeConversion_bind
                    (path_to_ns locs cns) (\ns.
                camlPtreeConversion_return (build_record_proj ns f x)))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nERecProj"))
        else if nterm = INL camlPEG_nERecCons then
          match args with
            [cons; lb; upds; semi; rb] ->
                ignore_bind (expect_tok lb caml_lex_LbraceT) (
                ignore_bind (expect_tok semi caml_lex_SemiT) (
                ignore_bind (expect_tok rb caml_lex_RbraceT)
                    (camlPtreeConversion_bind (ptree_Constr cons) (\path.
                    camlPtreeConversion_bind (ptree_Updates upds) (\us.
                build_record_cons path us)))))
          | [cons; lb; upds; rb] ->
                ignore_bind (expect_tok lb caml_lex_LbraceT) (
                ignore_bind (expect_tok rb caml_lex_RbraceT)
                    (camlPtreeConversion_bind (ptree_Constr cons) (\path.
                    camlPtreeConversion_bind (ptree_Updates upds) (\us.
                build_record_cons path us))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nERecCons"))
        else if nterm = INL camlPEG_nEAssert then
          match args with
            [assr; expr] ->
                ignore_bind (expect_tok assr caml_lex_AssertT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nERecProj expr) (\x.
                camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                    (Short (implode "assert")); x])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEAssert"))
        else if nterm = INL camlPEG_nELazy then
          match args with
            [lazy; expr] ->
                ignore_bind (expect_tok lazy caml_lex_LazyT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nERecProj expr) (\x.
                camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                    (Short (implode "lazy")); x])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nELazy"))
        else if nterm = INL camlPEG_nEConstr then
          match args with
            [consid; expr] ->
              camlPtreeConversion_bind (ptree_Constr consid) (\cns.
                  camlPtreeConversion_bind (path_to_ns locs cns) (\id.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nERecProj expr) (\x.
                camlPtreeConversion_return (compatCurryE id x))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEConstr"))
        else if nterm = INL camlPEG_nEFunapp then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nERecProj exp
          | [fexp; aexp] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEFunapp fexp) (\f. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nERecProj aexp) (\x.
                camlPtreeConversion_return (build_funapp f [x])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEFunapp"))
        else if nterm = INL camlPEG_nEApp then
          match args with
            [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\n.
                if n = INL camlPEG_nELazy then
                  camlPtreeConversion_ptree_Expr camlPEG_nELazy arg
                else if n = INL camlPEG_nEAssert then
                  camlPtreeConversion_ptree_Expr camlPEG_nEAssert arg
                else if n = INL camlPEG_nEConstr then
                  camlPtreeConversion_ptree_Expr camlPEG_nEConstr arg
                else if n = INL camlPEG_nEFunapp then
                  camlPtreeConversion_ptree_Expr camlPEG_nEFunapp arg
                else if n = INL camlPEG_nERecCons then
                  camlPtreeConversion_ptree_Expr camlPEG_nERecCons arg
                else if n = INL camlPEG_nERecProj then
                  camlPtreeConversion_ptree_Expr camlPEG_nERecProj arg
                else camlPtreeConversion_fail (locs,(implode
                    "Impolssible: nEApp")))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEApp"))
        else if nterm = INL camlPEG_nEPrefix then
          match args with
            [opn; expr] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEBase expr) (\x.
                camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                    (Short op); x])))
          | [arg] -> camlPtreeConversion_ptree_Expr camlPEG_nEBase arg
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEPrefix"))
        else if nterm = INL camlPEG_nENeg then
          match args with
            [pref; expr] ->
              camlPtreeConversion_bind (camlPtreeConversion_destLf pref)
                  (\lf. camlPtreeConversion_bind (camlPtreeConversion_option
                  (grammar_destTOK lf)) (\tk. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEUnclosed expr) (\x.
                if tk = caml_lex_MinusT then
                  camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                      (Short (implode "~-")); x])
                else if tk = caml_lex_MinusFT then
                  camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                      (Short (implode "~-.")); x])
                else if caml_lex_isSymbol tk then
                  let s = THE (destSymbol tk) in
                    camlPtreeConversion_return (ast_App ast_Opapp [ast_Var
                        (Short s); x])
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nEPrefix")))))
          | [arg] -> camlPtreeConversion_ptree_Expr camlPEG_nEUnclosed arg
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEPrefix"))
        else if nterm = INL camlPEG_nEShift then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nENeg exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nENeg lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEShift rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEShift"))
        else if nterm = INL camlPEG_nEMult then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEShift exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEMult lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEShift rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nMult"))
        else if nterm = INL camlPEG_nEAdd then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEMult exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEAdd lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEMult rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEAdd"))
        else if nterm = INL camlPEG_nECons then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEAdd exp
          | [lhs; colons; rhs] ->
                ignore_bind (expect_tok colons caml_lex_ColonsT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nEAdd lhs) (\x. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nECons rhs) (\y.
                camlPtreeConversion_return (ast_Con (SOME (Short (implode
                    "::"))) [x; y]))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nECons"))
        else if nterm = INL camlPEG_nECat then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nECons exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nECons lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nECat rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nECat"))
        else if nterm = INL camlPEG_nERel then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nECat exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nERel lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nECat rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nERel"))
        else if nterm = INL camlPEG_nEAnd then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nERel exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nERel lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEAnd rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEAnd"))
        else if nterm = INL camlPEG_nEOr then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEAnd exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEAnd lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEOr rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEOr"))
        else if nterm = INL camlPEG_nEHolInfix then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEOr exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEHolInfix lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEOr rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEHolInfix"))
        else if nterm = INL camlPEG_nEProd then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEHolInfix exp
          | CONS exp exps ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEHolInfix exp) (\x. camlPtreeConversion_bind
                  (ptree_ExprCommas exps) (\xs.
                camlPtreeConversion_return (ast_Con NONE (CONS x xs))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEProd"))
        else if nterm = INL camlPEG_nEAssign then
          match args with
            [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEProd exp
          | [lhs; opn; rhs] ->
              camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                  camlPEG_nEProd lhs) (\x. camlPtreeConversion_bind
                  (camlPtreeConversion_ptree_Expr camlPEG_nEAssign rhs) (\y.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Op opn)
                  (\op.
                camlPtreeConversion_return (build_binop op x y))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEAssign"))
        else if nterm = INL camlPEG_nEIf then
          match args with
            [ift; x; thent; y; elset; z] ->
                ignore_bind (expect_tok ift caml_lex_IfT) (
                ignore_bind (expect_tok thent caml_lex_ThenT) (
                ignore_bind (expect_tok elset caml_lex_ElseT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr x) (\x1. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nEIf y) (\y1.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nEIf z) (\z1.
                camlPtreeConversion_return (ast_If x1 y1 z1)))))))
          | [ift; x; thent; y] ->
                ignore_bind (expect_tok ift caml_lex_IfT) (
                ignore_bind (expect_tok thent caml_lex_ThenT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr x) (\x1. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nEIf y) (\y1.
                camlPtreeConversion_return (ast_If x1 y1 (ast_Con NONE
                    []))))))
          | [exp] -> camlPtreeConversion_ptree_Expr camlPEG_nEAssign exp
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEIf"))
        else if nterm = INL camlPEG_nESeq then
          match args with
            [x; semi; y] ->
                ignore_bind (expect_tok semi caml_lex_SemiT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nEIf x) (\x1. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr y) (\y1.
                camlPtreeConversion_return (ast_Let NONE x1 y1))))
          | [x] -> camlPtreeConversion_ptree_Expr camlPEG_nEIf x
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nESeq"))
        else if nterm = INL camlPEG_nELetRec then
          match args with
            [lett; rec; binds; int'; expr] ->
                ignore_bind (expect_tok lett caml_lex_LetT) (
                ignore_bind (expect_tok rec caml_lex_RecT) (
                ignore_bind (expect_tok int' caml_lex_InT)
                    (camlPtreeConversion_bind (ptree_LetRecBindings binds)
                    (\binds. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr) (\body.
                camlPtreeConversion_return (ast_Letrec (build_letrec binds)
                    body))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nELetRec"))
        else if nterm = INL camlPEG_nELet then
          match args with
            [lett; binds; int'; expr] ->
                ignore_bind (expect_tok lett caml_lex_LetT) (
                ignore_bind (expect_tok int' caml_lex_InT)
                    (camlPtreeConversion_bind (ptree_LetBindings binds)
                    (\binds. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr) (\body.
                camlPtreeConversion_return (build_lets body binds)))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nELet"))
        else if nterm = INL camlPEG_nEMatch then
          match args with
            [match'; expr; witht; pm] ->
                ignore_bind (expect_tok match' caml_lex_MatchT) (
                ignore_bind (expect_tok witht caml_lex_WithT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\x. camlPtreeConversion_bind
                    (ptree_PatternMatch pm) (\ps.
                camlPtreeConversion_return (build_match x (flatten_pmatch
                    ps))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEMatch"))
        else if nterm = INL camlPEG_nEFun then
          match args with
            [funt; params'; rarrow; expr] ->
                ignore_bind (expect_tok funt caml_lex_FunT) (
                ignore_bind (expect_tok rarrow caml_lex_RarrowT)
                    (camlPtreeConversion_bind (ptree_Patterns params') (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\x.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in fun expressions"))) (
                camlPtreeConversion_return (build_fun_lam x (FLAT ps)))))))
          | [funt; params'; colon; typ; rarrow; expr] ->
                ignore_bind (expect_tok funt caml_lex_FunT) (
                ignore_bind (expect_tok rarrow caml_lex_RarrowT)
                    (camlPtreeConversion_bind (ptree_Patterns params') (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\x. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Type typ) (\ty.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in fun expressions"))) (
                camlPtreeConversion_return (ast_Tannot (build_fun_lam x
                    (FLAT ps)) ty)))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEFun"))
        else if nterm = INL camlPEG_nEFunction then
          match args with
            [funct; pm] ->
                ignore_bind (expect_tok funct caml_lex_FunctionT)
                    (camlPtreeConversion_bind (ptree_PatternMatch pm) (\ps.
                camlPtreeConversion_return (build_function (flatten_pmatch
                    ps))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEFunction"))
        else if nterm = INL camlPEG_nETry then
          match args with
            [tryt; expr; witht; pm] ->
                ignore_bind (expect_tok tryt caml_lex_TryT) (
                ignore_bind (expect_tok witht caml_lex_WithT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\x. camlPtreeConversion_bind
                    (ptree_PatternMatch pm) (\ps.
                camlPtreeConversion_return (build_handle x (flatten_pmatch
                    ps))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nETry"))
        else if nterm = INL camlPEG_nEWhile then
          match args with
            [while; expr; dot; body; donet] ->
                ignore_bind (expect_tok while caml_lex_WhileT) (
                ignore_bind (expect_tok dot caml_lex_DoT) (
                ignore_bind (expect_tok donet caml_lex_DoneT)
                    (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\x. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr body) (\b.
                camlPtreeConversion_return (build_funapp (ast_Var (Short
                    (implode "while"))) [x; b]))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEWhile"))
        else if nterm = INL camlPEG_nEFor then
          match args with
            [for; ident; eq; ubd; updown; lbd; dot; body; donet] ->
                ignore_bind (expect_tok for caml_lex_ForT) (
                ignore_bind (expect_tok eq caml_lex_EqualT) (
                ignore_bind (expect_tok dot caml_lex_DoT)
                    (camlPtreeConversion_bind (camlPtreeConversion_destLf
                    updown) (\lf. camlPtreeConversion_bind
                    (camlPtreeConversion_option (grammar_destTOK lf)) (\tk.
                ignore_bind (if tk = caml_lex_ToT \/ tk = caml_lex_DowntoT
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Expected 'to' or 'downto'"))) (camlPtreeConversion_bind
                    (ptree_ValueName ident) (\id. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr ubd) (\u.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr lbd) (\l. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr body) (\b.
                camlPtreeConversion_return (build_funapp (ast_Var (Short
                    (implode "for")))
                              [ast_Con (SOME (bool2id (tk = caml_lex_ToT)))
                                  [];
                              ast_Var (Short id); u; l; b])))))))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nEFor"))
        else camlPtreeConversion_fail (locs,(implode "ptree_Expr"))) /\
   (ptree_LetRecBinding (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a let rec binding non-terminal"))) /\
   (ptree_LetRecBinding (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nLetRecBinding then
          match args with
            [id; pats; colon; type; eq; expr] ->
                ignore_bind (expect_tok colon caml_lex_ColonT) (
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (ptree_Patterns pats) (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    type) (\ty. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr) (\bd.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in let (rec) bindings"))) (
                camlPtreeConversion_return (nm,FLAT ps,ast_Tannot bd
                    ty))))))))
          | [id; pats; eq; expr] ->
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (ptree_Patterns pats) (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\bd.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in let (rec) bindings"))) (
                camlPtreeConversion_return (nm,FLAT ps,bd))))))
          | [id; colon; type; eq; expr] ->
                ignore_bind (expect_tok eq caml_lex_EqualT) (
                ignore_bind (expect_tok colon caml_lex_ColonT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    type) (\ty. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr) (\bd.
                camlPtreeConversion_return (nm,[],ast_Tannot bd ty))))))
          | [id; eq; expr] ->
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr expr) (\bd.
                camlPtreeConversion_return (nm,[],bd))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nLetRecBinding"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a let rec binding non-terminal"))) /\
   (ptree_LetRecBindings (Lf (_,locs)) =
          camlPtreeConversion_fail (locs,(implode
              "Expected a list of let rec bindings non-terminal"))) /\
   (ptree_LetRecBindings (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nLetRecBindings then
          match args with
            [rec] ->
              camlPtreeConversion_fmap (\r. [r]) (ptree_LetRecBinding rec)
          | [rec; andt; recs] ->
                ignore_bind (expect_tok andt caml_lex_AndT)
                    (camlPtreeConversion_bind (ptree_LetRecBinding rec) (\r.
                    camlPtreeConversion_bind (ptree_LetRecBindings recs) (\rs.
                camlPtreeConversion_return (CONS r rs))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nLetRecBindings"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a list of let rec bindings non-terminal"))) /\
   (ptree_LetBinding (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a let binding non-terminal"))) /\
   (ptree_LetBinding (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nLetBinding then
          match args with
            [pat; eq; bod] ->
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Pattern pat) (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr bod) (\bd.
                match ps with
                  [p] -> camlPtreeConversion_return (INL (p,bd))
                | _ ->
                  camlPtreeConversion_fail (locs,(implode
                      "Or-patterns are not allowed in let (rec) bindings")))))
          | [id; pats; eq; bod] ->
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (ptree_Patterns pats) (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr bod) (\bd.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in let (rec) bindings"))) (
                camlPtreeConversion_return (INR (nm,FLAT ps,bd)))))))
          | [id; colon; type; eq; bod] ->
                ignore_bind (expect_tok eq caml_lex_EqualT) (
                ignore_bind (expect_tok colon caml_lex_ColonT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    type) (\ty. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr bod) (\bd.
                camlPtreeConversion_return (INL (INR (ast_Pvar
                    nm),ast_Tannot bd ty)))))))
          | [id; pats; colon; type; eq; bod] ->
                ignore_bind (expect_tok eq caml_lex_EqualT) (
                ignore_bind (expect_tok colon caml_lex_ColonT)
                    (camlPtreeConversion_bind (ptree_ValueName id) (\nm.
                    camlPtreeConversion_bind (ptree_Patterns pats) (\ps.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Type
                    type) (\ty. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr bod) (\bd.
                ignore_bind (if ALL (\p. match p with [_] -> T | _ -> F) ps
                    then camlPtreeConversion_return one else
                    camlPtreeConversion_fail (locs,(implode
                    "Or-patterns are not allowed in let (rec) bindings"))) (
                camlPtreeConversion_return (INR (nm,FLAT ps,ast_Tannot bd
                    ty)))))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nLetBinding"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a let binding non-terminal"))) /\
   (ptree_LetBindings (Lf (_,locs)) =
         camlPtreeConversion_fail (locs,(implode
             "Expected a list of let bindings non-terminal"))) /\
   (ptree_LetBindings (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nLetBindings then
          match args with
            [letb] ->
              camlPtreeConversion_fmap (\l. [l]) (ptree_LetBinding letb)
          | [letb; andt; lets] ->
                ignore_bind (expect_tok andt caml_lex_AndT)
                    (camlPtreeConversion_bind (ptree_LetBinding letb) (\r.
                    camlPtreeConversion_bind (ptree_LetBindings lets) (\rs.
                camlPtreeConversion_return (CONS r rs))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nLetBindings"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a list of let bindings non-terminal"))) /\
   (ptree_PatternMatches (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a pattern-matches non-terminal"))) /\
   (ptree_PatternMatches (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nPatternMatches then
          match args with
            [
             // urk: these cases overlap
             a; b; c; d; e] ->
              let pat = a in let whent = b in let whenx = c in let rarrow =
                  d in let body = e in camlPtreeConversion_choice (
                  ignore_bind (expect_tok rarrow caml_lex_RarrowT) (
                  ignore_bind (expect_tok whent caml_lex_WhenT)
                      (camlPtreeConversion_bind
                      (camlPtreeConversion_ptree_Pattern pat) (\p.
                      camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                      camlPEG_nExpr body) (\x. camlPtreeConversion_bind
                      (camlPtreeConversion_ptree_Expr camlPEG_nExpr whenx) (\w.
                  camlPtreeConversion_return [p,x,SOME w]))))))
              (let pat = a in let rarrow = b in let body = c in let bar = d
                  in let pms = e in
                  ignore_bind (expect_tok rarrow caml_lex_RarrowT) (
                  ignore_bind (expect_tok bar caml_lex_BarT)
                      (camlPtreeConversion_bind
                      (camlPtreeConversion_ptree_Pattern pat) (\p.
                      camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                      camlPEG_nExpr body) (\x. camlPtreeConversion_bind
                      (ptree_PatternMatches pms) (\ps.
                  camlPtreeConversion_return (CONS (p,x,NONE) ps)))))))
          | [pat; whent; whenx; rarrow; body; bar; pms] ->
                ignore_bind (expect_tok rarrow caml_lex_RarrowT) (
                ignore_bind (expect_tok whent caml_lex_WhenT)
                    (camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Pattern pat) (\p.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr body) (\x. camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Expr camlPEG_nExpr whenx) (\w.
                ignore_bind (expect_tok bar caml_lex_BarT)
                    (camlPtreeConversion_bind (ptree_PatternMatches pms) (\ps.
                camlPtreeConversion_return (CONS (p,x,SOME w) ps))))))))
          | [pat; rarrow; body] ->
                ignore_bind (expect_tok rarrow caml_lex_RarrowT)
                    (camlPtreeConversion_bind
                    (camlPtreeConversion_ptree_Pattern pat) (\p.
                    camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                    camlPEG_nExpr body) (\x.
                camlPtreeConversion_return [p,x,NONE])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPatternMatches"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a pattern-matches non-terminal"))) /\
   (ptree_PatternMatch (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a pattern-match non-terminal"))) /\
   (ptree_PatternMatch (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nPatternMatch then
          match args with
            [bar; pms] ->
                ignore_bind (expect_tok bar caml_lex_BarT) (
                ptree_PatternMatches pms)
          | [pms] -> ptree_PatternMatches pms
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nPatternMatch"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a pattern-match non-terminal"))) /\
   (ptree_ExprList [] =
        camlPtreeConversion_fail (unknown_loc,(implode
            "Expression lists cannot be empty"))) /\
   (ptree_ExprList [t] =
           ignore_bind (expect_tok t caml_lex_RbrackT) (
           camlPtreeConversion_return [])) /\
   (ptree_ExprList (CONS x xs) = camlPtreeConversion_choice (
           ignore_bind (expect_tok x caml_lex_SemiT) (
           ptree_ExprList xs))
         (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
             camlPEG_nEIf x) (\y. camlPtreeConversion_bind (ptree_ExprList xs)
             (\ys.
           camlPtreeConversion_return (CONS y ys))))) /\
   (ptree_ExprCommas [] = camlPtreeConversion_return []) /\
   (ptree_ExprCommas (CONS x xs) = camlPtreeConversion_choice (
          ignore_bind (expect_tok x caml_lex_CommaT) (
          ptree_ExprCommas xs))
        (camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
            camlPEG_nEHolInfix x) (\y. camlPtreeConversion_bind
            (ptree_ExprCommas xs) (\ys.
          camlPtreeConversion_return (CONS y ys))))) /\
   (ptree_Update (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected an update non-terminal"))) /\
   (ptree_Update (Nd (nterm,locs) args) =
         if nterm = INL camlPEG_nUpdate then
           match args with
             [fd; eq; expr] ->
                 ignore_bind (expect_tok eq caml_lex_EqualT)
                     (camlPtreeConversion_bind (ptree_FieldName fd) (\f.
                     camlPtreeConversion_bind (camlPtreeConversion_ptree_Expr
                     camlPEG_nEIf expr) (\x.
                 camlPtreeConversion_return (f,x))))
           | _ -> camlPtreeConversion_fail (locs,(implode
               "Impossible: nUpdate"))
         else camlPtreeConversion_fail (locs,(implode
             "Expected an update non-terminal"))) /\
   (ptree_Updates (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected an updates non-terminal"))) /\
   (ptree_Updates (Nd (nterm,locs) args) =
         if nterm = INL camlPEG_nUpdates then
           match args with
             [upd] -> camlPtreeConversion_fmap (\u. [u]) (ptree_Update upd)
           | [upd; semi; upds] ->
                 ignore_bind (expect_tok semi caml_lex_SemiT)
                     (camlPtreeConversion_bind (ptree_Update upd) (\u.
                     camlPtreeConversion_bind (ptree_Updates upds) (\us.
                 camlPtreeConversion_return (CONS u us))))
           | _ -> camlPtreeConversion_fail (locs,(implode
               "Impossible: nUpdates"))
         else camlPtreeConversion_fail (locs,(implode
             "Expected an updates non-terminal"))) /\
   (ptree_Index (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected an index non-terminal"))) /\
   (ptree_Index (Nd (nterm,locs) args) =
         if nterm = INL camlPEG_nArrIdx then
           match args with
             [dott; lpar; expr; rpar] ->
                 ignore_bind (expect_tok dott caml_lex_DotT) (
                 ignore_bind (expect_tok lpar caml_lex_LparT) (
                 ignore_bind (expect_tok rpar caml_lex_RparT) (
                 camlPtreeConversion_fmap INR
                     (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr))))
           | _ -> camlPtreeConversion_fail (locs,(implode
               "Impossible: nArrIdx"))
         else if nterm = INL camlPEG_nStrIdx then
           match args with
             [dott; lbrack; expr; rbrack] ->
                 ignore_bind (expect_tok dott caml_lex_DotT) (
                 ignore_bind (expect_tok lbrack caml_lex_LbrackT) (
                 ignore_bind (expect_tok rbrack caml_lex_RbrackT) (
                 camlPtreeConversion_fmap INL
                     (camlPtreeConversion_ptree_Expr camlPEG_nExpr expr))))
           | _ -> camlPtreeConversion_fail (locs,(implode
               "Impossible: nStrIdx"))
         else camlPtreeConversion_fail (locs,(implode
             "Expected an index non-terminal")))`;;

(* Tidy up the list bits of the induction theorem.
 *)

(* HOL4 camlPtreeConversionScript.sml:2361-2362: HOL4 computes this
   statement *)
(* [allow_rebind] *)
let ptree_Expr_ind = prove
 (`!(P0:camlNT->(caml_lex_token,camlNT,locs)parsetree->bool)
  (P1:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P2:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P3:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P4:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P5:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P6:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P7:((caml_lex_token,camlNT,locs)parsetree) list->bool)
  (P8:((caml_lex_token,camlNT,locs)parsetree) list->bool)
  (P9:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P10:(caml_lex_token,camlNT,locs)parsetree->bool)
  (P11:(caml_lex_token,camlNT,locs)parsetree->bool). (!(et:camlNT)
  (v03:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P0 et (Lf
  (v03,locs))) /\ (!(et:camlNT) (nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(for:(caml_lex_token,camlNT,locs)parsetree)
  (ident:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (ubd:(caml_lex_token,camlNT,locs)parsetree)
  (updown:(caml_lex_token,camlNT,locs)parsetree)
  (lbd:(caml_lex_token,camlNT,locs)parsetree)
  (dot:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree)
  (donet:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFor /\ nterm
  = INL camlPEG_nEFor /\ args = [for; ident; eq; ubd; updown; lbd; dot; body;
  donet] ==> P0 camlPEG_nExpr body)
  /\ (!(for:(caml_lex_token,camlNT,locs)parsetree)
  (ident:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (ubd:(caml_lex_token,camlNT,locs)parsetree)
  (updown:(caml_lex_token,camlNT,locs)parsetree)
  (lbd:(caml_lex_token,camlNT,locs)parsetree)
  (dot:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree)
  (donet:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFor /\ nterm
  = INL camlPEG_nEFor /\ args = [for; ident; eq; ubd; updown; lbd; dot; body;
  donet] ==> P0 camlPEG_nExpr lbd)
  /\ (!(for:(caml_lex_token,camlNT,locs)parsetree)
  (ident:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (ubd:(caml_lex_token,camlNT,locs)parsetree)
  (updown:(caml_lex_token,camlNT,locs)parsetree)
  (lbd:(caml_lex_token,camlNT,locs)parsetree)
  (dot:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree)
  (donet:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFor /\ nterm
  = INL camlPEG_nEFor /\ args = [for; ident; eq; ubd; updown; lbd; dot; body;
  donet] ==> P0 camlPEG_nExpr ubd)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (rb:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecUpdate
  /\ nterm = INL camlPEG_nERecUpdate /\ args = [arg; lb; x; witht; upds;
  semi; rb] ==> P0 camlPEG_nExpr x)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (rb:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecUpdate
  /\ nterm = INL camlPEG_nERecUpdate /\ args = [arg; lb; x; witht; upds;
  semi; rb] ==> P10 upds) /\ (!(funt:(caml_lex_token,camlNT,locs)parsetree)
  (params':(caml_lex_token,camlNT,locs)parsetree)
  (rarrow:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (rarrow':(caml_lex_token,camlNT,locs)parsetree)
  (expr':(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFun /\ nterm
  = INL camlPEG_nEFun /\ args = [funt; params'; rarrow; expr; rarrow'; expr']
  ==> P0 camlPEG_nExpr expr')
  /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (thent:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree)
  (elset:(caml_lex_token,camlNT,locs)parsetree)
  (z:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIf /\ nterm = INL
  camlPEG_nEIf /\ args = [ift; x; thent; y; elset; z] ==> P0 camlPEG_nEIf z)
  /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (thent:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree)
  (elset:(caml_lex_token,camlNT,locs)parsetree)
  (z:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIf /\ nterm = INL
  camlPEG_nEIf /\ args = [ift; x; thent; y; elset; z] ==> P0 camlPEG_nEIf y)
  /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (thent:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree)
  (elset:(caml_lex_token,camlNT,locs)parsetree)
  (z:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIf /\ nterm = INL
  camlPEG_nEIf /\ args = [ift; x; thent; y; elset; z] ==> P0 camlPEG_nExpr x)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecUpdate
  /\ nterm = INL camlPEG_nERecUpdate /\ args = [arg; lb; x; witht; upds;
  semi] ==> P0 camlPEG_nExpr x)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecUpdate
  /\ nterm = INL camlPEG_nERecUpdate /\ args = [arg; lb; x; witht; upds;
  semi] ==> P10 upds) /\ (!(while:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (dot:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree)
  (donet:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEWhile
  /\ nterm = INL camlPEG_nEWhile /\ args = [while; expr; dot; body; donet]
  ==> P0 camlPEG_nExpr body)
  /\ (!(while:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (dot:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree)
  (donet:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEWhile
  /\ nterm = INL camlPEG_nEWhile /\ args = [while; expr; dot; body; donet]
  ==> P0 camlPEG_nExpr expr)
  /\ (!(lett:(caml_lex_token,camlNT,locs)parsetree)
  (rec:(caml_lex_token,camlNT,locs)parsetree)
  (binds:(caml_lex_token,camlNT,locs)parsetree)
  (int':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nELetRec
  /\ nterm = INL camlPEG_nELetRec /\ args = [lett; rec; binds; int'; expr]
  ==> P0 camlPEG_nExpr expr)
  /\ (!(lett:(caml_lex_token,camlNT,locs)parsetree)
  (rec:(caml_lex_token,camlNT,locs)parsetree)
  (binds:(caml_lex_token,camlNT,locs)parsetree)
  (int':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nELetRec
  /\ nterm = INL camlPEG_nELetRec /\ args = [lett; rec; binds; int'; expr]
  ==> P2 binds) /\ (!(cons:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (rb:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecCons /\ nterm
  = INL camlPEG_nERecCons /\ args = [cons; lb; upds; semi; rb] ==> P10 upds)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (dot1:(caml_lex_token,camlNT,locs)parsetree)
  (cons:(caml_lex_token,camlNT,locs)parsetree)
  (dot2:(caml_lex_token,camlNT,locs)parsetree)
  (fn:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecProj /\ nterm
  = INL camlPEG_nERecProj /\ args = [arg; dot1; cons; dot2; fn] ==> P0
  camlPEG_nEIndex arg) /\ (!(lpar:(caml_lex_token,camlNT,locs)parsetree)
  (rpar:(caml_lex_token,camlNT,locs)parsetree)
  (rpar':(caml_lex_token,camlNT,locs)parsetree)
  (typ:(caml_lex_token,camlNT,locs)parsetree)
  (rpar'':(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEBase
  /\ nterm = INL camlPEG_nEBase /\ args = [lpar; rpar; rpar'; typ; rpar'']
  ==> P0 camlPEG_nExpr rpar)
  /\ (!(tryt:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (pm:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nETry /\ nterm =
  INL camlPEG_nETry /\ args = [tryt; expr; witht; pm] ==> P0 camlPEG_nExpr
  expr) /\ (!(tryt:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (pm:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nETry /\ nterm =
  INL camlPEG_nETry /\ args = [tryt; expr; witht; pm] ==> P6 pm)
  /\ (!(funt:(caml_lex_token,camlNT,locs)parsetree)
  (params':(caml_lex_token,camlNT,locs)parsetree)
  (rarrow:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFun /\ nterm =
  INL camlPEG_nEFun /\ args = [funt; params'; rarrow; expr] ==> P0
  camlPEG_nExpr expr) /\ (!(match':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (pm:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEMatch /\ nterm =
  INL camlPEG_nEMatch /\ args = [match'; expr; witht; pm] ==> P0
  camlPEG_nExpr expr) /\ (!(match':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (witht:(caml_lex_token,camlNT,locs)parsetree)
  (pm:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEMatch /\ nterm =
  INL camlPEG_nEMatch /\ args = [match'; expr; witht; pm] ==> P6 pm)
  /\ (!(lett:(caml_lex_token,camlNT,locs)parsetree)
  (binds:(caml_lex_token,camlNT,locs)parsetree)
  (int':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nELet /\ nterm =
  INL camlPEG_nELet /\ args = [lett; binds; int'; expr] ==> P0 camlPEG_nExpr
  expr) /\ (!(lett:(caml_lex_token,camlNT,locs)parsetree)
  (binds:(caml_lex_token,camlNT,locs)parsetree)
  (int':(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nELet /\ nterm =
  INL camlPEG_nELet /\ args = [lett; binds; int'; expr] ==> P4 binds)
  /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (thent:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIf /\ nterm = INL
  camlPEG_nEIf /\ args = [ift; x; thent; y] ==> P0 camlPEG_nEIf y)
  /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree)
  (x:(caml_lex_token,camlNT,locs)parsetree)
  (thent:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIf /\ nterm = INL
  camlPEG_nEIf /\ args = [ift; x; thent; y] ==> P0 camlPEG_nExpr x)
  /\ (!(cons:(caml_lex_token,camlNT,locs)parsetree)
  (lb:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERecCons
  /\ nterm = INL camlPEG_nERecCons /\ args = [cons; lb; upds; semi] ==> P10
  upds) /\ (!(x:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nESeq /\ nterm =
  INL camlPEG_nESeq /\ args = [x; semi; y] ==> P0 camlPEG_nEIf x)
  /\ (!(x:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (y:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nESeq /\ nterm =
  INL camlPEG_nESeq /\ args = [x; semi; y] ==> P0 camlPEG_nExpr y)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAssign /\ nterm
  = INL camlPEG_nEAssign /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEAssign
  rhs) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAssign /\ nterm
  = INL camlPEG_nEAssign /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEProd exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEHolInfix
  /\ nterm = INL camlPEG_nEHolInfix /\ args = [exp; opn; rhs] ==> P0
  camlPEG_nEHolInfix exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEHolInfix
  /\ nterm = INL camlPEG_nEHolInfix /\ args = [exp; opn; rhs] ==> P0
  camlPEG_nEOr rhs) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEOr /\ nterm =
  INL camlPEG_nEOr /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEAnd exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEOr /\ nterm =
  INL camlPEG_nEOr /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEOr rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAnd /\ nterm =
  INL camlPEG_nEAnd /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEAnd rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAnd /\ nterm =
  INL camlPEG_nEAnd /\ args = [exp; opn; rhs] ==> P0 camlPEG_nERel exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERel /\ nterm =
  INL camlPEG_nERel /\ args = [exp; opn; rhs] ==> P0 camlPEG_nECat rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nERel /\ nterm =
  INL camlPEG_nERel /\ args = [exp; opn; rhs] ==> P0 camlPEG_nERel exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nECat /\ nterm =
  INL camlPEG_nECat /\ args = [exp; opn; rhs] ==> P0 camlPEG_nECat rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nECat /\ nterm =
  INL camlPEG_nECat /\ args = [exp; opn; rhs] ==> P0 camlPEG_nECons exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (colons:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nECons /\ nterm =
  INL camlPEG_nECons /\ args = [exp; colons; rhs] ==> P0 camlPEG_nEAdd exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (colons:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nECons /\ nterm =
  INL camlPEG_nECons /\ args = [exp; colons; rhs] ==> P0 camlPEG_nECons rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAdd /\ nterm =
  INL camlPEG_nEAdd /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEAdd exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAdd /\ nterm =
  INL camlPEG_nEAdd /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEMult rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEMult /\ nterm =
  INL camlPEG_nEMult /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEMult exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEMult /\ nterm =
  INL camlPEG_nEMult /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEShift rhs)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEShift /\ nterm
  = INL camlPEG_nEShift /\ args = [exp; opn; rhs] ==> P0 camlPEG_nENeg exp)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (opn:(caml_lex_token,camlNT,locs)parsetree)
  (rhs:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEShift /\ nterm
  = INL camlPEG_nEShift /\ args = [exp; opn; rhs] ==> P0 camlPEG_nEShift rhs)
  /\ (!(lpar:(caml_lex_token,camlNT,locs)parsetree)
  (rpar:(caml_lex_token,camlNT,locs)parsetree)
  (rpar':(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEBase /\ nterm
  = INL camlPEG_nEBase /\ args = [lpar; rpar; rpar'] ==> P0 camlPEG_nExpr
  rpar) /\ (!(funct:(caml_lex_token,camlNT,locs)parsetree)
  (pm:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFunction
  /\ nterm = INL camlPEG_nEFunction /\ args = [funct; pm] ==> P6 pm)
  /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (v81:(caml_lex_token,camlNT,locs)parsetree)
  (v91:((caml_lex_token,camlNT,locs)parsetree) list). et = camlPEG_nEProd
  /\ nterm = INL camlPEG_nEProd /\ args = CONS exp (CONS v81 v91) ==> P0
  camlPEG_nEHolInfix exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (v81:(caml_lex_token,camlNT,locs)parsetree)
  (v91:((caml_lex_token,camlNT,locs)parsetree) list). et = camlPEG_nEProd
  /\ nterm = INL camlPEG_nEProd /\ args = CONS exp (CONS v81 v91) ==> P8
  (CONS v81 v91)) /\ (!(pref:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nENeg /\ nterm =
  INL camlPEG_nENeg /\ args = [pref; expr] ==> P0 camlPEG_nEUnclosed expr)
  /\ (!(opn:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEPrefix
  /\ nterm = INL camlPEG_nEPrefix /\ args = [opn; expr] ==> P0 camlPEG_nEBase
  expr) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (aexp:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFunapp
  /\ nterm = INL camlPEG_nEFunapp /\ args = [exp; aexp] ==> P0
  camlPEG_nEFunapp exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree)
  (aexp:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEFunapp
  /\ nterm = INL camlPEG_nEFunapp /\ args = [exp; aexp] ==> P0
  camlPEG_nERecProj aexp) /\ (!(consid:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEConstr
  /\ nterm = INL camlPEG_nEConstr /\ args = [consid; expr] ==> P0
  camlPEG_nERecProj expr) /\ (!(lazy:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nELazy /\ nterm
  = INL camlPEG_nELazy /\ args = [lazy; expr] ==> P0 camlPEG_nERecProj expr)
  /\ (!(assr:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEAssert
  /\ nterm = INL camlPEG_nEAssert /\ args = [assr; expr] ==> P0
  camlPEG_nERecProj expr) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (idx:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIndex /\ nterm
  = INL camlPEG_nEIndex /\ args = [arg; idx] ==> P0 camlPEG_nEPrefix arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree)
  (idx:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEIndex /\ nterm
  = INL camlPEG_nEIndex /\ args = [arg; idx] ==> P11 idx)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nERecProj arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nERecCons arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nEFunapp arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nEConstr arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nEAssert arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEApp
  /\ nterm = INL camlPEG_nEApp /\ args = [arg] ==> P0 camlPEG_nELazy arg)
  /\ (!(lpar:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEBase
  /\ nterm = INL camlPEG_nEBase /\ args = [lpar] ==> P0 camlPEG_nEList lpar)
  /\ (!(lpar:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEBase
  /\ nterm = INL camlPEG_nEBase /\ args = [lpar] ==> P0 camlPEG_nERecUpdate
  lpar) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nEApp arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nEFor arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nEWhile arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nETry arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nEFunction arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree).
  et = camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg]
  ==> P0 camlPEG_nEFun arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree).
  et = camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg]
  ==> P0 camlPEG_nEMatch arg)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nEUnclosed
  /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0 camlPEG_nELetRec
  arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEUnclosed /\ nterm = INL camlPEG_nEUnclosed /\ args = [arg] ==> P0
  camlPEG_nELet arg) /\ (!(x:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nESeq /\ nterm = INL camlPEG_nESeq /\ args = [x] ==> P0
  camlPEG_nEIf x) /\ (!(ift:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEIf /\ nterm = INL camlPEG_nEIf /\ args = [ift] ==> P0
  camlPEG_nEAssign ift) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et
  = camlPEG_nEAssign /\ nterm = INL camlPEG_nEAssign /\ args = [exp] ==> P0
  camlPEG_nEProd exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEProd /\ nterm = INL camlPEG_nEProd /\ args = [exp] ==> P0
  camlPEG_nEHolInfix exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree).
  et = camlPEG_nEHolInfix /\ nterm = INL camlPEG_nEHolInfix /\ args = [exp]
  ==> P0 camlPEG_nEOr exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree).
  et = camlPEG_nEOr /\ nterm = INL camlPEG_nEOr /\ args = [exp] ==> P0
  camlPEG_nEAnd exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEAnd /\ nterm = INL camlPEG_nEAnd /\ args = [exp] ==> P0
  camlPEG_nERel exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nERel /\ nterm = INL camlPEG_nERel /\ args = [exp] ==> P0
  camlPEG_nECat exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nECat /\ nterm = INL camlPEG_nECat /\ args = [exp] ==> P0
  camlPEG_nECons exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nECons /\ nterm = INL camlPEG_nECons /\ args = [exp] ==> P0
  camlPEG_nEAdd exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEAdd /\ nterm = INL camlPEG_nEAdd /\ args = [exp] ==> P0
  camlPEG_nEMult exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEMult /\ nterm = INL camlPEG_nEMult /\ args = [exp] ==> P0
  camlPEG_nEShift exp) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEShift /\ nterm = INL camlPEG_nEShift /\ args = [exp] ==> P0
  camlPEG_nENeg exp) /\ (!(pref:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nENeg /\ nterm = INL camlPEG_nENeg /\ args = [pref] ==> P0
  camlPEG_nEUnclosed pref) /\ (!(opn:(caml_lex_token,camlNT,locs)parsetree).
  et = camlPEG_nEPrefix /\ nterm = INL camlPEG_nEPrefix /\ args = [opn] ==>
  P0 camlPEG_nEBase opn) /\ (!(exp:(caml_lex_token,camlNT,locs)parsetree). et
  = camlPEG_nEFunapp /\ nterm = INL camlPEG_nEFunapp /\ args = [exp] ==> P0
  camlPEG_nERecProj exp) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et
  = camlPEG_nERecProj /\ nterm = INL camlPEG_nERecProj /\ args = [arg] ==> P0
  camlPEG_nEIndex arg) /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et =
  camlPEG_nEIndex /\ nterm = INL camlPEG_nEIndex /\ args = [arg] ==> P0
  camlPEG_nEPrefix arg) /\ (!(lbrack:(caml_lex_token,camlNT,locs)parsetree)
  (rest:((caml_lex_token,camlNT,locs)parsetree) list). et = camlPEG_nEList
  /\ nterm = INL camlPEG_nEList /\ args = CONS lbrack rest ==> P7 rest)
  /\ (!(arg:(caml_lex_token,camlNT,locs)parsetree). et = camlPEG_nExpr
  /\ nterm = INL camlPEG_nExpr /\ args = [arg] ==> P0 camlPEG_nESeq arg) ==>
  P0 et (Nd (nterm,locs) args))
  /\ (!(v11:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P1 (Lf
  (v11,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(id:(caml_lex_token,camlNT,locs)parsetree)
  (pats:(caml_lex_token,camlNT,locs)parsetree)
  (colon:(caml_lex_token,camlNT,locs)parsetree)
  (type:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBinding /\ args = [id; pats; colon; type; eq; expr] ==> P0
  camlPEG_nExpr expr) /\ (!(id:(caml_lex_token,camlNT,locs)parsetree)
  (pats:(caml_lex_token,camlNT,locs)parsetree)
  (colon:(caml_lex_token,camlNT,locs)parsetree)
  (type:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBinding /\ args = [id; pats; colon; type; eq] ==> P0
  camlPEG_nExpr eq) /\ (!(id:(caml_lex_token,camlNT,locs)parsetree)
  (pats:(caml_lex_token,camlNT,locs)parsetree)
  (colon:(caml_lex_token,camlNT,locs)parsetree)
  (type:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBinding /\ args = [id; pats; colon; type] ==> P0
  camlPEG_nExpr type) /\ (!(id:(caml_lex_token,camlNT,locs)parsetree)
  (pats:(caml_lex_token,camlNT,locs)parsetree)
  (colon:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBinding /\ args = [id; pats; colon] ==> P0 camlPEG_nExpr
  colon) ==> P1 (Nd (nterm,locs) args))
  /\ (!(v2:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P2 (Lf
  (v2,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(rec:(caml_lex_token,camlNT,locs)parsetree)
  (andt:(caml_lex_token,camlNT,locs)parsetree)
  (recs:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBindings /\ args = [rec; andt; recs] ==> P1 rec)
  /\ (!(rec:(caml_lex_token,camlNT,locs)parsetree)
  (andt:(caml_lex_token,camlNT,locs)parsetree)
  (recs:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBindings /\ args = [rec; andt; recs] ==> P2 recs)
  /\ (!(rec:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetRecBindings /\ args = [rec] ==> P1 rec) ==> P2 (Nd (nterm,locs)
  args)) /\ (!(v3:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P3 (Lf
  (v3,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (bod:(caml_lex_token,camlNT,locs)parsetree)
  (bod':(caml_lex_token,camlNT,locs)parsetree)
  (bod'':(caml_lex_token,camlNT,locs)parsetree)
  (bod1:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBinding /\ args = [pat; eq; bod; bod'; bod''; bod1] ==> P0
  camlPEG_nExpr bod1) /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (bod:(caml_lex_token,camlNT,locs)parsetree)
  (bod':(caml_lex_token,camlNT,locs)parsetree)
  (bod'':(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBinding /\ args = [pat; eq; bod; bod'; bod''] ==> P0
  camlPEG_nExpr bod'') /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (bod:(caml_lex_token,camlNT,locs)parsetree)
  (bod':(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBinding /\ args = [pat; eq; bod; bod'] ==> P0 camlPEG_nExpr
  bod') /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (bod:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBinding /\ args = [pat; eq; bod] ==> P0 camlPEG_nExpr bod) ==>
  P3 (Nd (nterm,locs) args)) /\ (!(v4:(caml_lex_token,camlNT)grammar_symbol)
  (locs:locs). P4 (Lf (v4,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(letb:(caml_lex_token,camlNT,locs)parsetree)
  (andt:(caml_lex_token,camlNT,locs)parsetree)
  (lets:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBindings /\ args = [letb; andt; lets] ==> P3 letb)
  /\ (!(letb:(caml_lex_token,camlNT,locs)parsetree)
  (andt:(caml_lex_token,camlNT,locs)parsetree)
  (lets:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBindings /\ args = [letb; andt; lets] ==> P4 lets)
  /\ (!(letb:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nLetBindings /\ args = [letb] ==> P3 letb) ==> P4 (Nd (nterm,locs)
  args)) /\ (!(v5:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P5 (Lf
  (v5,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(a:(caml_lex_token,camlNT,locs)parsetree)
  (b:(caml_lex_token,camlNT,locs)parsetree)
  (c:(caml_lex_token,camlNT,locs)parsetree)
  (d:(caml_lex_token,camlNT,locs)parsetree)
  (e:(caml_lex_token,camlNT,locs)parsetree)
  (bar:(caml_lex_token,camlNT,locs)parsetree)
  (pms:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [a; b; c; d; e; bar; pms] ==> P0
  camlPEG_nExpr e) /\ (!(a:(caml_lex_token,camlNT,locs)parsetree)
  (b:(caml_lex_token,camlNT,locs)parsetree)
  (c:(caml_lex_token,camlNT,locs)parsetree)
  (d:(caml_lex_token,camlNT,locs)parsetree)
  (e:(caml_lex_token,camlNT,locs)parsetree)
  (bar:(caml_lex_token,camlNT,locs)parsetree)
  (pms:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [a; b; c; d; e; bar; pms] ==> P0
  camlPEG_nExpr c) /\ (!(a:(caml_lex_token,camlNT,locs)parsetree)
  (b:(caml_lex_token,camlNT,locs)parsetree)
  (c:(caml_lex_token,camlNT,locs)parsetree)
  (d:(caml_lex_token,camlNT,locs)parsetree)
  (e:(caml_lex_token,camlNT,locs)parsetree)
  (bar:(caml_lex_token,camlNT,locs)parsetree)
  (pms:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [a; b; c; d; e; bar; pms] ==> P5 pms)
  /\ (!(pat':(caml_lex_token,camlNT,locs)parsetree)
  (rarrow':(caml_lex_token,camlNT,locs)parsetree)
  (body':(caml_lex_token,camlNT,locs)parsetree)
  (bar:(caml_lex_token,camlNT,locs)parsetree)
  (pms:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [pat'; rarrow'; body'; bar; pms] ==> P5
  pms) /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (whent:(caml_lex_token,camlNT,locs)parsetree)
  (whenx:(caml_lex_token,camlNT,locs)parsetree)
  (rarrow:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [pat; whent; whenx; rarrow; body] ==> P0
  camlPEG_nExpr body) /\ (!(pat:(caml_lex_token,camlNT,locs)parsetree)
  (whent:(caml_lex_token,camlNT,locs)parsetree)
  (whenx:(caml_lex_token,camlNT,locs)parsetree)
  (rarrow:(caml_lex_token,camlNT,locs)parsetree)
  (body:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [pat; whent; whenx; rarrow; body] ==> P0
  camlPEG_nExpr whenx) /\ (!(a:(caml_lex_token,camlNT,locs)parsetree)
  (b:(caml_lex_token,camlNT,locs)parsetree)
  (c:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatches /\ args = [a; b; c] ==> P0 camlPEG_nExpr c) ==> P5
  (Nd (nterm,locs) args)) /\ (!(v6:(caml_lex_token,camlNT)grammar_symbol)
  (locs:locs). P6 (Lf (v6,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(bar:(caml_lex_token,camlNT,locs)parsetree)
  (pms:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatch /\ args = [bar; pms] ==> P5 pms)
  /\ (!(bar:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nPatternMatch /\ args = [bar] ==> P5 bar) ==> P6 (Nd (nterm,locs)
  args)) /\ P7 [] /\ (!(t:(caml_lex_token,camlNT,locs)parsetree). P7 [t])
  /\ (!(x:(caml_lex_token,camlNT,locs)parsetree)
  (v93:(caml_lex_token,camlNT,locs)parsetree)
  (v94:((caml_lex_token,camlNT,locs)parsetree) list). P0 camlPEG_nEIf x /\ P7
  (CONS v93 v94) ==> P7 (CONS x (CONS v93 v94))) /\ P8 []
  /\ (!(x:(caml_lex_token,camlNT,locs)parsetree)
  (xs:((caml_lex_token,camlNT,locs)parsetree) list). P0 camlPEG_nEHolInfix x
  /\ P8 xs ==> P8 (CONS x xs))
  /\ (!(v7:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P9 (Lf
  (v7,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(fd:(caml_lex_token,camlNT,locs)parsetree)
  (eq:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nUpdate
  /\ args = [fd; eq; expr] ==> P0 camlPEG_nEIf expr) ==> P9 (Nd (nterm,locs)
  args)) /\ (!(v8:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P10 (Lf
  (v8,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(upd:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nUpdates
  /\ args = [upd; semi; upds] ==> P9 upd)
  /\ (!(upd:(caml_lex_token,camlNT,locs)parsetree)
  (semi:(caml_lex_token,camlNT,locs)parsetree)
  (upds:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nUpdates
  /\ args = [upd; semi; upds] ==> P10 upds)
  /\ (!(upd:(caml_lex_token,camlNT,locs)parsetree). nterm = INL
  camlPEG_nUpdates /\ args = [upd] ==> P9 upd) ==> P10 (Nd (nterm,locs)
  args)) /\ (!(v9:(caml_lex_token,camlNT)grammar_symbol) (locs:locs). P11 (Lf
  (v9,locs))) /\ (!(nterm:camlNT+num) (locs:locs)
  (args:((caml_lex_token,camlNT,locs)parsetree) list).
  (!(dott:(caml_lex_token,camlNT,locs)parsetree)
  (lbrack:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (rbrack:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nStrIdx
  /\ args = [dott; lbrack; expr; rbrack] ==> P0 camlPEG_nExpr expr)
  /\ (!(dott:(caml_lex_token,camlNT,locs)parsetree)
  (lpar:(caml_lex_token,camlNT,locs)parsetree)
  (expr:(caml_lex_token,camlNT,locs)parsetree)
  (rpar:(caml_lex_token,camlNT,locs)parsetree). nterm = INL camlPEG_nArrIdx
  /\ args = [dott; lpar; expr; rpar] ==> P0 camlPEG_nExpr expr) ==> P11 (Nd
  (nterm,locs) args)) ==> (!(v02:camlNT)
  (v1:(caml_lex_token,camlNT,locs)parsetree). P0 v02 v1)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P1 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P2 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P3 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P4 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P5 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P6 v0)
  /\ (!(v01:((caml_lex_token,camlNT,locs)parsetree) list). P7 v01)
  /\ (!(v01:((caml_lex_token,camlNT,locs)parsetree) list). P8 v01)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P9 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P10 v0)
  /\ (!(v0:(caml_lex_token,camlNT,locs)parsetree). P11 v0)`,
  CHEAT_TAC);;

let ptree_FieldDec_def = define_cases
  `(ptree_FieldDec (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a field declaration non-terminal"))) /\
   (ptree_FieldDec (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nFieldDec then
        match args with
          [fn; colon; ty] ->
              ignore_bind (expect_tok colon caml_lex_ColonT)
                  (camlPtreeConversion_bind (ptree_FieldName fn) (\f.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Type ty)
                  (\t.
              camlPtreeConversion_return (f,t))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nFieldDec"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a field declaration non-terminal")))`;;

let ptree_FieldDecs_def,ptree_FieldDecs_ind = define_guess
  `(ptree_FieldDecs (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a field decls non-terminal"))) /\
   (ptree_FieldDecs (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nFieldDecs then
        match args with
          [fdec] -> camlPtreeConversion_fmap (\fd. [fd]) (ptree_FieldDec
              fdec)
        | [fdec; semi; fdecs] ->
              ignore_bind (expect_tok semi caml_lex_SemiT)
                  (camlPtreeConversion_bind (ptree_FieldDec fdec) (\f.
                  camlPtreeConversion_bind (ptree_FieldDecs fdecs) (\fs.
              camlPtreeConversion_return (CONS f fs))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nFieldDecs"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a field declaration non-terminal")))`;;

(*
 * Record definitions return a list of (field_name,type) pairs.
 *)

let ptree_Record_def = define_cases
  `(ptree_Record (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a record constructor"))) /\
   (ptree_Record (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nRecord then
        match args with
          [lb; fds; semi; rb] ->
              ignore_bind (expect_tok lb caml_lex_LbraceT) (
              ignore_bind (expect_tok semi caml_lex_SemiT) (
              ignore_bind (expect_tok rb caml_lex_RbraceT) (
              ptree_FieldDecs fds)))
        | [lb; fds; rb] ->
              ignore_bind (expect_tok lb caml_lex_LbraceT) (
              ignore_bind (expect_tok rb caml_lex_RbraceT) (
              ptree_FieldDecs fds))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nRecord"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a record constructor")))`;;

(*
 * Vanilla constructor definitions return a list of types.
 *)

let ptree_ConstrArgs_def = define_cases
  `(ptree_ConstrArgs (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a constructor arguments non-terminal"))) /\
   (ptree_ConstrArgs (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nConstrArgs then
        match args with CONS ty rest ->
            camlPtreeConversion_bind (camlPtreeConversion_ptree_Type ty)
                (\t. camlPtreeConversion_bind (ptree_StarTypes rest) (\ts.
              camlPtreeConversion_return (CONS t ts)))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nConstrArgs"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a constructor arguments non-terminal")))`;;

(*
 * A constructor declaration returns one of:
 * - a name and a list of types (a regular constructor)
 * - a name and a list of (name*type) pairs (record constructor)
 * The latter causes a bunch of definitions to be generated.
 *)

let ptree_ConstrDecl_def = define_cases
  `(ptree_ConstrDecl (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a constructor declaration non-terminal"))) /\
   (ptree_ConstrDecl (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nConstrDecl then
        match args with
          [name] ->
            camlPtreeConversion_fmap (\nm. INL (nm,[])) (ptree_ConstrName
                name)
        | [name; oft; args] ->
              ignore_bind (expect_tok oft caml_lex_OfT)
                  (camlPtreeConversion_bind (ptree_ConstrName name) (\nm.
                  camlPtreeConversion_bind (nterm_of args) (\nt'.
              if nt' = INL camlPEG_nRecord then
                camlPtreeConversion_bind (ptree_Record args) (\ts.
                  camlPtreeConversion_return (INR (nm,ts)))
              else if nt' = INL camlPEG_nConstrArgs then
                camlPtreeConversion_bind (ptree_ConstrArgs args) (\ts.
                  camlPtreeConversion_return (INL (nm,ts)))
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nConstrDecl")))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nConstrDecl"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a constructor declaration non-terminal")))`;;

let ptree_ExcType_def = define_cases
  `(ptree_ExcType (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode (APPEND
          "Expected an exception type declaration non-termina" "l")))) /\
   (ptree_ExcType (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nExcType then
        match args with
          [exnt; cdecl] ->
              ignore_bind (expect_tok exnt caml_lex_ExceptionT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\res.
              match res with INR _ -> camlPtreeConversion_fail
                  (locs,(implode "Record type exceptions are forbidden"))
              | INL (nm,args) -> camlPtreeConversion_return one))
        | _ ->
            camlPtreeConversion_fail (locs,(implode
                "Impossible: nExcType"))
      else camlPtreeConversion_fail (locs,(implode (APPEND
          "Expected an exception type declaration non-termina" "l"))))
   // No types in the CakeML ast`;;

(* Ensure types get 0 or 1 arguments by wrapping >1 arguments in a tuple. *)

let ctor_tup_def = new_definition
  `ctor_tup tys =
     match tys with CONS _ (CONS _ _) -> [Attup tys]
     | _ -> tys`;;

let ptree_ExcDefinition_def = define_cases
  `(ptree_ExcDefinition (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected an exception definition non-terminal"))) /\
   (ptree_ExcDefinition (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nExcDefinition then
        match args with
          [exnt; cdecl] ->
              ignore_bind (expect_tok exnt caml_lex_ExceptionT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\res.
              match res with INR _ -> camlPtreeConversion_fail
                  (locs,(implode "Record type exceptions are forbidden"))
              | INL (nm,args) -> camlPtreeConversion_return (Dexn locs nm
                  (ctor_tup args))))
        | [exnt; lhsid; eq; rhsid] ->
            camlPtreeConversion_fail (locs,(implode
                "Exception abbreviation is not supported"))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nExcDefinition"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected an exception definition non-terminal")))`;;

(* ptree_TypeRepr takes apart the rows in a datatype declaration
 * and returns a list where each element is one of:
 * - a name and a list of types (a regular constructor)
 * - a name and a list of (name*type) pairs (record constructor)
 *)

let ptree_TypeRepr_def,ptree_TypeRepr_ind = define_guess
  `(ptree_TypeRepr (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a type-repr non-terminal"))) /\
   (ptree_TypeRepr (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeRepr then
        match args with
          [bart; cdecl; reprs] ->
              ignore_bind (expect_tok bart caml_lex_BarT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\tr.
                  camlPtreeConversion_bind (ptree_TypeRepr reprs) (\trs.
              camlPtreeConversion_return (CONS tr trs))))
        | [a; b] -> camlPtreeConversion_choice (
              ignore_bind (expect_tok a caml_lex_BarT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl b) (\tr.
              camlPtreeConversion_return [tr])))
            (camlPtreeConversion_bind (ptree_ConstrDecl a) (\tr.
                camlPtreeConversion_bind (ptree_TypeRepr b) (\trs.
              camlPtreeConversion_return (CONS tr trs))))
        | [cdecl] ->
            camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\tr.
              camlPtreeConversion_return [tr])
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeRepr"))
      else if nterm = INL camlPEG_nTypeReprs then
        match args with
          [bart; cdecl] ->
              ignore_bind (expect_tok bart caml_lex_BarT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\ts.
              camlPtreeConversion_return [ts]))
        | [bart; cdecl; tyreps] ->
              ignore_bind (expect_tok bart caml_lex_BarT)
                  (camlPtreeConversion_bind (ptree_ConstrDecl cdecl) (\ts.
                  camlPtreeConversion_bind (ptree_TypeRepr tyreps) (\trs.
              camlPtreeConversion_return (CONS ts trs))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeReprs"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a type-repr non-terminal")))`;;

let ptree_TypeInfo_def = define_cases
  `(ptree_TypeInfo (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a type-info non-terminal"))) /\
   (ptree_TypeInfo (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeInfo then
        match args with
          [eqt; arg] ->
              ignore_bind (expect_tok eqt caml_lex_EqualT)
                  (camlPtreeConversion_bind (nterm_of arg) (\n.
              if n = INL camlPEG_nType then
                camlPtreeConversion_fmap INL
                    (camlPtreeConversion_ptree_Type arg)
              else if n = INL camlPEG_nTypeRepr then
                camlPtreeConversion_fmap INR (ptree_TypeRepr arg)
              else camlPtreeConversion_fail (locs,(implode
                  "Impossible: nTypeInfo"))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeInfo"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a type-info non-terminal")))`;;

let camlPtreeConversion_ptree_TypeName_def = define_cases
  `(camlPtreeConversion_ptree_TypeName (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected type variable non-terminal"))) /\
   (camlPtreeConversion_ptree_TypeName (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTVar then
        match args with
          [tick; id] ->
              ignore_bind (expect_tok tick caml_lex_TickT) (
              ptree_Ident id)
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTVar"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected type variable non-terminal")))`;;

let ptree_TypeParamList_def,ptree_TypeParamList_ind = define_guess
  `ptree_TypeParamList x1 =
   match x1 with
     [] ->
     camlPtreeConversion_fail (unknown_loc,(implode
       "Empty type parameters are not supported"))
   | [t] ->
       ignore_bind (expect_tok t caml_lex_RparT) (
       camlPtreeConversion_return [])
   | CONS p ps -> camlPtreeConversion_choice (
       ignore_bind (expect_tok p caml_lex_CommaT) (
       ptree_TypeParamList ps))
     (camlPtreeConversion_bind (camlPtreeConversion_ptree_TypeName p) (\t.
       camlPtreeConversion_bind (ptree_TypeParamList ps) (\ts.
       camlPtreeConversion_return (CONS t ts))))`;;

let ptree_TypeParams_def = define_cases
  `(ptree_TypeParams (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a type-parameters non-terminal"))) /\
   (ptree_TypeParams (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeParams then
        match args with
          [tv] ->
            camlPtreeConversion_fmap (\t. [t])
                (camlPtreeConversion_ptree_TypeName tv)
        | CONS lpar (CONS tv rest) ->
              ignore_bind (expect_tok lpar caml_lex_LparT)
                  (camlPtreeConversion_bind (camlPtreeConversion_ptree_TypeName
                  tv) (\tn. camlPtreeConversion_bind (ptree_TypeParamList rest)
                  (\ts.
              camlPtreeConversion_return (CONS tn ts))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeParams"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a type-parameters non-terminal")))`;;

let ptree_TypeDef_def = define_cases
  `(ptree_TypeDef (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a typedef non-terminal"))) /\
   (ptree_TypeDef (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeDef then
        match args with
          [tps; id; info] ->
            camlPtreeConversion_bind (ptree_TypeParams tps) (\tys.
                camlPtreeConversion_bind (ptree_TypeConstrName id) (\nm.
                camlPtreeConversion_bind (ptree_TypeInfo info) (\trs.
              camlPtreeConversion_return (locs,tys,nm,trs))))
        | [id; info] -> camlPtreeConversion_choice
            (camlPtreeConversion_bind (ptree_TypeConstrName id) (\nm.
            camlPtreeConversion_bind (ptree_TypeInfo info) (\trs.
              camlPtreeConversion_return (locs,[],nm,trs))))
            (camlPtreeConversion_bind (ptree_TypeParams id) (\tys.
                camlPtreeConversion_bind (ptree_TypeConstrName info) (\nm.
              camlPtreeConversion_return (locs,tys,nm,INR []))))
        | [id] ->
            camlPtreeConversion_bind (ptree_TypeConstrName id) (\nm.
              camlPtreeConversion_return (locs,[],nm,INR []))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeDef"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a typedef non-terminal")))`;;

let ptree_TypeDefs_def,ptree_TypeDefs_ind = define_guess
  `(ptree_TypeDefs (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a typedef:s non-terminal"))) /\
   (ptree_TypeDefs (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeDefs then
        match args with
          [td] ->
            camlPtreeConversion_fmap (\t. [t]) (ptree_TypeDef td)
        | [td; andt; tds] ->
              ignore_bind (expect_tok andt caml_lex_AndT)
                  (camlPtreeConversion_bind (ptree_TypeDef td) (\t.
                  camlPtreeConversion_bind (ptree_TypeDefs tds) (\ts.
              camlPtreeConversion_return (CONS t ts))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeDefs"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a typedef:s non-terminal")))`;;

(* Builds the constructor, projection, and update functions for a record
 * datatype constructor.
 *
 * TODO It would be possible to build a pretty-printing function for the
 *      datatype, too.
 *)

let build_rec_funs_def = new_definition
  `build_rec_funs (locs,cname,fds) =
     let vars = MAP (ast_Var o Short) fds in
     let rhs = ast_Con (SOME (Short cname))
                   (match vars with CONS _ (CONS _ _) -> [ast_Con NONE vars]
                    | _ -> vars) in
     let constr = Dlet locs (ast_Pvar (mk_record_constr_name cname fds))
                       (ITLIST (\f x. ast_Fun f x) fds rhs) in
     let pvars = MAP ast_Pvar fds in
     let pat = ast_Pcon (SOME (Short cname))
                    (match pvars with CONS _ (CONS _ _) -> [ast_Pcon NONE
                      pvars]
                     | _ -> pvars) in
     let projs = MAP (\f.
                   Dlet locs (ast_Pvar (mk_record_proj_name f cname))
                     (ast_Fun (implode "") (ast_Mat (ast_Var (Short (implode
                       "")))
                         [(pat,ast_Var (Short f))]))) fds in
     let upds = MAP (\f.
                   Dlet locs (ast_Pvar (mk_record_update_name f cname))
                     (ast_Fun (implode "") (ast_Mat (ast_Var (Short (implode
                       "")))
                         [(pat,ast_Fun f rhs)]))) fds in APPEND (CONS
                           constr projs) upds`;;

(* This function attempts to make sense of different type declarations. It has
 * grown quite convoluted. ptree_TypeDefs returns a list of tuples:
 *
 *   (locs * (tvarN list) * name * (ast_t + ast_t list + (name * ast_t) list))
 *
 * The sum type chooses between the three kinds of type declarations:
 * - type abbreviations:                  (ast_t)
 *   "type foo = bar"
 * - datatype declarations:               (ast_t list)
 *   "type foo = C of args | D | ..."
 * - record datatype declarations:        ((name # ast_t) list)
 *   "type foo = C { arg1 : type1; ...}"
 *
 * The latter two can be mixed within one declaration. Type declarations can
 * also be mutually recursive, but the type abbreviation cannot be put into
 * mutual recursion with the datatype declarations.
 *
 * A record constructor is turned into a datatype constructor and a set of
 * function definitions for projection, update and construction of values of the
 * record datatype.
 *)

let partition_types_def = new_definition
  `partition_types tdefs =
     let (abbrevs,datas) = PARTITION (\(_,_,_,trs). ISL trs) tdefs in
     let abbrevs = MAP (\(l,tvs,cn,trs). (l,tvs,cn,OUTL trs)) abbrevs in
     let datas = MAP (\(l,tvs,cn,trs). (l,tvs,cn,OUTR trs)) datas in
       (abbrevs,datas)`;;

let sort_records_def = new_definition
  `sort_records (locs,tvs,tn,tds) =
     (locs,tvs,tn,
      MAP (\tdef.
        match tdef with INL (cn,tys) -> INL (cn,tys)
        | INR (cn,fds) -> INR (cn,sort (\(l,_) (r,_). mlstring_lt l r)
          fds)) tds)`;;

(* the clauses in two quotations: x is (_)INR and (_)INL, which one quotation
   cannot typecheck *)
let MAP_OUTR_def,MAP_OUTR_ind = define_guess_clauses
  [`(MAP_OUTR f [] = []) /\
    (MAP_OUTR f (CONS (INR x) xs) = CONS (f x) (MAP_OUTR f xs))`;
   `MAP_OUTR f (CONS (INL x) xs) = MAP_OUTR f xs`];;

let extract_record_defns_def = new_definition
  `extract_record_defns (locs,tvs,tn,tds) =
     MAP_OUTR (\(cn,fds). (locs,cn,MAP FST fds)) tds`;;

(* Flattens records into regular datatype constructors. Multi-argument
 * constructors are turned into single argument constructors with tuple
 * arguments.
 *)

let strip_record_fields_def = new_definition
  `strip_record_fields (locs,tvs,cn,trs) =
     (locs,tvs,cn,MAP (\tr. match tr with INL (n,tys) -> (n,ctor_tup tys)
                            | INR (n,fds) -> (n,ctor_tup (MAP SND fds)))
                              trs)`;;

let ptree_TypeDefinition_def = define_cases
  `(ptree_TypeDefinition (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a type definition non-terminal"))) /\
   (ptree_TypeDefinition (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nTypeDefinition then
        match args with
          [typet; nrec; tds] ->
              ignore_bind (expect_tok typet caml_lex_TypeT) (
              ignore_bind (expect_tok nrec caml_lex_NonrecT) (
              camlPtreeConversion_fail (locs,(implode
                  "nonrec type definitions are not supported"))))
        | [typet; tds] ->
              ignore_bind (expect_tok typet caml_lex_TypeT)
                  (camlPtreeConversion_bind (camlPtreeConversion_fmap REVERSE
                  (ptree_TypeDefs tds)) (\tdefs. let
              (abbrevs,datas) = partition_types tdefs in
              ignore_bind (if ~(abbrevs = []) /\ ~(datas = []) then
                camlPtreeConversion_fail (locs,mlstring_concat [
                      (implode
                          "datatypes and type abbreviations cannot be made ");
                      (implode "mutually recursive")]) else
                          camlPtreeConversion_return one) (let
              abbrevs =
                MAP (\(locs,tys,nm,trs). Dtabbrev locs tys nm trs) abbrevs
                    in
              match datas with [] -> camlPtreeConversion_return abbrevs
              | _ ->
                (let
                  defs = MAP sort_records datas in let
                  recs = FLAT (MAP extract_record_defns defs) in
                  ignore_bind (if ~(ALL (ALL_DISTINCT o SND o SND) recs)
                      then
                    camlPtreeConversion_fail (locs,(implode
                        "record field names must be distinct"))
                  else camlPtreeConversion_return one) (let
                  recfuns = FLAT (MAP build_rec_funs recs) in let
                  defs = MAP strip_record_fields defs in let
                  // Datatype constructors for everything:
                  datas = Dtype locs (MAP SND defs) in
                  // Record-related function definitions:
                  camlPtreeConversion_return (APPEND (CONS datas abbrevs)
                      recfuns))))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nTypeDefinition"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a type definition non-terminal")))`;;

(* Builds a top-level let out of a list of let bindings.
 *)

let build_dlet_def = new_definition
  `build_dlet locs binds =
     MAP (\bind'.
            match bind' with
              INL (INL (c,fs),x) ->
                let v = (implode " c") in
                Dlocal
                  [Dlet locs (ast_Pvar v) x]
                  (MAP (\f. Dlet locs (ast_Pvar f)
                              (build_record_proj c f (ast_Var (Short v))))
                                fs)
            | INL (INR p,x) ->
                Dlet locs p x
            | INR (f,ps,bd) ->
                Dlet locs (ast_Pvar f) (build_fun_lam bd ps))
         binds`;;

let ptree_Semis_def,ptree_Semis_ind = define_guess
  `(ptree_Semis (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a semicolons-list non-terminal"))) /\
   (ptree_Semis (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nSemis then
        match args with
          [s] -> expect_tok s caml_lex_SemisT
        | [s; r] ->
              ignore_bind (expect_tok s caml_lex_SemisT) (
              ptree_Semis r)
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nSemis"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a semicolons-list non-terminal")))`;;

(* Turns "expr;;" into "let it = expr;;". (The results of evaluating the
 * expression must end up somewhere and its strange to put in a variable with
 * no name.
 *)

let ptree_ExprDec_def = new_definition
  `ptree_ExprDec locs pt =
     camlPtreeConversion_fmap (\x. [Dlet locs (ast_Pvar (implode "it")) x])
          (camlPtreeConversion_ptree_Expr camlPEG_nExpr pt)`;;

let ptree_ValType_def = define_cases
  `(ptree_ValType (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a val-type declaration non-terminal"))) /\
   (ptree_ValType (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nValType then
        match args with
          [valt; valn; colont; typ] ->
              ignore_bind (expect_tok valt caml_lex_ValT) (
              ignore_bind (expect_tok colont caml_lex_ColonT)
                  (camlPtreeConversion_bind (ptree_ValueName valn) (\nm.
                  camlPtreeConversion_bind (camlPtreeConversion_ptree_Type typ)
                  (\ty.
              camlPtreeConversion_return one))))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nValType"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a val-type declaration non-terminal")))`;;

let ptree_OpenMod_def = define_cases
  `(ptree_OpenMod (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a module-open non-terminal"))) /\
   (ptree_OpenMod (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nOpenMod then
        match args with
          [opent; modpath] ->
              ignore_bind (expect_tok opent caml_lex_OpenT)
                  (camlPtreeConversion_bind (ptree_ModulePath modpath) (\ps.
              camlPtreeConversion_return one))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nOpenMod"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a module-open non-terminal")))`;;

let ptree_IncludeMod_def = define_cases
  `(ptree_IncludeMod (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected a module-open non-terminal"))) /\
   (ptree_IncludeMod (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nIncludeMod then
        match args with
          [opent; modpath] ->
              ignore_bind (expect_tok opent caml_lex_IncludeT)
                  (camlPtreeConversion_bind (ptree_ModulePath modpath) (\ps.
              camlPtreeConversion_return one))
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nIncludeMod"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected a module-open non-terminal")))`;;

(* This is currently a no-op since there are no module types. It will report
   an error if someone uses something like a functor or anything like that,
   though.
 *)
let ptree_ModuleType_def,ptree_ModuleType_ind = define_guess
  `(ptree_ModuleType (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a module-type declaration non-terminal"))) /\
   (ptree_ModuleType (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModuleType then
          match args with
            [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\nt'.
                if nt' = INL camlPEG_nModTypePath then
                    ignore_bind (ptree_ModTypePath arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nSigSpec then
                    ignore_bind (ptree_SigSpec arg) (
                    camlPtreeConversion_return one)
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nModuleType")))
          | [lpar; modtype; rpar] ->
                ignore_bind (expect_tok lpar caml_lex_LparT) (
                ignore_bind (expect_tok rpar caml_lex_RparT)
                    (camlPtreeConversion_bind (ptree_ModuleType modtype) (\ty.
                camlPtreeConversion_return one)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModuleType"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a module-type declaration non-terminal"))) /\
   (ptree_SigSpec (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a signature spec non-terminal"))) /\
   (ptree_SigSpec (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nSigSpec then
          match args with
            [sigt; sigits; endt] ->
                ignore_bind (expect_tok sigt caml_lex_SigT) (
                ignore_bind (expect_tok endt caml_lex_EndT) (
                ignore_bind (ptree_SigItems sigits) (
                camlPtreeConversion_return one)))
          | [sigt; endt] ->
                ignore_bind (expect_tok sigt caml_lex_SigT) (
                ignore_bind (expect_tok endt caml_lex_EndT) (
                camlPtreeConversion_return one))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nSigSpec"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a signature spec non-terminal"))) /\
   (ptree_SigItems (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a signature item list non-terminal"))) /\
   (ptree_SigItems (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nSigItems then
          match args with
            [sigit; semis; sigits] ->
                ignore_bind (ptree_Semis semis) (camlPtreeConversion_bind
                    (ptree_SigItem sigit) (\x. camlPtreeConversion_bind
                    (ptree_SigItems sigits) (\xs.
                camlPtreeConversion_return (CONS x xs))))
          | [sigit; rest] -> camlPtreeConversion_choice (
                ignore_bind (ptree_Semis rest) (camlPtreeConversion_bind
                    (ptree_SigItem sigit) (\x.
                camlPtreeConversion_return [x])))
              (camlPtreeConversion_bind (ptree_SigItem sigit) (\x.
                  camlPtreeConversion_bind (ptree_SigItems rest) (\xs.
                camlPtreeConversion_return (CONS x xs))))
          | [sigit] -> camlPtreeConversion_choice (
                ignore_bind (ptree_Semis sigit) (
                camlPtreeConversion_return []))
              (camlPtreeConversion_bind (ptree_SigItem sigit) (\x.
                camlPtreeConversion_return [x]))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nSigItems"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a signature item list non-terminal"))) /\
   (ptree_SigItem (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a signature item non-terminal"))) /\
   (ptree_SigItem (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nSigItem then
          match args with
            [arg] ->
              camlPtreeConversion_bind (nterm_of arg) (\nt'.
                if nt' = INL camlPEG_nTypeDefinition then
                    ignore_bind (ptree_TypeDefinition arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nExcType then
                    ignore_bind (ptree_ExcType arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nValType then
                    ignore_bind (ptree_ValType arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nModTypeAsc then
                    ignore_bind (ptree_ModTypeAsc arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nModTypeAssign then
                    ignore_bind (ptree_ModTypeAssign arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nOpenMod then
                    ignore_bind (ptree_OpenMod arg) (
                    camlPtreeConversion_return one)
                else if nt' = INL camlPEG_nIncludeMod then
                    ignore_bind (ptree_IncludeMod arg) (
                    camlPtreeConversion_return one)
                else camlPtreeConversion_fail (locs,(implode
                    "Impossible: nSigItem")))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nSigItem"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a signature item non-terminal"))) /\
   (ptree_ModTypeAssign (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a signature assignment non-terminal"))) /\
   (ptree_ModTypeAssign (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModTypeAssign then
          match args with
            [modt; typet; name] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok typet caml_lex_TypeT)
                    (camlPtreeConversion_bind (ptree_ModTypeName name) (\nm.
                camlPtreeConversion_return one)))
          | [modt; typet; name; eqt; typ] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok typet caml_lex_TypeT) (
                ignore_bind (expect_tok eqt caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ModTypeName name) (\nm.
                    camlPtreeConversion_bind (ptree_ModuleType typ) (\ty.
                camlPtreeConversion_return one)))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModTypeAssign"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a signature assignment non-terminal"))) /\
   (ptree_ModTypeAsc (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a signature ascription non-terminal"))) /\
   (ptree_ModTypeAsc (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModTypeAsc then
          match args with
            [modt; typet; modname; apps; colont; typ] ->
              camlPtreeConversion_fail (locs,mlstring_concat [(implode
                  "Functor syntax is not supported");
                              (implode
                                  " (you attempted to apply a functor type)")])
          | [modt; typet; modname; colont; typ] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok typet caml_lex_TypeT) (
                ignore_bind (expect_tok colont caml_lex_ColonT)
                    (camlPtreeConversion_bind (ptree_ModuleName modname) (\nm.
                    camlPtreeConversion_bind (ptree_ModuleType typ) (\ty.
                camlPtreeConversion_return one)))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModTypeAsc"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a module ascription non-terminal")))
   // This is for converting functor syntax if someone ever gets around to
   // implementing that:
   // ∧
   // (ptree_ModAscApps (Lf (_, locs)) =
   // fail (locs, «Expected a moduletype-ascription list non-terminal»)) ∧
   // (ptree_ModAscApps (Nd (nterm, locs) args) =
   // if nterm = INL nModAscApps then
   // case args of
   // [arg] => fmap (λx. [x]) $ ptree_ModAscApp arg
   // | [arg; rest] =>
   // do
   // x <- ptree_ModAscApp arg;
   // xs <- ptree_ModAscApps rest;
   // return (x::xs)
   // od
   // | _ => fail (locs, «Impossible: nModAscApps»)
   // else
   // fail (locs, «Expected a moduletype-ascription list non-terminal»)) ∧
   // (ptree_ModAscApp (Lf (_, locs)) =
   // fail (locs, «Expected a moduletype-ascription non-terminal»)) ∧
   // (ptree_ModAscApp (Nd (nterm, locs) args) =
   // if nterm = INL nModAscApp then
   // case args of
   // [lpar; modname; colont; typ; rpar] =>
   // do
   // expect_tok lpar LparT;
   // expect_tok colont ColonT;
   // expect_tok rpar RparT;
   // nm <- ptree_ModuleName modname;
   // ty <- ptree_ModuleType ty;
   // return ()
   // od
   // | _ => fail (locs, «Impossible: nModAscApp»)
   // else
   // fail (locs, «Expected a moduletype-ascription non-terminal»))`;;

let peg_def = define_cases
  `(camlPtreeConversion_peg (peg_Failure locn err) =
    camlPtreeConversion_fail (locn,implode err)) /\
   (camlPtreeConversion_peg (peg_Success (_:(tokens_token#locs) list) x _)
    = camlPtreeConversion_return x)`;;

(* HOL4 camlPtreeConversionScript.sml:3193-3194: the overload cmlpegexec,
   which the port expands *)

let ptree_Definition_def,ptree_Definition_ind = define_guess
  `(ptree_Definition (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a top-level definition non-terminal"))) /\
   (ptree_Definition (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nDefinition then
          match args with
            [arg] -> ptree_Definition arg
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nDefinition"))
        else if nterm = INL camlPEG_nCakeMLPragma then
          match args with
            [arg] ->
              camlPtreeConversion_bind (camlPtreeConversion_destLf arg)
                  (\lf. camlPtreeConversion_bind (camlPtreeConversion_option
                  (grammar_destTOK lf)) (\tk. camlPtreeConversion_bind
                  (camlPtreeConversion_option (destPragma tk)) (\str. let
                toks = lexer_fun (explode str) in
                if EX (\t. FST t = tokens_LexErrorT) toks then
                  camlPtreeConversion_fail (locs,(implode
                      "The CakeML lexer failed"))
                else camlPtreeConversion_choice (camlPtreeConversion_bind
                    (camlPtreeConversion_peg (pegexec_destResult ((\n t.
                    peg_exec cmlPEG (cmlPEG_pnt n) t [] NONE [] pegexec_done
                    pegexec_failed) nTopLevelDecs toks))) (\pts.
                    camlPtreeConversion_bind (camlPtreeConversion_option (oHD
                    pts)) (\pt.
                    camlPtreeConversion_option (ptree_TopLevelDecs pt))))
                        (camlPtreeConversion_fail (locs,(implode
                        "The CakeML parser failed"))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nCakeMLPragma"))
        else if nterm = INL camlPEG_nTopLet then
          match args with
            [lett; lbs] ->
                ignore_bind (expect_tok lett caml_lex_LetT)
                    (camlPtreeConversion_bind (ptree_LetBindings lbs) (\binds.
                camlPtreeConversion_return (build_dlet locs binds)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTopLet"))
        else if nterm = INL camlPEG_nTopLetRec then
          match args with
            [lett; rect; lbs] ->
                ignore_bind (expect_tok lett caml_lex_LetT) (
                ignore_bind (expect_tok rect caml_lex_RecT)
                    (camlPtreeConversion_bind (ptree_LetRecBindings lbs)
                    (\binds.
                camlPtreeConversion_return [Dletrec locs (build_letrec
                    binds)])))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nTopLetRec"))
        else if nterm = INL camlPEG_nTypeDefinition then
          ptree_TypeDefinition (Nd (nterm,locs) args)
        else if nterm = INL camlPEG_nExcDefinition then
          camlPtreeConversion_fmap (\d. [d]) (ptree_ExcDefinition (Nd
              (nterm,locs) args))
        else if nterm = INL camlPEG_nOpen then
          camlPtreeConversion_fail (locs,(implode
              "open-declarations are not supported (yet)"))
        else if nterm = INL camlPEG_nModuleTypeDef then
          match args with
            [modt; typet; name; eqt; typ] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok typet caml_lex_TypeT) (
                ignore_bind (expect_tok eqt caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ModTypeName name) (\nm.
                    camlPtreeConversion_bind (ptree_ModuleType typ) (\ty.
                camlPtreeConversion_return [])))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModuleTypeDef"))
        else if nterm = INL camlPEG_nModuleDef then
          match args with
            [modt; modid; eq; mexpr] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok eq caml_lex_EqualT)
                    (camlPtreeConversion_bind (ptree_ModuleName modid) (\nm.
                    camlPtreeConversion_bind (ptree_ModExpr mexpr) (\mx.
                match mx with
                  INL name ->
                    camlPtreeConversion_fail (locs,(implode
                        "Structure assignment is not supported (yet?)"))
                | INR decs ->
                    camlPtreeConversion_return [Dmod nm decs]))))
          | [modt; modid; colon; modty; eq; mexpr] ->
                ignore_bind (expect_tok modt caml_lex_ModuleT) (
                ignore_bind (expect_tok eq caml_lex_EqualT) (
                ignore_bind (expect_tok colon caml_lex_ColonT) (
                ignore_bind (ptree_ModuleType modty)
                    (camlPtreeConversion_bind (ptree_ModuleName modid) (\nm.
                    camlPtreeConversion_bind (ptree_ModExpr mexpr) (\mx.
                match mx with
                  INL name ->
                    camlPtreeConversion_fail (locs,(implode
                        "Structure assignment is not supported (yet?)"))
                | INR decs ->
                    camlPtreeConversion_return [Dmod nm decs]))))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModuleDef"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a top-level definition non-terminal"))) /\
   (ptree_ModExpr (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a module expression non-terminal"))) /\
   (ptree_ModExpr (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModExpr then
          match args with
            [path] -> camlPtreeConversion_fmap INL (ptree_ModulePath path)
          | [struct; endt] ->
                ignore_bind (expect_tok struct caml_lex_StructT) (
                ignore_bind (expect_tok endt caml_lex_EndT) (
                camlPtreeConversion_return (INR [])))
          | [struct; its; endt] ->
                ignore_bind (expect_tok struct caml_lex_StructT) (
                ignore_bind (expect_tok endt caml_lex_EndT)
                    (camlPtreeConversion_bind (ptree_ModuleItems its) (\is.
                camlPtreeConversion_return (INR is))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModExpr"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a module expression non-terminal"))) /\
   (ptree_ModuleItems (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a module item list non-terminal"))) /\
   (ptree_ModuleItems (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModuleItems then
          match args with
            [eord] -> ptree_ExprOrDefn eord
          | [eord; mit] ->
              camlPtreeConversion_bind (ptree_ExprOrDefn eord) (\d.
                  camlPtreeConversion_choice (camlPtreeConversion_bind
                  (ptree_ModuleItem mit) (\ds.
                  camlPtreeConversion_return (APPEND d ds)))
                (
                  ignore_bind (ptree_Semis mit) (
                  camlPtreeConversion_return d)))
          | [eord; mit; semis] ->
              camlPtreeConversion_bind (ptree_ExprOrDefn eord) (\d.
                  camlPtreeConversion_bind (ptree_ModuleItem mit) (\ds.
                ignore_bind (ptree_Semis semis) (
                camlPtreeConversion_return (APPEND d ds))))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModuleItems"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a module item list non-terminal"))) /\
   (ptree_ModuleItem (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode
            "Expected a module item non-terminal"))) /\
   (ptree_ModuleItem (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nModuleItem then
          match args with
            [eord] -> ptree_ExprOrDefn eord
          | [eord; mit] ->
              camlPtreeConversion_bind (ptree_ExprOrDefn eord) (\d.
                  camlPtreeConversion_bind (ptree_ModuleItem mit) (\ds.
                camlPtreeConversion_return (APPEND d ds)))
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nModuleItem"))
        else camlPtreeConversion_fail (locs,(implode
            "Expected a module item non-terminal"))) /\
   (ptree_ExprOrDefn (Lf (_,locs)) =
        camlPtreeConversion_fail (locs,(implode (APPEND
            "Expected a top-level expression/definition non-ter" "minal")))) /\
   (ptree_ExprOrDefn (Nd (nterm,locs) args) =
        if nterm = INL camlPEG_nExprItems then
          match args with
            [expr] -> ptree_ExprDec locs expr
          | [semis; expr] ->
                ignore_bind (ptree_Semis semis) (
                ptree_ExprDec locs expr)
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nExprItems"))
        else if nterm = INL camlPEG_nExprItem then
          match args with [semis; expr] ->
                ignore_bind (ptree_Semis semis) (
                ptree_ExprDec locs expr)
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nExprItem"))
        else if nterm = INL camlPEG_nDefItem then
          match args with
            [defn] -> ptree_Definition defn
          | [semis; defn] ->
                ignore_bind (ptree_Semis semis) (
                ptree_Definition defn)
          | _ -> camlPtreeConversion_fail (locs,(implode
              "Impossible: nExprItem"))
        else camlPtreeConversion_fail (locs,(implode (APPEND
            "Expected a top-level expression/definition non-ter"
            "minal"))))`;;

let ptree_Start_def = define_cases
  `(ptree_Start (Lf (_,locs)) =
      camlPtreeConversion_fail (locs,(implode
          "Expected the start non-terminal"))) /\
   (ptree_Start (Nd (nterm,locs) args) =
      if nterm = INL camlPEG_nStart then
        match args with
          [] -> camlPtreeConversion_return []
        | [modits] -> ptree_ModuleItems modits
        | _ -> camlPtreeConversion_fail (locs,(implode
            "Impossible: nStart"))
      else camlPtreeConversion_fail (locs,(implode
          "Expected the start non-terminal")))`;;

let SmartMat_PMATCH = prove
 (`!mvar rows.
     SmartMat mvar rows =
       match rows with
         [INR ast_Pany,y] -> y
       | _ -> ast_Mat (ast_Var (Short mvar)) (MAP (build_match_row mvar)
         rows)`,
  CHEAT_TAC);;

let ptree_Pattern_PMATCH = prove
 (`!p.
     camlPtreeConversion_ptree_Pattern p =
       camlPtreeConversion_bind (ptree_PPattern p) (\pp.
         match pp with
           Pp_record id fs -> camlPtreeConversion_return [INL (id,fs)]
         |
           // record
           _ -> camlPtreeConversion_choice (camlPtreeConversion_bind
             (ppat_to_pat pp) (\ps.
             camlPtreeConversion_return (MAP INR ps)))
           (camlPtreeConversion_fail (unknown_loc,(implode
             "Record patterns may only appear at the top level"))))`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["id";
   "pmatch"];;

(* and the interface *)
let _ = unhide_overloads ();;
