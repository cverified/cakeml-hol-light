(* ======================================================== *)
(*  cmlPEG: ported from HOL4's
    compiler/parsing/cmlPEGScript.sml
    A definition theory, with 25 definitions and 17 theorems.
    Needed by camlPtreeConversion.ml, cmlParse.ml, fromSexp.ml,
    infer.ml, parserProg.ml, pegComplete.ml and pegSound.ml.  *)
(* ======================================================== *)

(*
  Definition of the PEG for CakeML.
  Includes a proof that the PEG is well-formed.
*)

needs "basis/pure/mlstring.ml";;
needs "lib/grammar.ml";;
needs "lib/location.ml";;
needs "lib/peg.ml";;
needs "lib/pegexec.ml";;
needs "lib/simpleSexpParse.ml";;
needs "semantics/ast.ml";;
needs "semantics/gram.ml";;
needs "semantics/tokenUtils.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "cmlPEG"
  ["gram"; "tokenUtils"];;

(* HOL4 cmlPEGScript.sml:14: the overload monad_bind, which the port expands *)
(* HOL4 cmlPEGScript.sml:15: the overload assert, which the port expands *)

(* HOL4 cmlPEGScript.sml:17-29: ML code, not ported *)

let cmlPEG_sumID_def = define_cases
  `(cmlPEG_sumID (INL x) = x) /\
   (cmlPEG_sumID (INR y) = y)`;;

let mktokLf_def = new_definition
  `cmlPEG_mktokLf t = [Lf
  ((grammar_TOK:tokens_token->(tokens_token,MMLnonT)grammar_symbol) (FST
  t),SND t)]`;;

let mkNd_def = new_definition
  `cmlPEG_mkNd ntnm l = Nd (ntnm,ptree_list_loc l) l`;;

let bindNT0_def = new_definition
  `cmlPEG_bindNT0 ntnm l = Nd ((INL:MMLnonT->MMLnonT+num)
  ntnm,ptree_list_loc l) l`;;

let bindNT_def = new_definition
  `cmlPEG_bindNT ntnm l = [cmlPEG_bindNT0 ntnm l]`;;

make_size "locs";;
make_size "parsetree";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let mk_linfix_def,mk_linfix_ind = define_wf
  `MEASURE (\(x0,x1,x2). parsetree_size1 locs_size (\x. 0) (\x. 0) x2)`
  `(cmlPEG_mk_linfix tgt acc [] = acc) /\
   (cmlPEG_mk_linfix tgt acc [t] = acc) /\
   (cmlPEG_mk_linfix tgt acc (CONS opt (CONS t rest)) =
     cmlPEG_mk_linfix tgt (cmlPEG_mkNd tgt [acc; opt; t]) rest)`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let mk_rinfix_def,mk_rinfix_ind = define_wf
  `MEASURE (\(x0,x1). parsetree_size1 locs_size (\x. 0) (\x. 0) x1)`
  `(mk_rinfix tgt [] = cmlPEG_mkNd tgt []) /\
   (mk_rinfix tgt [t] = cmlPEG_mkNd tgt [t]) /\
   (mk_rinfix tgt (CONS t (CONS opt rest)) = cmlPEG_mkNd tgt [t; opt;
    mk_rinfix tgt rest])`;;

let peg_linfix_def = new_definition
  `cmlPEG_peg_linfix tgtnt rptsym opsym =
     peg_seq rptsym (peg_rpt (peg_seq opsym rptsym APPEND) FLAT)
         (\a b. match a with
                    [] -> []
                   | CONS h _ -> [cmlPEG_mk_linfix tgtnt (cmlPEG_mkNd
                     tgtnt [h]) b])`;;

(* have to use these versions of choicel and pegf below because the
   "built-in" versions from HOL/examples/ use ARB in their definitions.
   Logically, the ARBs are harmless, but they completely mess with the
   translator
*)
let cmlPEG_choicel_def,cmlPEG_choicel_ind = define_rec
  `(cmlPEG_choicel [] = peg_not (peg_empty []) []) /\
   (cmlPEG_choicel (CONS h t) = peg_choice h (cmlPEG_choicel t)
    cmlPEG_sumID)`;;

let cmlPEG_pegf_def = new_definition
  `cmlPEG_pegf sym f = peg_seq sym (peg_empty []) (\l1 l2. f l1)`;;

let seql_def = new_definition
  `cmlPEG_seql l f = cmlPEG_pegf (ITLIST (\p acc. peg_seq p acc APPEND) l
  (peg_empty [])) f`;;

(* HOL4 cmlPEGScript.sml:94-98: code that the source has in a comment *)

let try_def = new_definition
  `cmlPEG_try sym = cmlPEG_choicel [sym; peg_empty []]`;;

let cmlPEG_tokeq_def = new_definition
  `cmlPEG_tokeq t = peg_tok ((=) t) cmlPEG_mktokLf`;;

let tokSymP_def = new_definition
  `cmlPEG_tokSymP P =
     peg_tok (\t. ((OPTION_BIND) (destSymbolT t) (\s. OPTION_GUARD (P
       s))) = SOME one) cmlPEG_mktokLf`;;

let cmlPEG_pnt_def = new_definition
  `cmlPEG_pnt ntsym = peg_nt ((INL:MMLnonT->MMLnonT+num) ntsym) I`;;

(* ----------------------------------------------------------------------
    PEG for types
   ---------------------------------------------------------------------- *)

let peg_UQConstructorName_def = new_definition
  `peg_UQConstructorName =
     peg_tok (\t. (OPTION_BIND) (destAlphaT t) (\s.
                 OPTION_GUARD (~(s = (implode "")) /\ isUpper (strsub s 0)))
                   = SOME one)
         (cmlPEG_bindNT gram_nUQConstructorName o cmlPEG_mktokLf)`;;

let peg_TypeDec_def = new_definition
  `peg_TypeDec =
     peg_seq (cmlPEG_tokeq tokens_DatatypeT)
         (cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) gram_nDtypeDecls)
           (cmlPEG_pnt gram_nDtypeDecl)
                     (cmlPEG_tokeq tokens_AndT))
         (\l1 l2. cmlPEG_bindNT gram_nTypeDec (APPEND l1 l2))`;;

(* expressions *)
let peg_V_def = new_definition
  `peg_V =
    cmlPEG_choicel [peg_tok (\t.
                   (OPTION_BIND) (destAlphaT t) (\s.
                      OPTION_GUARD (~(s IN {(implode "before"),(implode
                        "div"),(implode "mod"),(implode "o")}) /\ ~(s =
                        (implode "")) /\ ~(isUpper (strsub s 0)))) = SOME one)
                 (cmlPEG_bindNT gram_nV o cmlPEG_mktokLf);
             cmlPEG_pegf (cmlPEG_tokSymP (gram_validPrefixSym o explode))
               (cmlPEG_bindNT gram_nV)]`;;

let peg_longV_def = new_definition
  `peg_longV = peg_tok (\t. (OPTION_BIND) (destLongidT t) (\(str,s).
                         OPTION_GUARD (~(s = (implode "")) /\ (isAlpha
                           (strsub s 0) ==> ~(isUpper (strsub s 0))))) = SOME
                           one)
                   (cmlPEG_bindNT gram_nFQV o cmlPEG_mktokLf)`;;

let peg_EbaseParenFn_def = new_definition
  `peg_EbaseParenFn l =
     match l with
       [lp; es; rp] -> [cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEbase)
         [lp; cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEseq) [es]; rp]]
     | [lp; e; sep; es; rp] ->
       (match tokenUtils_destLf sep with
          NONE -> []
        | SOME t ->
          (match tokenUtils_destTOK t with
             NONE -> []
           | SOME t ->
             if t = tokens_CommaT then
               [
                 cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEbase) [
                   cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEtuple)
                     [lp; cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nElist2)
                     [e; sep; es]; rp]]]
             else [
                 cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEbase) [lp;
                   cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) gram_nEseq) [e; sep;
                   es]; rp]]))
     | _ -> []`;;

let peg_EbaseParen_def = new_definition
  `peg_EbaseParen =
     cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt gram_nE;
           cmlPEG_choicel [cmlPEG_tokeq tokens_RparT;
                    cmlPEG_seql [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt
                      gram_nElist1; cmlPEG_tokeq tokens_RparT] I;
                    cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                      gram_nEseq; cmlPEG_tokeq tokens_RparT] I]]
          peg_EbaseParenFn`;;

let peg_StructName_def = new_definition
  `peg_StructName =
     peg_tok (\t. (OPTION_BIND) (destAlphaT t) (\s.
                 OPTION_GUARD (~(s = (implode "")))) = SOME one)
         (cmlPEG_bindNT gram_nStructName o cmlPEG_mktokLf)`;;

make_size "MMLnonT";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptPapply0_def,ptPapply0_ind = define_wf
  `MEASURE (\(x0,x1). parsetree_size1 locs_size MMLnonT_size (\x. 0) x1)`
  `ptPapply0 c x2 =
   match x2 with
     [] -> []
   // can't happen
   | [pb_pt] -> cmlPEG_bindNT gram_nPapp [c; pb_pt]
   | CONS pb pbs -> ptPapply0 (cmlPEG_bindNT0 gram_nPConApp [c; pb]) pbs`;;

let ptPapply_def = new_definition
  `ptPapply x1 =
   match x1 with
     [] -> []
   // can't happen
   | [_] -> []
   // can't happen
   | CONS c rest -> ptPapply0 (cmlPEG_bindNT0 gram_nPConApp [c]) rest`;;


let cmlPEG_def = new_definition
  `cmlPEG = mk_peg (cmlPEG_pnt gram_nTopLevelDecs) "Didn't expect an EOF"
  "Failed to see expected token"
  "Failed to see expected token; saw EOF instead" "Not combinator failed"
  (FEMPTY |++
              [((INL:MMLnonT->MMLnonT+num) gram_nV,peg_V);
               ((INL:MMLnonT->MMLnonT+num) gram_nTyvarN,cmlPEG_pegf (peg_tok
                 isTyvarT cmlPEG_mktokLf) (cmlPEG_bindNT gram_nTyvarN));
               ((INL:MMLnonT->MMLnonT+num) gram_nFQV,cmlPEG_choicel
                 [cmlPEG_pegf (cmlPEG_pnt gram_nV) (cmlPEG_bindNT gram_nFQV);
                 peg_longV]);
               ((INL:MMLnonT->MMLnonT+num) gram_nEapp,
                cmlPEG_seql [cmlPEG_pnt gram_nEbase; peg_rpt (cmlPEG_pnt
                  gram_nEbase) FLAT]
                     (\l.
                        match l with
                          [] -> []
                        | CONS h t -> [FOLDL (\a b. cmlPEG_mkNd
                          ((INL:MMLnonT->MMLnonT+num) gram_nEapp) [a; b])
                              (cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num)
                                gram_nEapp) [h]) t]));
               ((INL:MMLnonT->MMLnonT+num) gram_nElist1,
                cmlPEG_seql [cmlPEG_pnt gram_nE; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt gram_nElist1] I)]
                     (cmlPEG_bindNT gram_nElist1));
               ((INL:MMLnonT->MMLnonT+num) gram_nMultOps,
                cmlPEG_pegf (
                  cmlPEG_choicel (CONS (cmlPEG_tokSymP (validMultSym o
                    explode))
                    (MAP cmlPEG_tokeq [tokens_StarT; tokens_AlphaT (implode
                      "mod"); tokens_AlphaT (implode "div")]))) (cmlPEG_bindNT
                      gram_nMultOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nAddOps,cmlPEG_pegf
                 (cmlPEG_tokSymP (validAddSym o explode)) (cmlPEG_bindNT
                 gram_nAddOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nRelOps,
                cmlPEG_pegf (cmlPEG_choicel [cmlPEG_tokeq tokens_EqualsT;
                  cmlPEG_tokSymP (validRelSym o explode)])
                     (cmlPEG_bindNT gram_nRelOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nListOps,cmlPEG_pegf
                 (cmlPEG_tokSymP (validListSym o explode)) (cmlPEG_bindNT
                 gram_nListOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nCompOps,cmlPEG_pegf
                 (cmlPEG_choicel [cmlPEG_tokeq (tokens_SymbolT (implode ":="));
                              cmlPEG_tokeq (tokens_AlphaT (implode "o"))])
                              (cmlPEG_bindNT gram_nCompOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nOpID,
                cmlPEG_choicel [peg_tok (\t. (OPTION_BIND) (destLongidT t)
                  (\(str,s).
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT gram_nOpID o
                                cmlPEG_mktokLf);
                         peg_tok (\t. (OPTION_BIND) (destSymbolT t) (\s.
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT gram_nOpID o
                                cmlPEG_mktokLf);
                         peg_tok (\t. (OPTION_BIND) (destAlphaT t) (\s.
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT gram_nOpID o
                                cmlPEG_mktokLf);
                         cmlPEG_pegf (cmlPEG_tokeq tokens_StarT)
                           (cmlPEG_bindNT gram_nOpID);
                         cmlPEG_pegf (cmlPEG_tokeq tokens_EqualsT)
                           (cmlPEG_bindNT gram_nOpID)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nEliteral,
                cmlPEG_choicel [peg_tok tokenUtils_isInt (cmlPEG_bindNT
                  gram_nEliteral o cmlPEG_mktokLf);
                         peg_tok tokenUtils_isString (cmlPEG_bindNT
                           gram_nEliteral o cmlPEG_mktokLf);
                         peg_tok isCharT (cmlPEG_bindNT gram_nEliteral o
                           cmlPEG_mktokLf);
                         peg_tok isWordT (cmlPEG_bindNT gram_nEliteral o
                           cmlPEG_mktokLf);
                         peg_tok (IS_SOME o destFFIT) (cmlPEG_bindNT
                           gram_nEliteral o cmlPEG_mktokLf)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nEbase,
                cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt gram_nEliteral)
                  (cmlPEG_bindNT gram_nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
                           cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
                           gram_nEbase);
                         peg_EbaseParen;
                         cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT;
                           cmlPEG_try (cmlPEG_pnt gram_nElist1); cmlPEG_tokeq
                           tokens_RbrackT]
                              (cmlPEG_bindNT gram_nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LetT; cmlPEG_pnt
                           gram_nLetDecs; cmlPEG_tokeq tokens_InT; cmlPEG_pnt
                           gram_nEseq;
                              cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT
                                gram_nEbase);
                         cmlPEG_pegf (cmlPEG_pnt gram_nFQV) (cmlPEG_bindNT
                           gram_nEbase);
                         cmlPEG_pegf (cmlPEG_pnt gram_nConstructorName)
                           (cmlPEG_bindNT gram_nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_OpT; cmlPEG_pnt
                           gram_nOpID] (cmlPEG_bindNT gram_nEbase)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nEseq,
                cmlPEG_seql [cmlPEG_pnt gram_nE; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt gram_nEseq] I)]
                     (cmlPEG_bindNT gram_nEseq));
               ((INL:MMLnonT->MMLnonT+num) gram_nEmult,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) gram_nEmult)
                  (cmlPEG_pnt gram_nEapp) (cmlPEG_pnt gram_nMultOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nEadd,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) gram_nEadd) (cmlPEG_pnt
                 gram_nEmult) (cmlPEG_pnt gram_nAddOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nElistop,
                cmlPEG_seql [cmlPEG_pnt gram_nEadd; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_pnt gram_nListOps; cmlPEG_pnt gram_nElistop] I)]
                     (cmlPEG_bindNT gram_nElistop));
               ((INL:MMLnonT->MMLnonT+num) gram_nErel,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) gram_nErel) (cmlPEG_pnt
                 gram_nElistop) (cmlPEG_pnt gram_nRelOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nEcomp,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) gram_nEcomp) (cmlPEG_pnt
                 gram_nErel)
                              (cmlPEG_pnt gram_nCompOps));
               ((INL:MMLnonT->MMLnonT+num) gram_nEbefore,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) gram_nEbefore) (cmlPEG_pnt
                 gram_nEcomp)
                              (cmlPEG_tokeq (tokens_AlphaT (implode
                                "before"))));
               ((INL:MMLnonT->MMLnonT+num) gram_nEtyped,cmlPEG_seql
                 [cmlPEG_pnt gram_nEbefore;
                              cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
                                tokens_ColonT; cmlPEG_pnt gram_nType] I)]
                              (cmlPEG_bindNT gram_nEtyped));
               ((INL:MMLnonT->MMLnonT+num) gram_nElogicAND,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                  gram_nElogicAND) (cmlPEG_pnt gram_nEtyped)
                           (cmlPEG_tokeq tokens_AndalsoT));
               ((INL:MMLnonT->MMLnonT+num) gram_nElogicOR,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                  gram_nElogicOR) (cmlPEG_pnt gram_nElogicAND)
                           (cmlPEG_tokeq tokens_OrelseT));
               ((INL:MMLnonT->MMLnonT+num) gram_nEhandle,
                cmlPEG_seql [cmlPEG_pnt gram_nElogicOR;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_HandleT;
                        cmlPEG_pnt gram_nPEs] I)]
                     (cmlPEG_bindNT gram_nEhandle));
               ((INL:MMLnonT->MMLnonT+num) gram_nE,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT;
                  cmlPEG_pnt gram_nE] (cmlPEG_bindNT gram_nE);
                         cmlPEG_pegf (cmlPEG_pnt gram_nEhandle)
                           (cmlPEG_bindNT gram_nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_IfT; cmlPEG_pnt
                           gram_nE; cmlPEG_tokeq tokens_ThenT; cmlPEG_pnt
                           gram_nE;
                              cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt gram_nE]
                              (cmlPEG_bindNT gram_nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
                           gram_nPattern; cmlPEG_tokeq tokens_DarrowT;
                           cmlPEG_pnt gram_nE]
                              (cmlPEG_bindNT gram_nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt
                           gram_nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt
                           gram_nPEs]
                              (cmlPEG_bindNT gram_nE)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nPEs,
                cmlPEG_seql [cmlPEG_pnt gram_nPattern; cmlPEG_tokeq
                  tokens_DarrowT; cmlPEG_pnt gram_nPE] (cmlPEG_bindNT
                  gram_nPEs));
               ((INL:MMLnonT->MMLnonT+num) gram_nPE,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_IfT;
                  cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_ThenT; cmlPEG_pnt
                  gram_nE;
                              cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt
                                gram_nPE]
                              (cmlPEG_bindNT gram_nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt
                           gram_nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt
                           gram_nPEs]
                              (cmlPEG_bindNT gram_nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
                           gram_nPattern; cmlPEG_tokeq tokens_DarrowT;
                           cmlPEG_pnt gram_nE]
                              (cmlPEG_bindNT gram_nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT; cmlPEG_pnt
                           gram_nPE] (cmlPEG_bindNT gram_nPE);
                         cmlPEG_seql [cmlPEG_pnt gram_nElogicOR; cmlPEG_pnt
                           gram_nPEsfx] (cmlPEG_bindNT gram_nPE)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nPEsfx,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_HandleT;
                  cmlPEG_pnt gram_nPEs] (cmlPEG_bindNT gram_nPEsfx);
                         cmlPEG_seql [cmlPEG_tokeq tokens_BarT; cmlPEG_pnt
                           gram_nPEs] (cmlPEG_bindNT gram_nPEsfx);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           gram_nPEsfx)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nAndFDecls,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                  gram_nAndFDecls) (cmlPEG_pnt gram_nFDecl) (cmlPEG_tokeq
                  tokens_AndT));
               ((INL:MMLnonT->MMLnonT+num) gram_nFDecl,
                cmlPEG_seql [cmlPEG_pnt gram_nV; cmlPEG_pnt
                  gram_nPbaseList1; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
                  gram_nE]
                     (cmlPEG_bindNT gram_nFDecl));
               ((INL:MMLnonT->MMLnonT+num) gram_nPbaseList1,
                cmlPEG_seql [cmlPEG_pnt gram_nPbase; cmlPEG_try (cmlPEG_pnt
                  gram_nPbaseList1)]
                     (cmlPEG_bindNT gram_nPbaseList1));
               ((INL:MMLnonT->MMLnonT+num) gram_nType,
                cmlPEG_seql [cmlPEG_pnt gram_nPType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_ArrowT; cmlPEG_pnt gram_nType] I)]
                     (cmlPEG_bindNT gram_nType));
               ((INL:MMLnonT->MMLnonT+num) gram_nDType,
                cmlPEG_seql [cmlPEG_pnt gram_nTbase; peg_rpt (cmlPEG_pnt
                  gram_nTyOp) FLAT]
                     (\subs.
                        match subs with
                            [] -> []
                          | CONS h t -> [FOLDL (\a b. cmlPEG_mkNd
                            ((INL:MMLnonT->MMLnonT+num) gram_nDType) [a; b])
                              (cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num)
                                gram_nDType) [h]) t]));
               ((INL:MMLnonT->MMLnonT+num) gram_nTbase,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                    gram_nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
                    gram_nTbase);
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                    gram_nTypeList2; cmlPEG_tokeq tokens_RparT; cmlPEG_pnt
                    gram_nTyOp]
                       (cmlPEG_bindNT gram_nTbase);
                  peg_tok isTyvarT (cmlPEG_bindNT gram_nTbase o
                    cmlPEG_mktokLf);
                  cmlPEG_pegf (cmlPEG_pnt gram_nTyOp) (cmlPEG_bindNT
                    gram_nTbase)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nPTbase,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                    gram_nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
                    gram_nPTbase);
                  peg_tok isTyvarT (cmlPEG_bindNT gram_nPTbase o
                    cmlPEG_mktokLf);
                  cmlPEG_pegf (cmlPEG_pnt gram_nTyOp) (cmlPEG_bindNT
                    gram_nPTbase)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nTypeList2,
                cmlPEG_seql [cmlPEG_pnt gram_nType; cmlPEG_tokeq
                  tokens_CommaT; cmlPEG_pnt gram_nTypeList1]
                     (cmlPEG_bindNT gram_nTypeList2));
               ((INL:MMLnonT->MMLnonT+num) gram_nTypeList1,
                cmlPEG_seql [cmlPEG_pnt gram_nType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt gram_nTypeList1] I)]
                     (cmlPEG_bindNT gram_nTypeList1));
               ((INL:MMLnonT->MMLnonT+num) gram_nTbaseList,
                cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_pnt
                  gram_nPTbase; cmlPEG_pnt gram_nTbaseList] I))
                     (cmlPEG_bindNT gram_nTbaseList));
               ((INL:MMLnonT->MMLnonT+num) gram_nTyOp,
                cmlPEG_pegf (cmlPEG_choicel [cmlPEG_pnt gram_nUQTyOp;
                  peg_tok isLongidT cmlPEG_mktokLf])
                     (cmlPEG_bindNT gram_nTyOp));
               ((INL:MMLnonT->MMLnonT+num) gram_nUQTyOp,
                cmlPEG_pegf (peg_tok isAlphaSym cmlPEG_mktokLf)
                  (cmlPEG_bindNT gram_nUQTyOp));
               ((INL:MMLnonT->MMLnonT+num) gram_nPType,
                cmlPEG_seql [cmlPEG_pnt gram_nDType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_StarT; cmlPEG_pnt gram_nPType] I)]
                     (cmlPEG_bindNT gram_nPType));
               ((INL:MMLnonT->MMLnonT+num) gram_nTypeName,
                cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt gram_nUQTyOp)
                  (cmlPEG_bindNT gram_nTypeName);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                           gram_nTyVarList;
                              cmlPEG_tokeq tokens_RparT; cmlPEG_pnt
                                gram_nUQTyOp] (cmlPEG_bindNT gram_nTypeName);
                         cmlPEG_seql [peg_tok isTyvarT cmlPEG_mktokLf;
                           cmlPEG_pnt gram_nUQTyOp]
                              (cmlPEG_bindNT gram_nTypeName)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nTyVarList,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                  gram_nTyVarList) (cmlPEG_pnt gram_nTyvarN) (cmlPEG_tokeq
                  tokens_CommaT));
               ((INL:MMLnonT->MMLnonT+num) gram_nTypeDec,peg_TypeDec);
               ((INL:MMLnonT->MMLnonT+num) gram_nDtypeDecl,
                cmlPEG_seql [cmlPEG_pnt gram_nTypeName;
                      cmlPEG_tokeq tokens_EqualsT;
                      cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                        gram_nDtypeCons) (cmlPEG_pnt gram_nDconstructor)
                        (cmlPEG_tokeq tokens_BarT)]
                     (cmlPEG_bindNT gram_nDtypeDecl));
               ((INL:MMLnonT->MMLnonT+num) gram_nDconstructor,
                cmlPEG_seql [cmlPEG_pnt gram_nUQConstructorName; cmlPEG_pnt
                  gram_nTbaseList]
                     (cmlPEG_bindNT gram_nDconstructor));
               ((INL:MMLnonT->MMLnonT+num)
                 gram_nUQConstructorName,peg_UQConstructorName);
               ((INL:MMLnonT->MMLnonT+num) gram_nConstructorName,
                cmlPEG_choicel [
                  cmlPEG_pegf (cmlPEG_pnt gram_nUQConstructorName)
                    (cmlPEG_bindNT gram_nConstructorName);
                  peg_tok (\t. (OPTION_BIND) (destLongidT t) (\(str,s).
                             OPTION_GUARD (~(s = (implode "")) /\
                              isAlpha (strsub s 0) /\
                              isUpper (strsub s 0))) = SOME one)
                      (cmlPEG_bindNT gram_nConstructorName o
                        cmlPEG_mktokLf)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nPbase,
                cmlPEG_pegf
                  (cmlPEG_choicel [cmlPEG_pnt gram_nV; cmlPEG_pnt
                    gram_nConstructorName; peg_tok tokenUtils_isInt
                    cmlPEG_mktokLf;
                            peg_tok tokenUtils_isString cmlPEG_mktokLf;
                              peg_tok isCharT cmlPEG_mktokLf;
                            cmlPEG_pnt gram_nPtuple; cmlPEG_tokeq
                              tokens_UnderbarT;
                            cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT;
                              cmlPEG_try (cmlPEG_pnt gram_nPatternList);
                              cmlPEG_tokeq tokens_RbrackT] I;
                            cmlPEG_seql [cmlPEG_tokeq tokens_OpT; cmlPEG_pnt
                              gram_nOpID] I])
                  (cmlPEG_bindNT gram_nPbase));
               ((INL:MMLnonT->MMLnonT+num) gram_nPapp,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt
                  gram_nConstructorName; peg_rpt (cmlPEG_pnt gram_nPbase) FLAT]
                          (\pts. if LENGTH pts = 1 then
                              cmlPEG_bindNT gram_nPapp (cmlPEG_bindNT
                                gram_nPbase pts)
                              else match pts with
                              [] -> []
                              | [
                              // can't happen
                              c] -> []
                              |
                              // can't happen
                              _ -> ptPapply pts);
                         cmlPEG_pegf (cmlPEG_pnt gram_nPbase) (cmlPEG_bindNT
                           gram_nPapp)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nPcons,
                cmlPEG_seql [cmlPEG_pnt gram_nPapp;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq (tokens_SymbolT
                        (implode "::")); cmlPEG_pnt gram_nPcons] I)]
                     (cmlPEG_bindNT gram_nPcons));
               ((INL:MMLnonT->MMLnonT+num) gram_nPas,
                cmlPEG_seql [cmlPEG_try (cmlPEG_seql [cmlPEG_pnt gram_nV;
                  cmlPEG_tokeq tokens_AsT] I);
                      cmlPEG_pnt gram_nPcons]
                     (cmlPEG_bindNT gram_nPas));
               ((INL:MMLnonT->MMLnonT+num) gram_nPattern,
                cmlPEG_seql [cmlPEG_pnt gram_nPas; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt gram_nType] I)]
                     (cmlPEG_bindNT gram_nPattern));
               ((INL:MMLnonT->MMLnonT+num) gram_nPatternList,
                cmlPEG_seql [cmlPEG_pnt gram_nPattern;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_CommaT;
                        cmlPEG_pnt gram_nPatternList] I)]
                     (cmlPEG_bindNT gram_nPatternList));
               ((INL:MMLnonT->MMLnonT+num) gram_nPtuple,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
                  cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT gram_nPtuple);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                           gram_nPatternList; cmlPEG_tokeq tokens_RparT]
                              (cmlPEG_bindNT gram_nPtuple)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nLetDec,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT;
                  cmlPEG_pnt gram_nPattern; cmlPEG_tokeq tokens_EqualsT;
                  cmlPEG_pnt gram_nE]
                              (cmlPEG_bindNT gram_nLetDec);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt
                           gram_nAndFDecls] (cmlPEG_bindNT gram_nLetDec)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nLetDecs,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt gram_nLetDec;
                  cmlPEG_pnt gram_nLetDecs] (cmlPEG_bindNT gram_nLetDecs);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt gram_nLetDecs] (cmlPEG_bindNT
                           gram_nLetDecs);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           gram_nLetDecs)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nDecl,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt
                    gram_nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
                    gram_nE]
                       (cmlPEG_bindNT gram_nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt
                    gram_nAndFDecls] (cmlPEG_bindNT gram_nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_ExceptionT; cmlPEG_pnt
                    gram_nDconstructor] (cmlPEG_bindNT gram_nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_LocalT; cmlPEG_pnt
                    gram_nDecls; cmlPEG_tokeq tokens_InT; cmlPEG_pnt
                    gram_nDecls;
                        cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT
                          gram_nDecl);
                  cmlPEG_seql [cmlPEG_pnt gram_nTypeDec] (cmlPEG_bindNT
                    gram_nDecl);
                  cmlPEG_seql [cmlPEG_pnt gram_nTypeAbbrevDec]
                    (cmlPEG_bindNT gram_nDecl);
                  cmlPEG_seql [cmlPEG_pnt gram_nStructure] (cmlPEG_bindNT
                    gram_nDecl)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nTypeAbbrevDec,
                cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt
                  gram_nTypeName; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
                  gram_nType]
                     (cmlPEG_bindNT gram_nTypeAbbrevDec));
               ((INL:MMLnonT->MMLnonT+num) gram_nDecls,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt gram_nDecl;
                  cmlPEG_pnt gram_nDecls] (cmlPEG_bindNT gram_nDecls);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt gram_nDecls] (cmlPEG_bindNT gram_nDecls);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           gram_nDecls)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nOptTypEqn,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_EqualsT;
                  cmlPEG_pnt gram_nType] (cmlPEG_bindNT gram_nOptTypEqn);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           gram_nOptTypEqn)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nSpecLine,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT;
                  cmlPEG_pnt gram_nV; cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt
                  gram_nType]
                              (cmlPEG_bindNT gram_nSpecLine);
                         cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt
                           gram_nTypeName; cmlPEG_pnt gram_nOptTypEqn]
                              (cmlPEG_bindNT gram_nSpecLine);
                         cmlPEG_seql [cmlPEG_tokeq tokens_ExceptionT;
                           cmlPEG_pnt gram_nDconstructor] (cmlPEG_bindNT
                           gram_nSpecLine);
                         cmlPEG_pegf (cmlPEG_pnt gram_nTypeDec)
                           (cmlPEG_bindNT gram_nSpecLine)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nSpecLineList,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt gram_nSpecLine;
                  cmlPEG_pnt gram_nSpecLineList]
                              (cmlPEG_bindNT gram_nSpecLineList);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt gram_nSpecLineList]
                              (cmlPEG_bindNT gram_nSpecLineList);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           gram_nSpecLineList)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nSignatureValue,
                cmlPEG_seql [cmlPEG_tokeq tokens_SigT; cmlPEG_pnt
                  gram_nSpecLineList; cmlPEG_tokeq tokens_EndT]
                     (cmlPEG_bindNT gram_nSignatureValue));
               ((INL:MMLnonT->MMLnonT+num)
                 gram_nOptionalSignatureAscription,
                cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
                  tokens_SealT; cmlPEG_pnt gram_nSignatureValue] I))
                     (cmlPEG_bindNT gram_nOptionalSignatureAscription));
               ((INL:MMLnonT->MMLnonT+num) gram_nStructName,peg_StructName);
               ((INL:MMLnonT->MMLnonT+num) gram_nStructure,
                cmlPEG_seql [cmlPEG_tokeq tokens_StructureT; cmlPEG_pnt
                  gram_nStructName; cmlPEG_pnt
                  gram_nOptionalSignatureAscription;
                      cmlPEG_tokeq tokens_EqualsT; cmlPEG_tokeq
                        tokens_StructT; cmlPEG_pnt gram_nDecls; cmlPEG_tokeq
                        tokens_EndT]
                     (cmlPEG_bindNT gram_nStructure));
               ((INL:MMLnonT->MMLnonT+num) gram_nTopLevelDecs,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_pnt gram_nE; cmlPEG_tokeq
                    tokens_SemicolonT; cmlPEG_pnt gram_nTopLevelDecs]
                       (cmlPEG_bindNT gram_nTopLevelDecs);
                  cmlPEG_seql [cmlPEG_pnt gram_nDecl; cmlPEG_pnt
                    gram_nNonETopLevelDecs]
                       (cmlPEG_bindNT gram_nTopLevelDecs);
                  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                    gram_nTopLevelDecs]
                       (cmlPEG_bindNT gram_nTopLevelDecs);
                  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                    gram_nTopLevelDecs)]);
               ((INL:MMLnonT->MMLnonT+num) gram_nNonETopLevelDecs,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_pnt gram_nDecl; cmlPEG_pnt
                    gram_nNonETopLevelDecs]
                       (cmlPEG_bindNT gram_nNonETopLevelDecs);
                  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                    gram_nTopLevelDecs]
                       (cmlPEG_bindNT gram_nNonETopLevelDecs);
                  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                    gram_nNonETopLevelDecs)])])`;;

(* HOL4 cmlPEGScript.sml:526-532: the ML values that the definitions below
   antiquote *)
(* can't use srw_ss() as it will attack the bodies of the rules,
   and in particular, will destroy predicates from tok
   constructors of the form
        do ... od = SOME ()
   which matches optionTheory.OPTION_BIND_EQUALS_OPTION, putting
   an existential into our rewrite thereby *)
(* HOL4 cmlPEGScript.sml:539-541: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:543-559: a theorem that HOL4 states as the value of
   an ML expression: cmlpeg_rules_applied *)

(* HOL4 cmlPEGScript.sml:561-566: HOL4 computes this statement *)
let FDOM_cmlPEG = prove
 (`FDOM (peg_rules cmlPEG) = INSERT (sum_INL gram_nNonETopLevelDecs) (INSERT
  (sum_INL gram_nTopLevelDecs) (INSERT (sum_INL gram_nStructure) (INSERT
  (sum_INL gram_nStructName) (INSERT (sum_INL
  gram_nOptionalSignatureAscription) (INSERT (sum_INL gram_nSignatureValue)
  (INSERT (sum_INL gram_nSpecLineList) (INSERT (sum_INL gram_nSpecLine)
  (INSERT (sum_INL gram_nOptTypEqn) (INSERT (sum_INL gram_nDecls) (INSERT
  (sum_INL gram_nTypeAbbrevDec) (INSERT (sum_INL gram_nDecl) (INSERT (sum_INL
  gram_nLetDecs) (INSERT (sum_INL gram_nLetDec) (INSERT (sum_INL
  gram_nPtuple) (INSERT (sum_INL gram_nPatternList) (INSERT (sum_INL
  gram_nPattern) (INSERT (sum_INL gram_nPas) (INSERT (sum_INL gram_nPcons)
  (INSERT (sum_INL gram_nPapp) (INSERT (sum_INL gram_nPbase) (INSERT (sum_INL
  gram_nConstructorName) (INSERT (sum_INL gram_nUQConstructorName) (INSERT
  (sum_INL gram_nDconstructor) (INSERT (sum_INL gram_nDtypeDecl) (INSERT
  (sum_INL gram_nTypeDec) (INSERT (sum_INL gram_nTyVarList) (INSERT (sum_INL
  gram_nTypeName) (INSERT (sum_INL gram_nPType) (INSERT (sum_INL
  gram_nUQTyOp) (INSERT (sum_INL gram_nTyOp) (INSERT (sum_INL
  gram_nTbaseList) (INSERT (sum_INL gram_nTypeList1) (INSERT (sum_INL
  gram_nTypeList2) (INSERT (sum_INL gram_nPTbase) (INSERT (sum_INL
  gram_nTbase) (INSERT (sum_INL gram_nDType) (INSERT (sum_INL gram_nType)
  (INSERT (sum_INL gram_nPbaseList1) (INSERT (sum_INL gram_nFDecl) (INSERT
  (sum_INL gram_nAndFDecls) (INSERT (sum_INL gram_nPEsfx) (INSERT (sum_INL
  gram_nPE) (INSERT (sum_INL gram_nPEs) (INSERT (sum_INL gram_nE) (INSERT
  (sum_INL gram_nEhandle) (INSERT (sum_INL gram_nElogicOR) (INSERT (sum_INL
  gram_nElogicAND) (INSERT (sum_INL gram_nEtyped) (INSERT (sum_INL
  gram_nEbefore) (INSERT (sum_INL gram_nEcomp) (INSERT (sum_INL gram_nErel)
  (INSERT (sum_INL gram_nElistop) (INSERT (sum_INL gram_nEadd) (INSERT
  (sum_INL gram_nEmult) (INSERT (sum_INL gram_nEseq) (INSERT (sum_INL
  gram_nEbase) (INSERT (sum_INL gram_nEliteral) (INSERT (sum_INL gram_nOpID)
  (INSERT (sum_INL gram_nCompOps) (INSERT (sum_INL gram_nListOps) (INSERT
  (sum_INL gram_nRelOps) (INSERT (sum_INL gram_nAddOps) (INSERT (sum_INL
  gram_nMultOps) (INSERT (sum_INL gram_nElist1) (INSERT (sum_INL gram_nEapp)
  (INSERT (sum_INL gram_nFQV) (INSERT (sum_INL gram_nTyvarN) (INSERT (sum_INL
  gram_nV)
  EMPTY))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:568-571: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:573: the ML values that the definitions below
   antiquote *)

(* HOL4 cmlPEGScript.sml:575-580: HOL4 computes this statement *)
(* [compute] *)
let cmlPEG_exec_thm = prove
 (`peg_exec cmlPEG (peg_nt (sum_INL gram_nV)
  (nfn:((tokens_token,MMLnonT,locs)parsetree)
  list->((tokens_token,MMLnonT,locs)parsetree) list)) (i:(tokens_token#locs)
  list) (r:((((tokens_token,MMLnonT,locs)parsetree) list) option) list)
  (eo:(locs#char list) option) (errs:(locs#char list) list)
  (k:(tokens_token,MMLnonT,((tokens_token,MMLnonT,locs)parsetree) list,char
  list)kont) (fk:(tokens_token,MMLnonT,((tokens_token,MMLnonT,locs)parsetree)
  list,char list)kont) = peg_exec cmlPEG peg_V i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nUQTyOp) nfn) i r eo errs k
  fk = peg_exec cmlPEG (cmlPEG_pegf (peg_tok isAlphaSym cmlPEG_mktokLf)
  (cmlPEG_bindNT gram_nUQTyOp)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nUQConstructorName) nfn) i r eo
  errs k fk = peg_exec cmlPEG peg_UQConstructorName i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nTyvarN)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf (peg_tok isTyvarT
  cmlPEG_mktokLf) (cmlPEG_bindNT gram_nTyvarN)) i r eo errs (pegexec_appf1
  nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nTypeName) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt
  gram_nUQTyOp) (cmlPEG_bindNT gram_nTypeName); cmlPEG_seql [cmlPEG_tokeq
  tokens_LparT; cmlPEG_pnt gram_nTyVarList; cmlPEG_tokeq tokens_RparT;
  cmlPEG_pnt gram_nUQTyOp] (cmlPEG_bindNT gram_nTypeName); cmlPEG_seql
  [peg_tok isTyvarT cmlPEG_mktokLf; cmlPEG_pnt gram_nUQTyOp] (cmlPEG_bindNT
  gram_nTypeName)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nTypeList2) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nType; cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt
  gram_nTypeList1] (cmlPEG_bindNT gram_nTypeList2)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nTypeList1) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt gram_nType; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_CommaT; cmlPEG_pnt gram_nTypeList1] I)] (cmlPEG_bindNT
  gram_nTypeList1)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nTypeDec) nfn) i r eo errs k fk = peg_exec cmlPEG
  peg_TypeDec i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt
  (sum_INL gram_nTypeAbbrevDec) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt gram_nTypeName;
  cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt gram_nType] (cmlPEG_bindNT
  gram_nTypeAbbrevDec)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (sum_INL gram_nType) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nPType; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_ArrowT; cmlPEG_pnt gram_nType] I)] (cmlPEG_bindNT gram_nType)) i r
  eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nTyVarList) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix
  (sum_INL gram_nTyVarList) (cmlPEG_pnt gram_nTyvarN) (cmlPEG_tokeq
  tokens_CommaT)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nTyOp) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_pegf (cmlPEG_choicel [cmlPEG_pnt gram_nUQTyOp; peg_tok isLongidT
  cmlPEG_mktokLf]) (cmlPEG_bindNT gram_nTyOp)) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nTopLevelDecs) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt
  gram_nE; cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt gram_nTopLevelDecs]
  (cmlPEG_bindNT gram_nTopLevelDecs); cmlPEG_seql [cmlPEG_pnt gram_nDecl;
  cmlPEG_pnt gram_nNonETopLevelDecs] (cmlPEG_bindNT gram_nTopLevelDecs);
  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt gram_nTopLevelDecs]
  (cmlPEG_bindNT gram_nTopLevelDecs); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT gram_nTopLevelDecs)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nTbaseList) nfn) i r eo errs k fk
  = peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_pnt
  gram_nPTbase; cmlPEG_pnt gram_nTbaseList] I)) (cmlPEG_bindNT
  gram_nTbaseList)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nTbase) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
  gram_nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT gram_nTbase);
  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt gram_nTypeList2;
  cmlPEG_tokeq tokens_RparT; cmlPEG_pnt gram_nTyOp] (cmlPEG_bindNT
  gram_nTbase); peg_tok isTyvarT (cmlPEG_bindNT gram_nTbase o
  cmlPEG_mktokLf); cmlPEG_pegf (cmlPEG_pnt gram_nTyOp) (cmlPEG_bindNT
  gram_nTbase)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nStructure) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_tokeq tokens_StructureT; cmlPEG_pnt gram_nStructName;
  cmlPEG_pnt gram_nOptionalSignatureAscription; cmlPEG_tokeq tokens_EqualsT;
  cmlPEG_tokeq tokens_StructT; cmlPEG_pnt gram_nDecls; cmlPEG_tokeq
  tokens_EndT] (cmlPEG_bindNT gram_nStructure)) i r eo errs (pegexec_appf1
  nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nStructName) nfn) i r eo
  errs k fk = peg_exec cmlPEG peg_StructName i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nSpecLineList) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt
  gram_nSpecLine; cmlPEG_pnt gram_nSpecLineList] (cmlPEG_bindNT
  gram_nSpecLineList); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
  cmlPEG_pnt gram_nSpecLineList] (cmlPEG_bindNT gram_nSpecLineList);
  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT gram_nSpecLineList)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nSpecLine) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt gram_nV; cmlPEG_tokeq
  tokens_ColonT; cmlPEG_pnt gram_nType] (cmlPEG_bindNT gram_nSpecLine);
  cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt gram_nTypeName;
  cmlPEG_pnt gram_nOptTypEqn] (cmlPEG_bindNT gram_nSpecLine); cmlPEG_seql
  [cmlPEG_tokeq tokens_ExceptionT; cmlPEG_pnt gram_nDconstructor]
  (cmlPEG_bindNT gram_nSpecLine); cmlPEG_pegf (cmlPEG_pnt gram_nTypeDec)
  (cmlPEG_bindNT gram_nSpecLine)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nSignatureValue) nfn) i r eo errs
  k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_tokeq tokens_SigT; cmlPEG_pnt
  gram_nSpecLineList; cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT
  gram_nSignatureValue)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (sum_INL gram_nRelOps) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_pegf (cmlPEG_choicel [cmlPEG_tokeq tokens_EqualsT;
  cmlPEG_tokSymP (validRelSym o explode)]) (cmlPEG_bindNT gram_nRelOps)) i r
  eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nPtuple) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_tokeq tokens_RparT]
  (cmlPEG_bindNT gram_nPtuple); cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
  cmlPEG_pnt gram_nPatternList; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
  gram_nPtuple)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nPcons) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nPapp; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  (tokens_SymbolT (implode "::")); cmlPEG_pnt gram_nPcons] I)] (cmlPEG_bindNT
  gram_nPcons)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nPbaseList1) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nPbase; cmlPEG_try (cmlPEG_pnt
  gram_nPbaseList1)] (cmlPEG_bindNT gram_nPbaseList1)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPbase)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_choicel
  [cmlPEG_pnt gram_nV; cmlPEG_pnt gram_nConstructorName; peg_tok
  tokenUtils_isInt cmlPEG_mktokLf; peg_tok tokenUtils_isString
  cmlPEG_mktokLf; peg_tok isCharT cmlPEG_mktokLf; cmlPEG_pnt gram_nPtuple;
  cmlPEG_tokeq tokens_UnderbarT; cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT;
  cmlPEG_try (cmlPEG_pnt gram_nPatternList); cmlPEG_tokeq tokens_RbrackT] I;
  cmlPEG_seql [cmlPEG_tokeq tokens_OpT; cmlPEG_pnt gram_nOpID] I])
  (cmlPEG_bindNT gram_nPbase)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPatternList) nfn) i r eo errs k
  fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nPattern; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt gram_nPatternList] I)]
  (cmlPEG_bindNT gram_nPatternList)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPattern) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nPas; cmlPEG_try (cmlPEG_seql
  [cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt gram_nType] I)] (cmlPEG_bindNT
  gram_nPattern)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nPas) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_try (cmlPEG_seql [cmlPEG_pnt gram_nV; cmlPEG_tokeq
  tokens_AsT] I); cmlPEG_pnt gram_nPcons] (cmlPEG_bindNT gram_nPas)) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nPapp) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_seql [cmlPEG_pnt gram_nConstructorName; peg_rpt (cmlPEG_pnt
  gram_nPbase) FLAT] (\(pts:((tokens_token,MMLnonT,locs)parsetree) list). (if
  LENGTH pts = 1 then cmlPEG_bindNT gram_nPapp (cmlPEG_bindNT gram_nPbase
  pts) else (match pts with [] -> [] | (CONS c v3) -> (match v3 with [] -> []
  | (CONS v6 v7) -> ptPapply pts)))); cmlPEG_pegf (cmlPEG_pnt gram_nPbase)
  (cmlPEG_bindNT gram_nPapp)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPType) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nDType; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq tokens_StarT; cmlPEG_pnt gram_nPType] I)]
  (cmlPEG_bindNT gram_nPType)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPTbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
  cmlPEG_pnt gram_nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
  gram_nPTbase); peg_tok isTyvarT (cmlPEG_bindNT gram_nPTbase o
  cmlPEG_mktokLf); cmlPEG_pegf (cmlPEG_pnt gram_nTyOp) (cmlPEG_bindNT
  gram_nPTbase)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nPEsfx) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_HandleT; cmlPEG_pnt
  gram_nPEs] (cmlPEG_bindNT gram_nPEsfx); cmlPEG_seql [cmlPEG_tokeq
  tokens_BarT; cmlPEG_pnt gram_nPEs] (cmlPEG_bindNT gram_nPEsfx); cmlPEG_pegf
  (peg_empty []) (cmlPEG_bindNT gram_nPEsfx)]) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPEs) nfn) i r eo errs k fk
  = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nPattern; cmlPEG_tokeq
  tokens_DarrowT; cmlPEG_pnt gram_nPE] (cmlPEG_bindNT gram_nPEs)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nPE) nfn)
  i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql
  [cmlPEG_tokeq tokens_IfT; cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_ThenT;
  cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt gram_nPE]
  (cmlPEG_bindNT gram_nPE); cmlPEG_seql [cmlPEG_tokeq tokens_CaseT;
  cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt gram_nPEs]
  (cmlPEG_bindNT gram_nPE); cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
  gram_nPattern; cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt gram_nE]
  (cmlPEG_bindNT gram_nPE); cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT;
  cmlPEG_pnt gram_nPE] (cmlPEG_bindNT gram_nPE); cmlPEG_seql [cmlPEG_pnt
  gram_nElogicOR; cmlPEG_pnt gram_nPEsfx] (cmlPEG_bindNT gram_nPE)]) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nPConApp) nfn) i r eo errs k fk = pegexec_Looped /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nOptionalSignatureAscription) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_SealT; cmlPEG_pnt gram_nSignatureValue] I)) (cmlPEG_bindNT
  gram_nOptionalSignatureAscription)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nOptTypEqn) nfn) i r eo errs k fk
  = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_EqualsT; cmlPEG_pnt gram_nType] (cmlPEG_bindNT gram_nOptTypEqn);
  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT gram_nOptTypEqn)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nOpID)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [peg_tok
  (\(t:tokens_token). OPTION_BIND (destLongidT t)
  (\((str:tokens_path),(s:mlstring)). OPTION_GUARD (~(s = implode []))) =
  SOME one) (cmlPEG_bindNT gram_nOpID o cmlPEG_mktokLf); peg_tok
  (\(t:tokens_token). OPTION_BIND (destSymbolT t) (\(s:mlstring).
  OPTION_GUARD (~(s = implode []))) = SOME one) (cmlPEG_bindNT gram_nOpID o
  cmlPEG_mktokLf); peg_tok (\(t:tokens_token). OPTION_BIND (destAlphaT t)
  (\(s:mlstring). OPTION_GUARD (~(s = implode []))) = SOME one)
  (cmlPEG_bindNT gram_nOpID o cmlPEG_mktokLf); cmlPEG_pegf (cmlPEG_tokeq
  tokens_StarT) (cmlPEG_bindNT gram_nOpID); cmlPEG_pegf (cmlPEG_tokeq
  tokens_EqualsT) (cmlPEG_bindNT gram_nOpID)]) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nNonETopLevelDecs) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt
  gram_nDecl; cmlPEG_pnt gram_nNonETopLevelDecs] (cmlPEG_bindNT
  gram_nNonETopLevelDecs); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
  cmlPEG_pnt gram_nTopLevelDecs] (cmlPEG_bindNT gram_nNonETopLevelDecs);
  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT gram_nNonETopLevelDecs)]) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nMultOps) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf
  (cmlPEG_choicel (CONS (cmlPEG_tokSymP (validMultSym o explode)) (MAP
  cmlPEG_tokeq [tokens_StarT; tokens_AlphaT (implode "mod"); tokens_AlphaT
  (implode "div")]))) (cmlPEG_bindNT gram_nMultOps)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nListOps)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_tokSymP
  (validListSym o explode)) (cmlPEG_bindNT gram_nListOps)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nLetDecs)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql
  [cmlPEG_pnt gram_nLetDec; cmlPEG_pnt gram_nLetDecs] (cmlPEG_bindNT
  gram_nLetDecs); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
  gram_nLetDecs] (cmlPEG_bindNT gram_nLetDecs); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT gram_nLetDecs)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nLetDec) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT;
  cmlPEG_pnt gram_nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt gram_nE]
  (cmlPEG_bindNT gram_nLetDec); cmlPEG_seql [cmlPEG_tokeq tokens_FunT;
  cmlPEG_pnt gram_nAndFDecls] (cmlPEG_bindNT gram_nLetDec)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nFQV)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_pegf
  (cmlPEG_pnt gram_nV) (cmlPEG_bindNT gram_nFQV); peg_longV]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nFDecl)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nV;
  cmlPEG_pnt gram_nPbaseList1; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
  gram_nE] (cmlPEG_bindNT gram_nFDecl)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEtyped) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nEbefore; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt gram_nType] I)]
  (cmlPEG_bindNT gram_nEtyped)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEtuple) nfn) i r eo errs k fk =
  pegexec_Looped /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEseq) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nE; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt gram_nEseq] I)]
  (cmlPEG_bindNT gram_nEseq)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nErel) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_peg_linfix (sum_INL gram_nErel) (cmlPEG_pnt
  gram_nElistop) (cmlPEG_pnt gram_nRelOps)) i r eo errs (pegexec_appf1 nfn k)
  fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEmult) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_peg_linfix (sum_INL gram_nEmult) (cmlPEG_pnt
  gram_nEapp) (cmlPEG_pnt gram_nMultOps)) i r eo errs (pegexec_appf1 nfn k)
  fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nElogicOR) nfn) i r eo errs k
  fk = peg_exec cmlPEG (cmlPEG_peg_linfix (sum_INL gram_nElogicOR)
  (cmlPEG_pnt gram_nElogicAND) (cmlPEG_tokeq tokens_OrelseT)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nElogicAND) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix
  (sum_INL gram_nElogicAND) (cmlPEG_pnt gram_nEtyped) (cmlPEG_tokeq
  tokens_AndalsoT)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nEliteral) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [peg_tok tokenUtils_isInt (cmlPEG_bindNT gram_nEliteral o
  cmlPEG_mktokLf); peg_tok tokenUtils_isString (cmlPEG_bindNT gram_nEliteral
  o cmlPEG_mktokLf); peg_tok isCharT (cmlPEG_bindNT gram_nEliteral o
  cmlPEG_mktokLf); peg_tok isWordT (cmlPEG_bindNT gram_nEliteral o
  cmlPEG_mktokLf); peg_tok (IS_SOME o destFFIT) (cmlPEG_bindNT gram_nEliteral
  o cmlPEG_mktokLf)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nElistop) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nEadd; cmlPEG_try (cmlPEG_seql [cmlPEG_pnt
  gram_nListOps; cmlPEG_pnt gram_nElistop] I)] (cmlPEG_bindNT gram_nElistop))
  i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nElist2) nfn) i r eo errs k fk = pegexec_Looped /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nElist1) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt gram_nE; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_CommaT; cmlPEG_pnt gram_nElist1] I)] (cmlPEG_bindNT gram_nElist1)) i
  r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nEhandle) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt gram_nElogicOR; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_HandleT; cmlPEG_pnt gram_nPEs] I)] (cmlPEG_bindNT gram_nEhandle)) i
  r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nEcomp) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix
  (sum_INL gram_nEcomp) (cmlPEG_pnt gram_nErel) (cmlPEG_pnt gram_nCompOps)) i
  r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nEbefore) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix
  (sum_INL gram_nEbefore) (cmlPEG_pnt gram_nEcomp) (cmlPEG_tokeq
  (tokens_AlphaT (implode "before")))) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt gram_nEliteral)
  (cmlPEG_bindNT gram_nEbase); cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
  cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT gram_nEbase); peg_EbaseParen;
  cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT; cmlPEG_try (cmlPEG_pnt
  gram_nElist1); cmlPEG_tokeq tokens_RbrackT] (cmlPEG_bindNT gram_nEbase);
  cmlPEG_seql [cmlPEG_tokeq tokens_LetT; cmlPEG_pnt gram_nLetDecs;
  cmlPEG_tokeq tokens_InT; cmlPEG_pnt gram_nEseq; cmlPEG_tokeq tokens_EndT]
  (cmlPEG_bindNT gram_nEbase); cmlPEG_pegf (cmlPEG_pnt gram_nFQV)
  (cmlPEG_bindNT gram_nEbase); cmlPEG_pegf (cmlPEG_pnt gram_nConstructorName)
  (cmlPEG_bindNT gram_nEbase); cmlPEG_seql [cmlPEG_tokeq tokens_OpT;
  cmlPEG_pnt gram_nOpID] (cmlPEG_bindNT gram_nEbase)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEapp)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt
  gram_nEbase; peg_rpt (cmlPEG_pnt gram_nEbase) FLAT]
  (\(l:((tokens_token,MMLnonT,locs)parsetree) list). (match l with [] -> [] |
  (CONS h t1) -> [FOLDL (\(a:(tokens_token,MMLnonT,locs)parsetree)
  (b:(tokens_token,MMLnonT,locs)parsetree). cmlPEG_mkNd (sum_INL gram_nEapp)
  [a; b]) (cmlPEG_mkNd (sum_INL gram_nEapp) [h]) t1]))) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nEadd)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix (sum_INL
  gram_nEadd) (cmlPEG_pnt gram_nEmult) (cmlPEG_pnt gram_nAddOps)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nE) nfn)
  i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql
  [cmlPEG_tokeq tokens_RaiseT; cmlPEG_pnt gram_nE] (cmlPEG_bindNT gram_nE);
  cmlPEG_pegf (cmlPEG_pnt gram_nEhandle) (cmlPEG_bindNT gram_nE); cmlPEG_seql
  [cmlPEG_tokeq tokens_IfT; cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_ThenT;
  cmlPEG_pnt gram_nE; cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt gram_nE]
  (cmlPEG_bindNT gram_nE); cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
  gram_nPattern; cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt gram_nE]
  (cmlPEG_bindNT gram_nE); cmlPEG_seql [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt
  gram_nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt gram_nPEs] (cmlPEG_bindNT
  gram_nE)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt
  (sum_INL gram_nDtypeDecls) nfn) i r eo errs k fk = pegexec_Looped
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nDtypeDecl) nfn) i r eo errs k fk
  = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nTypeName; cmlPEG_tokeq
  tokens_EqualsT; cmlPEG_peg_linfix (sum_INL gram_nDtypeCons) (cmlPEG_pnt
  gram_nDconstructor) (cmlPEG_tokeq tokens_BarT)] (cmlPEG_bindNT
  gram_nDtypeDecl)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nDtypeCons) nfn) i r eo errs k fk = pegexec_Looped
  /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nDecls) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt gram_nDecl;
  cmlPEG_pnt gram_nDecls] (cmlPEG_bindNT gram_nDecls); cmlPEG_seql
  [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt gram_nDecls] (cmlPEG_bindNT
  gram_nDecls); cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT gram_nDecls)]) i r
  eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nDecl) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt gram_nPattern;
  cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt gram_nE] (cmlPEG_bindNT
  gram_nDecl); cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt
  gram_nAndFDecls] (cmlPEG_bindNT gram_nDecl); cmlPEG_seql [cmlPEG_tokeq
  tokens_ExceptionT; cmlPEG_pnt gram_nDconstructor] (cmlPEG_bindNT
  gram_nDecl); cmlPEG_seql [cmlPEG_tokeq tokens_LocalT; cmlPEG_pnt
  gram_nDecls; cmlPEG_tokeq tokens_InT; cmlPEG_pnt gram_nDecls; cmlPEG_tokeq
  tokens_EndT] (cmlPEG_bindNT gram_nDecl); cmlPEG_seql [cmlPEG_pnt
  gram_nTypeDec] (cmlPEG_bindNT gram_nDecl); cmlPEG_seql [cmlPEG_pnt
  gram_nTypeAbbrevDec] (cmlPEG_bindNT gram_nDecl); cmlPEG_seql [cmlPEG_pnt
  gram_nStructure] (cmlPEG_bindNT gram_nDecl)]) i r eo errs (pegexec_appf1
  nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL gram_nDconstructor) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt
  gram_nUQConstructorName; cmlPEG_pnt gram_nTbaseList] (cmlPEG_bindNT
  gram_nDconstructor)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (sum_INL gram_nDType) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_seql [cmlPEG_pnt gram_nTbase; peg_rpt (cmlPEG_pnt
  gram_nTyOp) FLAT] (\(subs:((tokens_token,MMLnonT,locs)parsetree) list).
  (match subs with [] -> [] | (CONS h t1) -> [FOLDL
  (\(a:(tokens_token,MMLnonT,locs)parsetree)
  (b:(tokens_token,MMLnonT,locs)parsetree). cmlPEG_mkNd (sum_INL gram_nDType)
  [a; b]) (cmlPEG_mkNd (sum_INL gram_nDType) [h]) t1]))) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nConstructorName) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt gram_nUQConstructorName)
  (cmlPEG_bindNT gram_nConstructorName); peg_tok (\(t:tokens_token).
  OPTION_BIND (destLongidT t) (\((str:tokens_path),(s:mlstring)).
  OPTION_GUARD (~(s = implode []) /\ isAlpha (strsub s 0) /\ isUpper (strsub
  s 0))) = SOME one) (cmlPEG_bindNT gram_nConstructorName o cmlPEG_mktokLf)])
  i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nCompOps) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf
  (cmlPEG_choicel [cmlPEG_tokeq (tokens_SymbolT (implode ":=")); cmlPEG_tokeq
  (tokens_AlphaT (implode "o"))]) (cmlPEG_bindNT gram_nCompOps)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (sum_INL
  gram_nAndFDecls) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix
  (sum_INL gram_nAndFDecls) (cmlPEG_pnt gram_nFDecl) (cmlPEG_tokeq
  tokens_AndT)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (sum_INL gram_nAddOps) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_pegf (cmlPEG_tokSymP (validAddSym o explode)) (cmlPEG_bindNT
  gram_nAddOps)) i r eo errs (pegexec_appf1 nfn k) fk`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:582-586: ML code, not ported *)

(* [local] *)
let frange_image = prove
 (`FRANGE fm = IMAGE (FAPPLY fm) (FDOM fm)`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:594-597: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:599: the ML values that the definitions below
   antiquote *)

(* HOL4 cmlPEGScript.sml:601-613: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:615-618: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:620-629: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:631-642: the ML values that the definitions below
   antiquote *)

(* HOL4 cmlPEGScript.sml:644-647: ML code, not ported *)

let peg0_pegf = prove
 (`peg0 G (cmlPEG_pegf s f) = peg0 G s`,
  CHEAT_TAC);;
add_simp peg0_pegf;;

let peg0_seql = prove
 (`(peg0 G (cmlPEG_seql [] f) <=> T) /\
   (peg0 G (cmlPEG_seql (CONS h t) f) <=> peg0 G h /\ peg0 G (cmlPEG_seql
     t I))`,
  CHEAT_TAC);;
add_simp peg0_seql;;

let peg0_tokeq = prove
 (`peg0 G (cmlPEG_tokeq t) = F`,
  CHEAT_TAC);;
add_simp peg0_tokeq;;

let peg0_tokSymP = prove
 (`peg0 G (cmlPEG_tokSymP P) <=> F`,
  CHEAT_TAC);;
add_simp peg0_tokSymP;;

let peg0_choicel = prove
 (`(peg0 G (cmlPEG_choicel []) = F) /\
   (peg0 G (cmlPEG_choicel (CONS h t)) <=> peg0 G h \/ pegfail G h /\ peg0
     G (cmlPEG_choicel t))`,
  CHEAT_TAC);;
add_simp peg0_choicel;;

(* HOL4 cmlPEGScript.sml:681-695: a theorem that HOL4 states as the value of
   an ML expression: th *)

(* HOL4 cmlPEGScript.sml:697-717: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:719-732: a theorem that HOL4 states as the value of
   an ML expression: th *)

(* HOL4 cmlPEGScript.sml:734-757: the ML values that the definitions below
   antiquote *)

(* HOL4 cmlPEGScript.sml:759-760: HOL4 computes this statement *)
let cml_wfpeg_thm = prove
 (`wfpeg cmlPEG (cmlPEG_pnt gram_nNonETopLevelDecs) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nTopLevelDecs) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nOptionalSignatureAscription) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nAndFDecls) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nDconstructor) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nDecls) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nOptTypEqn) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nDtypeDecl) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nElist1) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEseq)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTypeList2) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nTypeList1) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nType) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nE) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEhandle) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nPEsfx) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPE)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nElogicOR) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nElogicAND) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEtyped) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nEbefore) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEcomp)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nErel) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nElistop) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEadd) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nEmult) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEapp) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nEbase) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nEliteral)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nOpID) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nCompOps) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nAddOps) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nFDecl) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nFQV) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nLetDecs) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nLetDec)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nMultOps) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nPEs) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPbaseList1) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nPatternList) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPattern)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPas) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nPcons) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPapp) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nPbase) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPtuple) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nRelOps) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nListOps)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nPType) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nDType) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTbaseList) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nPTbase) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTbase) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nTyOp) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTypeName)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTyVarList) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nConstructorName) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nStructName)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nUQConstructorName) /\ wfpeg cmlPEG
  (cmlPEG_pnt gram_nUQTyOp) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nDecl) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nStructure) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nSignatureValue) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nSpecLineList)
  /\ wfpeg cmlPEG (cmlPEG_pnt gram_nSpecLine) /\ wfpeg cmlPEG (cmlPEG_pnt
  gram_nTypeAbbrevDec) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nTypeDec) /\ wfpeg
  cmlPEG (cmlPEG_pnt gram_nTyvarN) /\ wfpeg cmlPEG (cmlPEG_pnt gram_nV)`,
  CHEAT_TAC);;

(*
set_diff (TypeBase.constructors_of ``:MMLnonT``)
         (topo_nts @ [``nTyVarList``, ``nTypeList``, ``nDtypeDecls``,
                      ``nDtypeCons``])
*)

(* [local] *)
let subexprs_pnt = prove
 (`subexprs (cmlPEG_pnt n) = {cmlPEG_pnt n}`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:774-783: HOL4 computes this statement *)
(* HOL4 cmlPEGScript.sml:774-783: a theorem whose statement the port cannot
   state yet: PEG_exprs *)

let PEG_wellformed = prove
 (`wfG cmlPEG`,
  CHEAT_TAC);;
add_simp PEG_wellformed;;

(* HOL4 cmlPEGScript.sml:797-799: HOL4 computes this statement *)
let parse_TopLevelDecs_total = prove
 (`!(i:(tokens_token#locs) list). ?(r:((tokens_token#locs)
  list,((tokens_token,MMLnonT,locs)parsetree) list,char list)pegresult).
  peg_exec cmlPEG (cmlPEG_pnt gram_nTopLevelDecs) i [] NONE [] pegexec_done
  pegexec_failed = pegexec_Result r`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:801-803: HOL4 computes this statement *)
let coreloop_TopLevelDecs_total = prove
 (`!(i:(tokens_token#locs) list). ?(r:((tokens_token#locs)
  list,((tokens_token,MMLnonT,locs)parsetree) list,char list)pegresult).
  coreloop cmlPEG (pegexec_EV (cmlPEG_pnt gram_nTopLevelDecs) i [] NONE []
  pegexec_done pegexec_failed) = SOME (pegexec_Result r)`,
  CHEAT_TAC);;

let owhile_TopLevelDecs_total =
  SIMP_RULE [coreloop_def] coreloop_TopLevelDecs_total;;

(* HOL4 cmlPEGScript.sml:808-816: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:818-820: a proof *)
(* HOL4 cmlPEGScript.sml:821-822: HOL4 computes this statement *)
let FDOM_cmlPEG_nts = prove
 (`sum_INL gram_nV IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTyvarN IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nFQV IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nEapp IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nElist1 IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nMultOps IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nAddOps IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nRelOps
  IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nListOps IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nCompOps IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nOpID IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nEliteral IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nEbase IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nEseq IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nEmult IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nEadd IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nElistop IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nErel
  IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nEcomp IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nEbefore IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nEtyped IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nElogicAND IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nElogicOR IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nEhandle IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nE IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nPEs IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nPE IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nPEsfx IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nAndFDecls IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nFDecl IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nPbaseList1 IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nType IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nDType IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nTbase IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nPTbase
  IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTypeList2 IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nTypeList1 IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nTbaseList IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTyOp IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nUQTyOp IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nPType IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTypeName
  IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTyVarList IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nTypeDec IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nDtypeDecl IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nDconstructor IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nUQConstructorName IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nConstructorName IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nPbase IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nPapp IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nPcons IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nPas IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nPattern IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nPatternList IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nPtuple IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nLetDec IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nLetDecs IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nDecl
  IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTypeAbbrevDec IN FDOM
  (peg_rules cmlPEG) /\ sum_INL gram_nDecls IN FDOM (peg_rules cmlPEG)
  /\ sum_INL gram_nOptTypEqn IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nSpecLine IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nSpecLineList IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nSignatureValue IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nOptionalSignatureAscription IN FDOM (peg_rules
  cmlPEG) /\ sum_INL gram_nStructName IN FDOM (peg_rules cmlPEG) /\ sum_INL
  gram_nStructure IN FDOM (peg_rules cmlPEG) /\ sum_INL gram_nTopLevelDecs IN
  FDOM (peg_rules cmlPEG) /\ sum_INL gram_nNonETopLevelDecs IN FDOM
  (peg_rules cmlPEG)`,
  CHEAT_TAC);;
add_simp FDOM_cmlPEG_nts;;

(* HOL4 cmlPEGScript.sml:824-840: a proof *)
(* HOL4 cmlPEGScript.sml:841-842: HOL4 computes this statement *)
let NTS_in_PEG_exprs = prove
 (`peg_nt (sum_INL gram_nV) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nTyvarN) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nFQV) I IN Gexprs
  cmlPEG /\ peg_nt (sum_INL gram_nEapp) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nElist1) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nMultOps) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nAddOps) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nRelOps) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nListOps)
  I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nCompOps) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nOpID) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nEliteral) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEbase) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEseq) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nEmult) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEadd) I
  IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nElistop) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nErel) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nEcomp) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEbefore) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEtyped) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nElogicAND) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nElogicOR) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nEhandle) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nE) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nPEs) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPE) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPEsfx) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nAndFDecls) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nFDecl) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPbaseList1) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nType) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nDType) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTbase) I
  IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPTbase) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nTypeList2) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nTypeList1) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTbaseList) I
  IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTyOp) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nUQTyOp) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nPType) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTypeName) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTyVarList) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nTypeDec) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nDtypeDecl) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nDconstructor)
  I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nUQConstructorName) I IN Gexprs
  cmlPEG /\ peg_nt (sum_INL gram_nConstructorName) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nPbase) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nPapp) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPcons) I IN Gexprs
  cmlPEG /\ peg_nt (sum_INL gram_nPas) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nPattern) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPatternList) I
  IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nPtuple) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nLetDec) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nLetDecs) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nDecl) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTypeAbbrevDec) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nDecls) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nOptTypEqn) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nSpecLine) I IN
  Gexprs cmlPEG /\ peg_nt (sum_INL gram_nSpecLineList) I IN Gexprs cmlPEG
  /\ peg_nt (sum_INL gram_nSignatureValue) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nOptionalSignatureAscription) I IN Gexprs cmlPEG /\ peg_nt
  (sum_INL gram_nStructName) I IN Gexprs cmlPEG /\ peg_nt (sum_INL
  gram_nStructure) I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nTopLevelDecs)
  I IN Gexprs cmlPEG /\ peg_nt (sum_INL gram_nNonETopLevelDecs) I IN Gexprs
  cmlPEG`,
  CHEAT_TAC);;
add_simp NTS_in_PEG_exprs;;

(* HOL4 cmlPEGScript.sml:844: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
