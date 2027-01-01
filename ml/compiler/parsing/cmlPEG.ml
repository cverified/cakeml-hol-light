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
         (cmlPEG_bindNT nUQConstructorName o cmlPEG_mktokLf)`;;

let peg_TypeDec_def = new_definition
  `peg_TypeDec =
     peg_seq (cmlPEG_tokeq tokens_DatatypeT)
         (cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nDtypeDecls)
           (cmlPEG_pnt nDtypeDecl)
                     (cmlPEG_tokeq tokens_AndT))
         (\l1 l2. cmlPEG_bindNT nTypeDec (APPEND l1 l2))`;;

(* expressions *)
let peg_V_def = new_definition
  `peg_V =
    cmlPEG_choicel [peg_tok (\t.
                   (OPTION_BIND) (destAlphaT t) (\s.
                      OPTION_GUARD (~(s IN {(implode "before"),(implode
                        "div"),(implode "mod"),(implode "o")}) /\ ~(s =
                        (implode "")) /\ ~(isUpper (strsub s 0)))) = SOME one)
                 (cmlPEG_bindNT nV o cmlPEG_mktokLf);
             cmlPEG_pegf (cmlPEG_tokSymP (gram_validPrefixSym o explode))
               (cmlPEG_bindNT nV)]`;;

let peg_longV_def = new_definition
  `peg_longV = peg_tok (\t. (OPTION_BIND) (destLongidT t) (\(str,s).
                         OPTION_GUARD (~(s = (implode "")) /\ (isAlpha
                           (strsub s 0) ==> ~(isUpper (strsub s 0))))) = SOME
                           one)
                   (cmlPEG_bindNT nFQV o cmlPEG_mktokLf)`;;

let peg_EbaseParenFn_def = new_definition
  `peg_EbaseParenFn l =
     match l with
       [lp; es; rp] -> [cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEbase) [lp;
         cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEseq) [es]; rp]]
     | [lp; e; sep; es; rp] ->
       (match tokenUtils_destLf sep with
          NONE -> []
        | SOME t ->
          (match tokenUtils_destTOK t with
             NONE -> []
           | SOME t ->
             if t = tokens_CommaT then
               [
                 cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEbase) [
                   cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEtuple) [lp;
                     cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nElist2) [e; sep;
                     es]; rp]]]
             else [
                 cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEbase) [lp;
                   cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num) nEseq) [e; sep; es];
                   rp]]))
     | _ -> []`;;

let peg_EbaseParen_def = new_definition
  `peg_EbaseParen =
     cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nE;
           cmlPEG_choicel [cmlPEG_tokeq tokens_RparT;
                    cmlPEG_seql [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt
                      nElist1; cmlPEG_tokeq tokens_RparT] I;
                    cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                      nEseq; cmlPEG_tokeq tokens_RparT] I]]
          peg_EbaseParenFn`;;

let peg_StructName_def = new_definition
  `peg_StructName =
     peg_tok (\t. (OPTION_BIND) (destAlphaT t) (\s.
                 OPTION_GUARD (~(s = (implode "")))) = SOME one)
         (cmlPEG_bindNT nStructName o cmlPEG_mktokLf)`;;

make_size "MMLnonT";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptPapply0_def,ptPapply0_ind = define_wf
  `MEASURE (\(x0,x1). parsetree_size1 locs_size MMLnonT_size (\x. 0) x1)`
  `ptPapply0 c x2 =
   match x2 with
     [] -> []
   // can't happen
   | [pb_pt] -> cmlPEG_bindNT nPapp [c; pb_pt]
   | CONS pb pbs -> ptPapply0 (cmlPEG_bindNT0 nPConApp [c; pb]) pbs`;;

let ptPapply_def = new_definition
  `ptPapply x1 =
   match x1 with
     [] -> []
   // can't happen
   | [_] -> []
   // can't happen
   | CONS c rest -> ptPapply0 (cmlPEG_bindNT0 nPConApp [c]) rest`;;


let cmlPEG_def = new_definition
  `cmlPEG = mk_peg (cmlPEG_pnt nTopLevelDecs) "Didn't expect an EOF"
  "Failed to see expected token"
  "Failed to see expected token; saw EOF instead" "Not combinator failed"
  (FEMPTY |++
              [((INL:MMLnonT->MMLnonT+num) nV,peg_V);
               ((INL:MMLnonT->MMLnonT+num) nTyvarN,cmlPEG_pegf (peg_tok
                 isTyvarT cmlPEG_mktokLf) (cmlPEG_bindNT nTyvarN));
               ((INL:MMLnonT->MMLnonT+num) nFQV,cmlPEG_choicel [cmlPEG_pegf
                 (cmlPEG_pnt nV) (cmlPEG_bindNT nFQV); peg_longV]);
               ((INL:MMLnonT->MMLnonT+num) nEapp,
                cmlPEG_seql [cmlPEG_pnt nEbase; peg_rpt (cmlPEG_pnt nEbase)
                  FLAT]
                     (\l.
                        match l with
                          [] -> []
                        | CONS h t -> [FOLDL (\a b. cmlPEG_mkNd
                          ((INL:MMLnonT->MMLnonT+num) nEapp) [a; b])
                              (cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num)
                                nEapp) [h]) t]));
               ((INL:MMLnonT->MMLnonT+num) nElist1,
                cmlPEG_seql [cmlPEG_pnt nE; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt nElist1] I)]
                     (cmlPEG_bindNT nElist1));
               ((INL:MMLnonT->MMLnonT+num) nMultOps,
                cmlPEG_pegf (
                  cmlPEG_choicel (CONS (cmlPEG_tokSymP (validMultSym o
                    explode))
                    (MAP cmlPEG_tokeq [tokens_StarT; tokens_AlphaT (implode
                      "mod"); tokens_AlphaT (implode "div")]))) (cmlPEG_bindNT
                      nMultOps));
               ((INL:MMLnonT->MMLnonT+num) nAddOps,cmlPEG_pegf
                 (cmlPEG_tokSymP (validAddSym o explode)) (cmlPEG_bindNT
                 nAddOps));
               ((INL:MMLnonT->MMLnonT+num) nRelOps,
                cmlPEG_pegf (cmlPEG_choicel [cmlPEG_tokeq tokens_EqualsT;
                  cmlPEG_tokSymP (validRelSym o explode)])
                     (cmlPEG_bindNT nRelOps));
               ((INL:MMLnonT->MMLnonT+num) nListOps,cmlPEG_pegf
                 (cmlPEG_tokSymP (validListSym o explode)) (cmlPEG_bindNT
                 nListOps));
               ((INL:MMLnonT->MMLnonT+num) nCompOps,cmlPEG_pegf
                 (cmlPEG_choicel [cmlPEG_tokeq (tokens_SymbolT (implode ":="));
                              cmlPEG_tokeq (tokens_AlphaT (implode "o"))])
                              (cmlPEG_bindNT nCompOps));
               ((INL:MMLnonT->MMLnonT+num) nOpID,
                cmlPEG_choicel [peg_tok (\t. (OPTION_BIND) (destLongidT t)
                  (\(str,s).
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT nOpID o cmlPEG_mktokLf);
                         peg_tok (\t. (OPTION_BIND) (destSymbolT t) (\s.
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT nOpID o cmlPEG_mktokLf);
                         peg_tok (\t. (OPTION_BIND) (destAlphaT t) (\s.
                              OPTION_GUARD (~(s = (implode "")))) = SOME
                                one) (cmlPEG_bindNT nOpID o cmlPEG_mktokLf);
                         cmlPEG_pegf (cmlPEG_tokeq tokens_StarT)
                           (cmlPEG_bindNT nOpID);
                         cmlPEG_pegf (cmlPEG_tokeq tokens_EqualsT)
                           (cmlPEG_bindNT nOpID)]);
               ((INL:MMLnonT->MMLnonT+num) nEliteral,
                cmlPEG_choicel [peg_tok tokenUtils_isInt (cmlPEG_bindNT
                  nEliteral o cmlPEG_mktokLf);
                         peg_tok tokenUtils_isString (cmlPEG_bindNT
                           nEliteral o cmlPEG_mktokLf);
                         peg_tok isCharT (cmlPEG_bindNT nEliteral o
                           cmlPEG_mktokLf);
                         peg_tok isWordT (cmlPEG_bindNT nEliteral o
                           cmlPEG_mktokLf);
                         peg_tok (IS_SOME o destFFIT) (cmlPEG_bindNT
                           nEliteral o cmlPEG_mktokLf)]);
               ((INL:MMLnonT->MMLnonT+num) nEbase,
                cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt nEliteral)
                  (cmlPEG_bindNT nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
                           cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT nEbase);
                         peg_EbaseParen;
                         cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT;
                           cmlPEG_try (cmlPEG_pnt nElist1); cmlPEG_tokeq
                           tokens_RbrackT]
                              (cmlPEG_bindNT nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LetT; cmlPEG_pnt
                           nLetDecs; cmlPEG_tokeq tokens_InT; cmlPEG_pnt nEseq;
                              cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT
                                nEbase);
                         cmlPEG_pegf (cmlPEG_pnt nFQV) (cmlPEG_bindNT
                           nEbase);
                         cmlPEG_pegf (cmlPEG_pnt nConstructorName)
                           (cmlPEG_bindNT nEbase);
                         cmlPEG_seql [cmlPEG_tokeq tokens_OpT; cmlPEG_pnt
                           nOpID] (cmlPEG_bindNT nEbase)]);
               ((INL:MMLnonT->MMLnonT+num) nEseq,
                cmlPEG_seql [cmlPEG_pnt nE; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt nEseq] I)]
                     (cmlPEG_bindNT nEseq));
               ((INL:MMLnonT->MMLnonT+num) nEmult,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nEmult)
                  (cmlPEG_pnt nEapp) (cmlPEG_pnt nMultOps));
               ((INL:MMLnonT->MMLnonT+num) nEadd,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) nEadd) (cmlPEG_pnt nEmult)
                 (cmlPEG_pnt nAddOps));
               ((INL:MMLnonT->MMLnonT+num) nElistop,
                cmlPEG_seql [cmlPEG_pnt nEadd; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_pnt nListOps; cmlPEG_pnt nElistop] I)]
                     (cmlPEG_bindNT nElistop));
               ((INL:MMLnonT->MMLnonT+num) nErel,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) nErel) (cmlPEG_pnt nElistop)
                 (cmlPEG_pnt nRelOps));
               ((INL:MMLnonT->MMLnonT+num) nEcomp,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) nEcomp) (cmlPEG_pnt nErel)
                              (cmlPEG_pnt nCompOps));
               ((INL:MMLnonT->MMLnonT+num) nEbefore,cmlPEG_peg_linfix
                 ((INL:MMLnonT->MMLnonT+num) nEbefore) (cmlPEG_pnt nEcomp)
                              (cmlPEG_tokeq (tokens_AlphaT (implode
                                "before"))));
               ((INL:MMLnonT->MMLnonT+num) nEtyped,cmlPEG_seql [cmlPEG_pnt
                 nEbefore;
                              cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
                                tokens_ColonT; cmlPEG_pnt nType] I)]
                              (cmlPEG_bindNT nEtyped));
               ((INL:MMLnonT->MMLnonT+num) nElogicAND,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nElogicAND)
                  (cmlPEG_pnt nEtyped)
                           (cmlPEG_tokeq tokens_AndalsoT));
               ((INL:MMLnonT->MMLnonT+num) nElogicOR,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nElogicOR)
                  (cmlPEG_pnt nElogicAND)
                           (cmlPEG_tokeq tokens_OrelseT));
               ((INL:MMLnonT->MMLnonT+num) nEhandle,
                cmlPEG_seql [cmlPEG_pnt nElogicOR;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_HandleT;
                        cmlPEG_pnt nPEs] I)]
                     (cmlPEG_bindNT nEhandle));
               ((INL:MMLnonT->MMLnonT+num) nE,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT;
                  cmlPEG_pnt nE] (cmlPEG_bindNT nE);
                         cmlPEG_pegf (cmlPEG_pnt nEhandle) (cmlPEG_bindNT
                           nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_IfT; cmlPEG_pnt
                           nE; cmlPEG_tokeq tokens_ThenT; cmlPEG_pnt nE;
                              cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt nE]
                              (cmlPEG_bindNT nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
                           nPattern; cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt
                           nE]
                              (cmlPEG_bindNT nE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt
                           nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt nPEs]
                              (cmlPEG_bindNT nE)]);
               ((INL:MMLnonT->MMLnonT+num) nPEs,
                cmlPEG_seql [cmlPEG_pnt nPattern; cmlPEG_tokeq
                  tokens_DarrowT; cmlPEG_pnt nPE] (cmlPEG_bindNT nPEs));
               ((INL:MMLnonT->MMLnonT+num) nPE,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_IfT;
                  cmlPEG_pnt nE; cmlPEG_tokeq tokens_ThenT; cmlPEG_pnt nE;
                              cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt nPE]
                              (cmlPEG_bindNT nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt
                           nE; cmlPEG_tokeq tokens_OfT; cmlPEG_pnt nPEs]
                              (cmlPEG_bindNT nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt
                           nPattern; cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt
                           nE]
                              (cmlPEG_bindNT nPE);
                         cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT; cmlPEG_pnt
                           nPE] (cmlPEG_bindNT nPE);
                         cmlPEG_seql [cmlPEG_pnt nElogicOR; cmlPEG_pnt
                           nPEsfx] (cmlPEG_bindNT nPE)]);
               ((INL:MMLnonT->MMLnonT+num) nPEsfx,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_HandleT;
                  cmlPEG_pnt nPEs] (cmlPEG_bindNT nPEsfx);
                         cmlPEG_seql [cmlPEG_tokeq tokens_BarT; cmlPEG_pnt
                           nPEs] (cmlPEG_bindNT nPEsfx);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           nPEsfx)]);
               ((INL:MMLnonT->MMLnonT+num) nAndFDecls,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nAndFDecls)
                  (cmlPEG_pnt nFDecl) (cmlPEG_tokeq tokens_AndT));
               ((INL:MMLnonT->MMLnonT+num) nFDecl,
                cmlPEG_seql [cmlPEG_pnt nV; cmlPEG_pnt nPbaseList1;
                  cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt nE]
                     (cmlPEG_bindNT nFDecl));
               ((INL:MMLnonT->MMLnonT+num) nPbaseList1,
                cmlPEG_seql [cmlPEG_pnt nPbase; cmlPEG_try (cmlPEG_pnt
                  nPbaseList1)]
                     (cmlPEG_bindNT nPbaseList1));
               ((INL:MMLnonT->MMLnonT+num) nType,
                cmlPEG_seql [cmlPEG_pnt nPType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_ArrowT; cmlPEG_pnt nType] I)]
                     (cmlPEG_bindNT nType));
               ((INL:MMLnonT->MMLnonT+num) nDType,
                cmlPEG_seql [cmlPEG_pnt nTbase; peg_rpt (cmlPEG_pnt nTyOp)
                  FLAT]
                     (\subs.
                        match subs with
                            [] -> []
                          | CONS h t -> [FOLDL (\a b. cmlPEG_mkNd
                            ((INL:MMLnonT->MMLnonT+num) nDType) [a; b])
                              (cmlPEG_mkNd ((INL:MMLnonT->MMLnonT+num)
                                nDType) [h]) t]));
               ((INL:MMLnonT->MMLnonT+num) nTbase,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nType;
                    cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT nTbase);
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                    nTypeList2; cmlPEG_tokeq tokens_RparT; cmlPEG_pnt nTyOp]
                       (cmlPEG_bindNT nTbase);
                  peg_tok isTyvarT (cmlPEG_bindNT nTbase o cmlPEG_mktokLf);
                  cmlPEG_pegf (cmlPEG_pnt nTyOp) (cmlPEG_bindNT nTbase)]);
               ((INL:MMLnonT->MMLnonT+num) nPTbase,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nType;
                    cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT nPTbase);
                  peg_tok isTyvarT (cmlPEG_bindNT nPTbase o cmlPEG_mktokLf);
                  cmlPEG_pegf (cmlPEG_pnt nTyOp) (cmlPEG_bindNT nPTbase)]);
               ((INL:MMLnonT->MMLnonT+num) nTypeList2,
                cmlPEG_seql [cmlPEG_pnt nType; cmlPEG_tokeq tokens_CommaT;
                  cmlPEG_pnt nTypeList1]
                     (cmlPEG_bindNT nTypeList2));
               ((INL:MMLnonT->MMLnonT+num) nTypeList1,
                cmlPEG_seql [cmlPEG_pnt nType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt nTypeList1] I)]
                     (cmlPEG_bindNT nTypeList1));
               ((INL:MMLnonT->MMLnonT+num) nTbaseList,
                cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_pnt nPTbase;
                  cmlPEG_pnt nTbaseList] I))
                     (cmlPEG_bindNT nTbaseList));
               ((INL:MMLnonT->MMLnonT+num) nTyOp,
                cmlPEG_pegf (cmlPEG_choicel [cmlPEG_pnt nUQTyOp; peg_tok
                  isLongidT cmlPEG_mktokLf])
                     (cmlPEG_bindNT nTyOp));
               ((INL:MMLnonT->MMLnonT+num) nUQTyOp,
                cmlPEG_pegf (peg_tok isAlphaSym cmlPEG_mktokLf)
                  (cmlPEG_bindNT nUQTyOp));
               ((INL:MMLnonT->MMLnonT+num) nPType,
                cmlPEG_seql [cmlPEG_pnt nDType; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_StarT; cmlPEG_pnt nPType] I)]
                     (cmlPEG_bindNT nPType));
               ((INL:MMLnonT->MMLnonT+num) nTypeName,
                cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt nUQTyOp)
                  (cmlPEG_bindNT nTypeName);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                           nTyVarList;
                              cmlPEG_tokeq tokens_RparT; cmlPEG_pnt nUQTyOp]
                                (cmlPEG_bindNT nTypeName);
                         cmlPEG_seql [peg_tok isTyvarT cmlPEG_mktokLf;
                           cmlPEG_pnt nUQTyOp]
                              (cmlPEG_bindNT nTypeName)]);
               ((INL:MMLnonT->MMLnonT+num) nTyVarList,
                cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num) nTyVarList)
                  (cmlPEG_pnt nTyvarN) (cmlPEG_tokeq tokens_CommaT));
               ((INL:MMLnonT->MMLnonT+num) nTypeDec,peg_TypeDec);
               ((INL:MMLnonT->MMLnonT+num) nDtypeDecl,
                cmlPEG_seql [cmlPEG_pnt nTypeName;
                      cmlPEG_tokeq tokens_EqualsT;
                      cmlPEG_peg_linfix ((INL:MMLnonT->MMLnonT+num)
                        nDtypeCons) (cmlPEG_pnt nDconstructor) (cmlPEG_tokeq
                        tokens_BarT)]
                     (cmlPEG_bindNT nDtypeDecl));
               ((INL:MMLnonT->MMLnonT+num) nDconstructor,
                cmlPEG_seql [cmlPEG_pnt nUQConstructorName; cmlPEG_pnt
                  nTbaseList]
                     (cmlPEG_bindNT nDconstructor));
               ((INL:MMLnonT->MMLnonT+num)
                 nUQConstructorName,peg_UQConstructorName);
               ((INL:MMLnonT->MMLnonT+num) nConstructorName,
                cmlPEG_choicel [
                  cmlPEG_pegf (cmlPEG_pnt nUQConstructorName) (cmlPEG_bindNT
                    nConstructorName);
                  peg_tok (\t. (OPTION_BIND) (destLongidT t) (\(str,s).
                             OPTION_GUARD (~(s = (implode "")) /\
                              isAlpha (strsub s 0) /\
                              isUpper (strsub s 0))) = SOME one)
                      (cmlPEG_bindNT nConstructorName o cmlPEG_mktokLf)]);
               ((INL:MMLnonT->MMLnonT+num) nPbase,
                cmlPEG_pegf
                  (cmlPEG_choicel [cmlPEG_pnt nV; cmlPEG_pnt
                    nConstructorName; peg_tok tokenUtils_isInt cmlPEG_mktokLf;
                            peg_tok tokenUtils_isString cmlPEG_mktokLf;
                              peg_tok isCharT cmlPEG_mktokLf;
                            cmlPEG_pnt nPtuple; cmlPEG_tokeq
                              tokens_UnderbarT;
                            cmlPEG_seql [cmlPEG_tokeq tokens_LbrackT;
                              cmlPEG_try (cmlPEG_pnt nPatternList);
                              cmlPEG_tokeq tokens_RbrackT] I;
                            cmlPEG_seql [cmlPEG_tokeq tokens_OpT; cmlPEG_pnt
                              nOpID] I])
                  (cmlPEG_bindNT nPbase));
               ((INL:MMLnonT->MMLnonT+num) nPapp,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nConstructorName;
                  peg_rpt (cmlPEG_pnt nPbase) FLAT]
                          (\pts. if LENGTH pts = 1 then
                              cmlPEG_bindNT nPapp (cmlPEG_bindNT nPbase pts)
                              else match pts with
                              [] -> []
                              | [
                              // can't happen
                              c] -> []
                              |
                              // can't happen
                              _ -> ptPapply pts);
                         cmlPEG_pegf (cmlPEG_pnt nPbase) (cmlPEG_bindNT
                           nPapp)]);
               ((INL:MMLnonT->MMLnonT+num) nPcons,
                cmlPEG_seql [cmlPEG_pnt nPapp;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq (tokens_SymbolT
                        (implode "::")); cmlPEG_pnt nPcons] I)]
                     (cmlPEG_bindNT nPcons));
               ((INL:MMLnonT->MMLnonT+num) nPas,
                cmlPEG_seql [cmlPEG_try (cmlPEG_seql [cmlPEG_pnt nV;
                  cmlPEG_tokeq tokens_AsT] I);
                      cmlPEG_pnt nPcons]
                     (cmlPEG_bindNT nPas));
               ((INL:MMLnonT->MMLnonT+num) nPattern,
                cmlPEG_seql [cmlPEG_pnt nPas; cmlPEG_try (cmlPEG_seql
                  [cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt nType] I)]
                     (cmlPEG_bindNT nPattern));
               ((INL:MMLnonT->MMLnonT+num) nPatternList,
                cmlPEG_seql [cmlPEG_pnt nPattern;
                      cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_CommaT;
                        cmlPEG_pnt nPatternList] I)]
                     (cmlPEG_bindNT nPatternList));
               ((INL:MMLnonT->MMLnonT+num) nPtuple,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_LparT;
                  cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT nPtuple);
                         cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt
                           nPatternList; cmlPEG_tokeq tokens_RparT]
                              (cmlPEG_bindNT nPtuple)]);
               ((INL:MMLnonT->MMLnonT+num) nLetDec,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT;
                  cmlPEG_pnt nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
                  nE]
                              (cmlPEG_bindNT nLetDec);
                         cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt
                           nAndFDecls] (cmlPEG_bindNT nLetDec)]);
               ((INL:MMLnonT->MMLnonT+num) nLetDecs,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nLetDec; cmlPEG_pnt
                  nLetDecs] (cmlPEG_bindNT nLetDecs);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt nLetDecs] (cmlPEG_bindNT nLetDecs);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           nLetDecs)]);
               ((INL:MMLnonT->MMLnonT+num) nDecl,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt
                    nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt nE]
                       (cmlPEG_bindNT nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt
                    nAndFDecls] (cmlPEG_bindNT nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_ExceptionT; cmlPEG_pnt
                    nDconstructor] (cmlPEG_bindNT nDecl);
                  cmlPEG_seql [cmlPEG_tokeq tokens_LocalT; cmlPEG_pnt
                    nDecls; cmlPEG_tokeq tokens_InT; cmlPEG_pnt nDecls;
                        cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT nDecl);
                  cmlPEG_seql [cmlPEG_pnt nTypeDec] (cmlPEG_bindNT nDecl);
                  cmlPEG_seql [cmlPEG_pnt nTypeAbbrevDec] (cmlPEG_bindNT
                    nDecl);
                  cmlPEG_seql [cmlPEG_pnt nStructure] (cmlPEG_bindNT
                    nDecl)]);
               ((INL:MMLnonT->MMLnonT+num) nTypeAbbrevDec,
                cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt
                  nTypeName; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt nType]
                     (cmlPEG_bindNT nTypeAbbrevDec));
               ((INL:MMLnonT->MMLnonT+num) nDecls,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nDecl; cmlPEG_pnt
                  nDecls] (cmlPEG_bindNT nDecls);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt nDecls] (cmlPEG_bindNT nDecls);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           nDecls)]);
               ((INL:MMLnonT->MMLnonT+num) nOptTypEqn,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_EqualsT;
                  cmlPEG_pnt nType] (cmlPEG_bindNT nOptTypEqn);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           nOptTypEqn)]);
               ((INL:MMLnonT->MMLnonT+num) nSpecLine,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT;
                  cmlPEG_pnt nV; cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt nType]
                              (cmlPEG_bindNT nSpecLine);
                         cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt
                           nTypeName; cmlPEG_pnt nOptTypEqn]
                              (cmlPEG_bindNT nSpecLine);
                         cmlPEG_seql [cmlPEG_tokeq tokens_ExceptionT;
                           cmlPEG_pnt nDconstructor] (cmlPEG_bindNT nSpecLine);
                         cmlPEG_pegf (cmlPEG_pnt nTypeDec) (cmlPEG_bindNT
                           nSpecLine)]);
               ((INL:MMLnonT->MMLnonT+num) nSpecLineList,
                cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nSpecLine;
                  cmlPEG_pnt nSpecLineList]
                              (cmlPEG_bindNT nSpecLineList);
                         cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
                           cmlPEG_pnt nSpecLineList]
                              (cmlPEG_bindNT nSpecLineList);
                         cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                           nSpecLineList)]);
               ((INL:MMLnonT->MMLnonT+num) nSignatureValue,
                cmlPEG_seql [cmlPEG_tokeq tokens_SigT; cmlPEG_pnt
                  nSpecLineList; cmlPEG_tokeq tokens_EndT]
                     (cmlPEG_bindNT nSignatureValue));
               ((INL:MMLnonT->MMLnonT+num) nOptionalSignatureAscription,
                cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
                  tokens_SealT; cmlPEG_pnt nSignatureValue] I))
                     (cmlPEG_bindNT nOptionalSignatureAscription));
               ((INL:MMLnonT->MMLnonT+num) nStructName,peg_StructName);
               ((INL:MMLnonT->MMLnonT+num) nStructure,
                cmlPEG_seql [cmlPEG_tokeq tokens_StructureT; cmlPEG_pnt
                  nStructName; cmlPEG_pnt nOptionalSignatureAscription;
                      cmlPEG_tokeq tokens_EqualsT; cmlPEG_tokeq
                        tokens_StructT; cmlPEG_pnt nDecls; cmlPEG_tokeq
                        tokens_EndT]
                     (cmlPEG_bindNT nStructure));
               ((INL:MMLnonT->MMLnonT+num) nTopLevelDecs,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_pnt nE; cmlPEG_tokeq
                    tokens_SemicolonT; cmlPEG_pnt nTopLevelDecs]
                       (cmlPEG_bindNT nTopLevelDecs);
                  cmlPEG_seql [cmlPEG_pnt nDecl; cmlPEG_pnt
                    nNonETopLevelDecs]
                       (cmlPEG_bindNT nTopLevelDecs);
                  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                    nTopLevelDecs]
                       (cmlPEG_bindNT nTopLevelDecs);
                  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                    nTopLevelDecs)]);
               ((INL:MMLnonT->MMLnonT+num) nNonETopLevelDecs,
                cmlPEG_choicel [
                  cmlPEG_seql [cmlPEG_pnt nDecl; cmlPEG_pnt
                    nNonETopLevelDecs]
                       (cmlPEG_bindNT nNonETopLevelDecs);
                  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
                    nTopLevelDecs]
                       (cmlPEG_bindNT nNonETopLevelDecs);
                  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT
                    nNonETopLevelDecs)])])`;;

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
 (`FDOM (peg_rules cmlPEG) = INL nNonETopLevelDecs INSERT INL nTopLevelDecs
  INSERT INL nStructure INSERT INL nStructName INSERT INL
  nOptionalSignatureAscription INSERT INL nSignatureValue INSERT INL
  nSpecLineList INSERT INL nSpecLine INSERT INL nOptTypEqn INSERT INL nDecls
  INSERT INL nTypeAbbrevDec INSERT INL nDecl INSERT INL nLetDecs INSERT INL
  nLetDec INSERT INL nPtuple INSERT INL nPatternList INSERT INL nPattern
  INSERT INL nPas INSERT INL nPcons INSERT INL nPapp INSERT INL nPbase INSERT
  INL nConstructorName INSERT INL nUQConstructorName INSERT INL nDconstructor
  INSERT INL nDtypeDecl INSERT INL nTypeDec INSERT INL nTyVarList INSERT INL
  nTypeName INSERT INL nPType INSERT INL nUQTyOp INSERT INL nTyOp INSERT INL
  nTbaseList INSERT INL nTypeList1 INSERT INL nTypeList2 INSERT INL nPTbase
  INSERT INL nTbase INSERT INL nDType INSERT INL nType INSERT INL nPbaseList1
  INSERT INL nFDecl INSERT INL nAndFDecls INSERT INL nPEsfx INSERT INL nPE
  INSERT INL nPEs INSERT INL nE INSERT INL nEhandle INSERT INL nElogicOR
  INSERT INL nElogicAND INSERT INL nEtyped INSERT INL nEbefore INSERT INL
  nEcomp INSERT INL nErel INSERT INL nElistop INSERT INL nEadd INSERT INL
  nEmult INSERT INL nEseq INSERT INL nEbase INSERT INL nEliteral INSERT INL
  nOpID INSERT INL nCompOps INSERT INL nListOps INSERT INL nRelOps INSERT INL
  nAddOps INSERT INL nMultOps INSERT INL nElist1 INSERT INL nEapp INSERT INL
  nFQV INSERT INL nTyvarN INSERT INL nV INSERT EMPTY`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:568-571: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:573: the ML values that the definitions below
   antiquote *)

(* HOL4 cmlPEGScript.sml:575-580: HOL4 computes this statement *)
(* [compute] *)
let cmlPEG_exec_thm = prove
 (`peg_exec cmlPEG (peg_nt (INL nV)
  (nfn:((tokens_token,MMLnonT,locs)parsetree)
  list->((tokens_token,MMLnonT,locs)parsetree) list)) (i:(tokens_token#locs)
  list) (r:((((tokens_token,MMLnonT,locs)parsetree) list) option) list)
  (eo:(locs#char list) option) (errs:(locs#char list) list)
  (k:(tokens_token,MMLnonT,((tokens_token,MMLnonT,locs)parsetree) list,char
  list)kont) (fk:(tokens_token,MMLnonT,((tokens_token,MMLnonT,locs)parsetree)
  list,char list)kont) = peg_exec cmlPEG peg_V i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (INL nUQTyOp) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_pegf (peg_tok isAlphaSym cmlPEG_mktokLf)
  (cmlPEG_bindNT nUQTyOp)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nUQConstructorName) nfn) i r eo errs k fk = peg_exec
  cmlPEG peg_UQConstructorName i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nTyvarN) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_pegf (peg_tok isTyvarT cmlPEG_mktokLf) (cmlPEG_bindNT
  nTyvarN)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt
  (INL nTypeName) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_pegf (cmlPEG_pnt nUQTyOp) (cmlPEG_bindNT nTypeName); cmlPEG_seql
  [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nTyVarList; cmlPEG_tokeq
  tokens_RparT; cmlPEG_pnt nUQTyOp] (cmlPEG_bindNT nTypeName); cmlPEG_seql
  [peg_tok isTyvarT cmlPEG_mktokLf; cmlPEG_pnt nUQTyOp] (cmlPEG_bindNT
  nTypeName)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (INL nTypeList2) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt nType; cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt
  nTypeList1] (cmlPEG_bindNT nTypeList2)) i r eo errs (pegexec_appf1 nfn k)
  fk /\ peg_exec cmlPEG (peg_nt (INL nTypeList1) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nType; cmlPEG_try (cmlPEG_seql
  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt nTypeList1] I)] (cmlPEG_bindNT
  nTypeList1)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (INL nTypeDec) nfn) i r eo errs k fk = peg_exec cmlPEG peg_TypeDec
  i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL
  nTypeAbbrevDec) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt nTypeName; cmlPEG_tokeq
  tokens_EqualsT; cmlPEG_pnt nType] (cmlPEG_bindNT nTypeAbbrevDec)) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nType) nfn) i
  r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nPType;
  cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_ArrowT; cmlPEG_pnt nType] I)]
  (cmlPEG_bindNT nType)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nTyVarList) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_peg_linfix (INL nTyVarList) (cmlPEG_pnt nTyvarN) (cmlPEG_tokeq
  tokens_CommaT)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (INL nTyOp) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf
  (cmlPEG_choicel [cmlPEG_pnt nUQTyOp; peg_tok isLongidT cmlPEG_mktokLf])
  (cmlPEG_bindNT nTyOp)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nTopLevelDecs) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nE; cmlPEG_tokeq
  tokens_SemicolonT; cmlPEG_pnt nTopLevelDecs] (cmlPEG_bindNT nTopLevelDecs);
  cmlPEG_seql [cmlPEG_pnt nDecl; cmlPEG_pnt nNonETopLevelDecs] (cmlPEG_bindNT
  nTopLevelDecs); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
  nTopLevelDecs] (cmlPEG_bindNT nTopLevelDecs); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT nTopLevelDecs)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nTbaseList) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_pnt nPTbase;
  cmlPEG_pnt nTbaseList] I)) (cmlPEG_bindNT nTbaseList)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nTbase) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_LparT; cmlPEG_pnt nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
  nTbase); cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nTypeList2;
  cmlPEG_tokeq tokens_RparT; cmlPEG_pnt nTyOp] (cmlPEG_bindNT nTbase);
  peg_tok isTyvarT (cmlPEG_bindNT nTbase o cmlPEG_mktokLf); cmlPEG_pegf
  (cmlPEG_pnt nTyOp) (cmlPEG_bindNT nTbase)]) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (INL nStructure) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_tokeq tokens_StructureT; cmlPEG_pnt
  nStructName; cmlPEG_pnt nOptionalSignatureAscription; cmlPEG_tokeq
  tokens_EqualsT; cmlPEG_tokeq tokens_StructT; cmlPEG_pnt nDecls;
  cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT nStructure)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nStructName) nfn)
  i r eo errs k fk = peg_exec cmlPEG peg_StructName i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nSpecLineList)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql
  [cmlPEG_pnt nSpecLine; cmlPEG_pnt nSpecLineList] (cmlPEG_bindNT
  nSpecLineList); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt
  nSpecLineList] (cmlPEG_bindNT nSpecLineList); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT nSpecLineList)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nSpecLine) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt
  nV; cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt nType] (cmlPEG_bindNT
  nSpecLine); cmlPEG_seql [cmlPEG_tokeq tokens_TypeT; cmlPEG_pnt nTypeName;
  cmlPEG_pnt nOptTypEqn] (cmlPEG_bindNT nSpecLine); cmlPEG_seql [cmlPEG_tokeq
  tokens_ExceptionT; cmlPEG_pnt nDconstructor] (cmlPEG_bindNT nSpecLine);
  cmlPEG_pegf (cmlPEG_pnt nTypeDec) (cmlPEG_bindNT nSpecLine)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nSignatureValue)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_tokeq
  tokens_SigT; cmlPEG_pnt nSpecLineList; cmlPEG_tokeq tokens_EndT]
  (cmlPEG_bindNT nSignatureValue)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nRelOps) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_pegf (cmlPEG_choicel [cmlPEG_tokeq tokens_EqualsT;
  cmlPEG_tokSymP (validRelSym o explode)]) (cmlPEG_bindNT nRelOps)) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPtuple) nfn)
  i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql
  [cmlPEG_tokeq tokens_LparT; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
  nPtuple); cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_pnt nPatternList;
  cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT nPtuple)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPcons) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nPapp; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq (tokens_SymbolT (implode "::")); cmlPEG_pnt
  nPcons] I)] (cmlPEG_bindNT nPcons)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nPbaseList1) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nPbase; cmlPEG_try (cmlPEG_pnt
  nPbaseList1)] (cmlPEG_bindNT nPbaseList1)) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (INL nPbase) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_choicel [cmlPEG_pnt nV; cmlPEG_pnt
  nConstructorName; peg_tok tokenUtils_isInt cmlPEG_mktokLf; peg_tok
  tokenUtils_isString cmlPEG_mktokLf; peg_tok isCharT cmlPEG_mktokLf;
  cmlPEG_pnt nPtuple; cmlPEG_tokeq tokens_UnderbarT; cmlPEG_seql
  [cmlPEG_tokeq tokens_LbrackT; cmlPEG_try (cmlPEG_pnt nPatternList);
  cmlPEG_tokeq tokens_RbrackT] I; cmlPEG_seql [cmlPEG_tokeq tokens_OpT;
  cmlPEG_pnt nOpID] I]) (cmlPEG_bindNT nPbase)) i r eo errs (pegexec_appf1
  nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPatternList) nfn) i r eo errs k
  fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nPattern; cmlPEG_try
  (cmlPEG_seql [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt nPatternList] I)]
  (cmlPEG_bindNT nPatternList)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nPattern) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_seql [cmlPEG_pnt nPas; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_ColonT; cmlPEG_pnt nType] I)] (cmlPEG_bindNT nPattern)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPas) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_try (cmlPEG_seql
  [cmlPEG_pnt nV; cmlPEG_tokeq tokens_AsT] I); cmlPEG_pnt nPcons]
  (cmlPEG_bindNT nPas)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nPapp) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nConstructorName; peg_rpt
  (cmlPEG_pnt nPbase) FLAT] (\(pts:((tokens_token,MMLnonT,locs)parsetree)
  list). (if LENGTH pts = 1 then cmlPEG_bindNT nPapp (cmlPEG_bindNT nPbase
  pts) else (match pts with [] -> [] | (CONS c v3) -> (match v3 with [] -> []
  | (CONS v6 v7) -> ptPapply pts)))); cmlPEG_pegf (cmlPEG_pnt nPbase)
  (cmlPEG_bindNT nPapp)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nPType) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt nDType; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_StarT; cmlPEG_pnt nPType] I)] (cmlPEG_bindNT nPType)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPTbase) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_LparT; cmlPEG_pnt nType; cmlPEG_tokeq tokens_RparT] (cmlPEG_bindNT
  nPTbase); peg_tok isTyvarT (cmlPEG_bindNT nPTbase o cmlPEG_mktokLf);
  cmlPEG_pegf (cmlPEG_pnt nTyOp) (cmlPEG_bindNT nPTbase)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPEsfx) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_HandleT; cmlPEG_pnt nPEs] (cmlPEG_bindNT nPEsfx); cmlPEG_seql
  [cmlPEG_tokeq tokens_BarT; cmlPEG_pnt nPEs] (cmlPEG_bindNT nPEsfx);
  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT nPEsfx)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPEs) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nPattern; cmlPEG_tokeq
  tokens_DarrowT; cmlPEG_pnt nPE] (cmlPEG_bindNT nPEs)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nPE) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_IfT; cmlPEG_pnt nE; cmlPEG_tokeq tokens_ThenT; cmlPEG_pnt nE;
  cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt nPE] (cmlPEG_bindNT nPE); cmlPEG_seql
  [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt nE; cmlPEG_tokeq tokens_OfT;
  cmlPEG_pnt nPEs] (cmlPEG_bindNT nPE); cmlPEG_seql [cmlPEG_tokeq tokens_FnT;
  cmlPEG_pnt nPattern; cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt nE]
  (cmlPEG_bindNT nPE); cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT; cmlPEG_pnt
  nPE] (cmlPEG_bindNT nPE); cmlPEG_seql [cmlPEG_pnt nElogicOR; cmlPEG_pnt
  nPEsfx] (cmlPEG_bindNT nPE)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nPConApp) nfn) i r eo errs k fk =
  pegexec_Looped /\ peg_exec cmlPEG (peg_nt (INL
  nOptionalSignatureAscription) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_pegf (cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_SealT;
  cmlPEG_pnt nSignatureValue] I)) (cmlPEG_bindNT
  nOptionalSignatureAscription)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nOptTypEqn) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_EqualsT;
  cmlPEG_pnt nType] (cmlPEG_bindNT nOptTypEqn); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT nOptTypEqn)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nOpID) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_choicel [peg_tok (\(t:tokens_token). OPTION_BIND
  (destLongidT t) (\((str:tokens_path),(s:mlstring)). OPTION_GUARD (~(s =
  implode []))) = SOME one) (cmlPEG_bindNT nOpID o cmlPEG_mktokLf); peg_tok
  (\(t:tokens_token). OPTION_BIND (destSymbolT t) (\(s:mlstring).
  OPTION_GUARD (~(s = implode []))) = SOME one) (cmlPEG_bindNT nOpID o
  cmlPEG_mktokLf); peg_tok (\(t:tokens_token). OPTION_BIND (destAlphaT t)
  (\(s:mlstring). OPTION_GUARD (~(s = implode []))) = SOME one)
  (cmlPEG_bindNT nOpID o cmlPEG_mktokLf); cmlPEG_pegf (cmlPEG_tokeq
  tokens_StarT) (cmlPEG_bindNT nOpID); cmlPEG_pegf (cmlPEG_tokeq
  tokens_EqualsT) (cmlPEG_bindNT nOpID)]) i r eo errs (pegexec_appf1 nfn k)
  fk /\ peg_exec cmlPEG (peg_nt (INL nNonETopLevelDecs) nfn) i r eo errs k fk
  = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nDecl;
  cmlPEG_pnt nNonETopLevelDecs] (cmlPEG_bindNT nNonETopLevelDecs);
  cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT; cmlPEG_pnt nTopLevelDecs]
  (cmlPEG_bindNT nNonETopLevelDecs); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT nNonETopLevelDecs)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nMultOps) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_pegf (cmlPEG_choicel (CONS (cmlPEG_tokSymP (validMultSym o
  explode)) (MAP cmlPEG_tokeq [tokens_StarT; tokens_AlphaT (implode "mod");
  tokens_AlphaT (implode "div")]))) (cmlPEG_bindNT nMultOps)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nListOps) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_tokSymP (validListSym o
  explode)) (cmlPEG_bindNT nListOps)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nLetDecs) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nLetDec; cmlPEG_pnt
  nLetDecs] (cmlPEG_bindNT nLetDecs); cmlPEG_seql [cmlPEG_tokeq
  tokens_SemicolonT; cmlPEG_pnt nLetDecs] (cmlPEG_bindNT nLetDecs);
  cmlPEG_pegf (peg_empty []) (cmlPEG_bindNT nLetDecs)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nLetDec) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq
  tokens_ValT; cmlPEG_pnt nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt
  nE] (cmlPEG_bindNT nLetDec); cmlPEG_seql [cmlPEG_tokeq tokens_FunT;
  cmlPEG_pnt nAndFDecls] (cmlPEG_bindNT nLetDec)]) i r eo errs (pegexec_appf1
  nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nFQV) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt nV) (cmlPEG_bindNT
  nFQV); peg_longV]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (INL nFDecl) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt nV; cmlPEG_pnt nPbaseList1; cmlPEG_tokeq tokens_EqualsT;
  cmlPEG_pnt nE] (cmlPEG_bindNT nFDecl)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nEtyped) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_seql [cmlPEG_pnt nEbefore; cmlPEG_try (cmlPEG_seql
  [cmlPEG_tokeq tokens_ColonT; cmlPEG_pnt nType] I)] (cmlPEG_bindNT nEtyped))
  i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL
  nEtuple) nfn) i r eo errs k fk = pegexec_Looped /\ peg_exec cmlPEG (peg_nt
  (INL nEseq) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt nE; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
  cmlPEG_pnt nEseq] I)] (cmlPEG_bindNT nEseq)) i r eo errs (pegexec_appf1 nfn
  k) fk /\ peg_exec cmlPEG (peg_nt (INL nErel) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_peg_linfix (INL nErel) (cmlPEG_pnt nElistop)
  (cmlPEG_pnt nRelOps)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nEmult) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_peg_linfix (INL nEmult) (cmlPEG_pnt nEapp) (cmlPEG_pnt nMultOps)) i
  r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL
  nElogicOR) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix (INL
  nElogicOR) (cmlPEG_pnt nElogicAND) (cmlPEG_tokeq tokens_OrelseT)) i r eo
  errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nElogicAND)
  nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix (INL nElogicAND)
  (cmlPEG_pnt nEtyped) (cmlPEG_tokeq tokens_AndalsoT)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nEliteral) nfn) i
  r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel [peg_tok tokenUtils_isInt
  (cmlPEG_bindNT nEliteral o cmlPEG_mktokLf); peg_tok tokenUtils_isString
  (cmlPEG_bindNT nEliteral o cmlPEG_mktokLf); peg_tok isCharT (cmlPEG_bindNT
  nEliteral o cmlPEG_mktokLf); peg_tok isWordT (cmlPEG_bindNT nEliteral o
  cmlPEG_mktokLf); peg_tok (IS_SOME o destFFIT) (cmlPEG_bindNT nEliteral o
  cmlPEG_mktokLf)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG
  (peg_nt (INL nElistop) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt nEadd; cmlPEG_try (cmlPEG_seql [cmlPEG_pnt nListOps; cmlPEG_pnt
  nElistop] I)] (cmlPEG_bindNT nElistop)) i r eo errs (pegexec_appf1 nfn k)
  fk /\ peg_exec cmlPEG (peg_nt (INL nElist2) nfn) i r eo errs k fk =
  pegexec_Looped /\ peg_exec cmlPEG (peg_nt (INL nElist1) nfn) i r eo errs k
  fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nE; cmlPEG_try (cmlPEG_seql
  [cmlPEG_tokeq tokens_CommaT; cmlPEG_pnt nElist1] I)] (cmlPEG_bindNT
  nElist1)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt
  (INL nEhandle) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_seql
  [cmlPEG_pnt nElogicOR; cmlPEG_try (cmlPEG_seql [cmlPEG_tokeq
  tokens_HandleT; cmlPEG_pnt nPEs] I)] (cmlPEG_bindNT nEhandle)) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nEcomp) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_peg_linfix (INL nEcomp) (cmlPEG_pnt
  nErel) (cmlPEG_pnt nCompOps)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nEbefore) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_peg_linfix (INL nEbefore) (cmlPEG_pnt nEcomp) (cmlPEG_tokeq
  (tokens_AlphaT (implode "before")))) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nEbase) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt nEliteral) (cmlPEG_bindNT
  nEbase); cmlPEG_seql [cmlPEG_tokeq tokens_LparT; cmlPEG_tokeq tokens_RparT]
  (cmlPEG_bindNT nEbase); peg_EbaseParen; cmlPEG_seql [cmlPEG_tokeq
  tokens_LbrackT; cmlPEG_try (cmlPEG_pnt nElist1); cmlPEG_tokeq
  tokens_RbrackT] (cmlPEG_bindNT nEbase); cmlPEG_seql [cmlPEG_tokeq
  tokens_LetT; cmlPEG_pnt nLetDecs; cmlPEG_tokeq tokens_InT; cmlPEG_pnt
  nEseq; cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT nEbase); cmlPEG_pegf
  (cmlPEG_pnt nFQV) (cmlPEG_bindNT nEbase); cmlPEG_pegf (cmlPEG_pnt
  nConstructorName) (cmlPEG_bindNT nEbase); cmlPEG_seql [cmlPEG_tokeq
  tokens_OpT; cmlPEG_pnt nOpID] (cmlPEG_bindNT nEbase)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nEapp) nfn) i r eo
  errs k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nEbase; peg_rpt
  (cmlPEG_pnt nEbase) FLAT] (\(l:((tokens_token,MMLnonT,locs)parsetree)
  list). (match l with [] -> [] | (CONS h t1) -> [FOLDL
  (\(a:(tokens_token,MMLnonT,locs)parsetree)
  (b:(tokens_token,MMLnonT,locs)parsetree). cmlPEG_mkNd (INL nEapp) [a; b])
  (cmlPEG_mkNd (INL nEapp) [h]) t1]))) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nEadd) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_peg_linfix (INL nEadd) (cmlPEG_pnt nEmult) (cmlPEG_pnt
  nAddOps)) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt
  (INL nE) nfn) i r eo errs k fk = peg_exec cmlPEG (cmlPEG_choicel
  [cmlPEG_seql [cmlPEG_tokeq tokens_RaiseT; cmlPEG_pnt nE] (cmlPEG_bindNT
  nE); cmlPEG_pegf (cmlPEG_pnt nEhandle) (cmlPEG_bindNT nE); cmlPEG_seql
  [cmlPEG_tokeq tokens_IfT; cmlPEG_pnt nE; cmlPEG_tokeq tokens_ThenT;
  cmlPEG_pnt nE; cmlPEG_tokeq tokens_ElseT; cmlPEG_pnt nE] (cmlPEG_bindNT
  nE); cmlPEG_seql [cmlPEG_tokeq tokens_FnT; cmlPEG_pnt nPattern;
  cmlPEG_tokeq tokens_DarrowT; cmlPEG_pnt nE] (cmlPEG_bindNT nE); cmlPEG_seql
  [cmlPEG_tokeq tokens_CaseT; cmlPEG_pnt nE; cmlPEG_tokeq tokens_OfT;
  cmlPEG_pnt nPEs] (cmlPEG_bindNT nE)]) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nDtypeDecls) nfn) i r eo errs k fk =
  pegexec_Looped /\ peg_exec cmlPEG (peg_nt (INL nDtypeDecl) nfn) i r eo errs
  k fk = peg_exec cmlPEG (cmlPEG_seql [cmlPEG_pnt nTypeName; cmlPEG_tokeq
  tokens_EqualsT; cmlPEG_peg_linfix (INL nDtypeCons) (cmlPEG_pnt
  nDconstructor) (cmlPEG_tokeq tokens_BarT)] (cmlPEG_bindNT nDtypeDecl)) i r
  eo errs (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL
  nDtypeCons) nfn) i r eo errs k fk = pegexec_Looped /\ peg_exec cmlPEG
  (peg_nt (INL nDecls) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_pnt nDecl; cmlPEG_pnt nDecls]
  (cmlPEG_bindNT nDecls); cmlPEG_seql [cmlPEG_tokeq tokens_SemicolonT;
  cmlPEG_pnt nDecls] (cmlPEG_bindNT nDecls); cmlPEG_pegf (peg_empty [])
  (cmlPEG_bindNT nDecls)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nDecl) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_choicel [cmlPEG_seql [cmlPEG_tokeq tokens_ValT; cmlPEG_pnt
  nPattern; cmlPEG_tokeq tokens_EqualsT; cmlPEG_pnt nE] (cmlPEG_bindNT
  nDecl); cmlPEG_seql [cmlPEG_tokeq tokens_FunT; cmlPEG_pnt nAndFDecls]
  (cmlPEG_bindNT nDecl); cmlPEG_seql [cmlPEG_tokeq tokens_ExceptionT;
  cmlPEG_pnt nDconstructor] (cmlPEG_bindNT nDecl); cmlPEG_seql [cmlPEG_tokeq
  tokens_LocalT; cmlPEG_pnt nDecls; cmlPEG_tokeq tokens_InT; cmlPEG_pnt
  nDecls; cmlPEG_tokeq tokens_EndT] (cmlPEG_bindNT nDecl); cmlPEG_seql
  [cmlPEG_pnt nTypeDec] (cmlPEG_bindNT nDecl); cmlPEG_seql [cmlPEG_pnt
  nTypeAbbrevDec] (cmlPEG_bindNT nDecl); cmlPEG_seql [cmlPEG_pnt nStructure]
  (cmlPEG_bindNT nDecl)]) i r eo errs (pegexec_appf1 nfn k) fk /\ peg_exec
  cmlPEG (peg_nt (INL nDconstructor) nfn) i r eo errs k fk = peg_exec cmlPEG
  (cmlPEG_seql [cmlPEG_pnt nUQConstructorName; cmlPEG_pnt nTbaseList]
  (cmlPEG_bindNT nDconstructor)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nDType) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_seql [cmlPEG_pnt nTbase; peg_rpt (cmlPEG_pnt nTyOp) FLAT]
  (\(subs:((tokens_token,MMLnonT,locs)parsetree) list). (match subs with []
  -> [] | (CONS h t1) -> [FOLDL (\(a:(tokens_token,MMLnonT,locs)parsetree)
  (b:(tokens_token,MMLnonT,locs)parsetree). cmlPEG_mkNd (INL nDType) [a; b])
  (cmlPEG_mkNd (INL nDType) [h]) t1]))) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nConstructorName) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_choicel [cmlPEG_pegf (cmlPEG_pnt
  nUQConstructorName) (cmlPEG_bindNT nConstructorName); peg_tok
  (\(t:tokens_token). OPTION_BIND (destLongidT t)
  (\((str:tokens_path),(s:mlstring)). OPTION_GUARD (~(s = implode [])
  /\ isAlpha (strsub s 0) /\ isUpper (strsub s 0))) = SOME one)
  (cmlPEG_bindNT nConstructorName o cmlPEG_mktokLf)]) i r eo errs
  (pegexec_appf1 nfn k) fk /\ peg_exec cmlPEG (peg_nt (INL nCompOps) nfn) i r
  eo errs k fk = peg_exec cmlPEG (cmlPEG_pegf (cmlPEG_choicel [cmlPEG_tokeq
  (tokens_SymbolT (implode ":=")); cmlPEG_tokeq (tokens_AlphaT (implode
  "o"))]) (cmlPEG_bindNT nCompOps)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nAndFDecls) nfn) i r eo errs k fk =
  peg_exec cmlPEG (cmlPEG_peg_linfix (INL nAndFDecls) (cmlPEG_pnt nFDecl)
  (cmlPEG_tokeq tokens_AndT)) i r eo errs (pegexec_appf1 nfn k) fk
  /\ peg_exec cmlPEG (peg_nt (INL nAddOps) nfn) i r eo errs k fk = peg_exec
  cmlPEG (cmlPEG_pegf (cmlPEG_tokSymP (validAddSym o explode)) (cmlPEG_bindNT
  nAddOps)) i r eo errs (pegexec_appf1 nfn k) fk`,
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
 (`wfpeg cmlPEG (cmlPEG_pnt nNonETopLevelDecs) /\ wfpeg cmlPEG (cmlPEG_pnt
  nTopLevelDecs) /\ wfpeg cmlPEG (cmlPEG_pnt nOptionalSignatureAscription)
  /\ wfpeg cmlPEG (cmlPEG_pnt nAndFDecls) /\ wfpeg cmlPEG (cmlPEG_pnt
  nDconstructor) /\ wfpeg cmlPEG (cmlPEG_pnt nDecls) /\ wfpeg cmlPEG
  (cmlPEG_pnt nOptTypEqn) /\ wfpeg cmlPEG (cmlPEG_pnt nDtypeDecl) /\ wfpeg
  cmlPEG (cmlPEG_pnt nElist1) /\ wfpeg cmlPEG (cmlPEG_pnt nEseq) /\ wfpeg
  cmlPEG (cmlPEG_pnt nTypeList2) /\ wfpeg cmlPEG (cmlPEG_pnt nTypeList1)
  /\ wfpeg cmlPEG (cmlPEG_pnt nType) /\ wfpeg cmlPEG (cmlPEG_pnt nE) /\ wfpeg
  cmlPEG (cmlPEG_pnt nEhandle) /\ wfpeg cmlPEG (cmlPEG_pnt nPEsfx) /\ wfpeg
  cmlPEG (cmlPEG_pnt nPE) /\ wfpeg cmlPEG (cmlPEG_pnt nElogicOR) /\ wfpeg
  cmlPEG (cmlPEG_pnt nElogicAND) /\ wfpeg cmlPEG (cmlPEG_pnt nEtyped)
  /\ wfpeg cmlPEG (cmlPEG_pnt nEbefore) /\ wfpeg cmlPEG (cmlPEG_pnt nEcomp)
  /\ wfpeg cmlPEG (cmlPEG_pnt nErel) /\ wfpeg cmlPEG (cmlPEG_pnt nElistop)
  /\ wfpeg cmlPEG (cmlPEG_pnt nEadd) /\ wfpeg cmlPEG (cmlPEG_pnt nEmult)
  /\ wfpeg cmlPEG (cmlPEG_pnt nEapp) /\ wfpeg cmlPEG (cmlPEG_pnt nEbase)
  /\ wfpeg cmlPEG (cmlPEG_pnt nEliteral) /\ wfpeg cmlPEG (cmlPEG_pnt nOpID)
  /\ wfpeg cmlPEG (cmlPEG_pnt nCompOps) /\ wfpeg cmlPEG (cmlPEG_pnt nAddOps)
  /\ wfpeg cmlPEG (cmlPEG_pnt nFDecl) /\ wfpeg cmlPEG (cmlPEG_pnt nFQV)
  /\ wfpeg cmlPEG (cmlPEG_pnt nLetDecs) /\ wfpeg cmlPEG (cmlPEG_pnt nLetDec)
  /\ wfpeg cmlPEG (cmlPEG_pnt nMultOps) /\ wfpeg cmlPEG (cmlPEG_pnt nPEs)
  /\ wfpeg cmlPEG (cmlPEG_pnt nPbaseList1) /\ wfpeg cmlPEG (cmlPEG_pnt
  nPatternList) /\ wfpeg cmlPEG (cmlPEG_pnt nPattern) /\ wfpeg cmlPEG
  (cmlPEG_pnt nPas) /\ wfpeg cmlPEG (cmlPEG_pnt nPcons) /\ wfpeg cmlPEG
  (cmlPEG_pnt nPapp) /\ wfpeg cmlPEG (cmlPEG_pnt nPbase) /\ wfpeg cmlPEG
  (cmlPEG_pnt nPtuple) /\ wfpeg cmlPEG (cmlPEG_pnt nRelOps) /\ wfpeg cmlPEG
  (cmlPEG_pnt nListOps) /\ wfpeg cmlPEG (cmlPEG_pnt nPType) /\ wfpeg cmlPEG
  (cmlPEG_pnt nDType) /\ wfpeg cmlPEG (cmlPEG_pnt nTbaseList) /\ wfpeg cmlPEG
  (cmlPEG_pnt nPTbase) /\ wfpeg cmlPEG (cmlPEG_pnt nTbase) /\ wfpeg cmlPEG
  (cmlPEG_pnt nTyOp) /\ wfpeg cmlPEG (cmlPEG_pnt nTypeName) /\ wfpeg cmlPEG
  (cmlPEG_pnt nTyVarList) /\ wfpeg cmlPEG (cmlPEG_pnt nConstructorName)
  /\ wfpeg cmlPEG (cmlPEG_pnt nStructName) /\ wfpeg cmlPEG (cmlPEG_pnt
  nUQConstructorName) /\ wfpeg cmlPEG (cmlPEG_pnt nUQTyOp) /\ wfpeg cmlPEG
  (cmlPEG_pnt nDecl) /\ wfpeg cmlPEG (cmlPEG_pnt nStructure) /\ wfpeg cmlPEG
  (cmlPEG_pnt nSignatureValue) /\ wfpeg cmlPEG (cmlPEG_pnt nSpecLineList)
  /\ wfpeg cmlPEG (cmlPEG_pnt nSpecLine) /\ wfpeg cmlPEG (cmlPEG_pnt
  nTypeAbbrevDec) /\ wfpeg cmlPEG (cmlPEG_pnt nTypeDec) /\ wfpeg cmlPEG
  (cmlPEG_pnt nTyvarN) /\ wfpeg cmlPEG (cmlPEG_pnt nV)`,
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
  peg_exec cmlPEG (cmlPEG_pnt nTopLevelDecs) i [] NONE [] pegexec_done
  pegexec_failed = pegexec_Result r`,
  CHEAT_TAC);;

(* HOL4 cmlPEGScript.sml:801-803: HOL4 computes this statement *)
let coreloop_TopLevelDecs_total = prove
 (`!(i:(tokens_token#locs) list). ?(r:((tokens_token#locs)
  list,((tokens_token,MMLnonT,locs)parsetree) list,char list)pegresult).
  coreloop cmlPEG (pegexec_EV (cmlPEG_pnt nTopLevelDecs) i [] NONE []
  pegexec_done pegexec_failed) = SOME (pegexec_Result r)`,
  CHEAT_TAC);;

let owhile_TopLevelDecs_total =
  SIMP_RULE [coreloop_def] coreloop_TopLevelDecs_total;;

(* HOL4 cmlPEGScript.sml:808-816: ML code, not ported *)

(* HOL4 cmlPEGScript.sml:818-820: a proof *)
(* HOL4 cmlPEGScript.sml:821-822: HOL4 computes this statement *)
let FDOM_cmlPEG_nts = prove
 (`INL nV IN FDOM (peg_rules cmlPEG) /\ INL nTyvarN IN FDOM (peg_rules
  cmlPEG) /\ INL nFQV IN FDOM (peg_rules cmlPEG) /\ INL nEapp IN FDOM
  (peg_rules cmlPEG) /\ INL nElist1 IN FDOM (peg_rules cmlPEG) /\ INL
  nMultOps IN FDOM (peg_rules cmlPEG) /\ INL nAddOps IN FDOM (peg_rules
  cmlPEG) /\ INL nRelOps IN FDOM (peg_rules cmlPEG) /\ INL nListOps IN FDOM
  (peg_rules cmlPEG) /\ INL nCompOps IN FDOM (peg_rules cmlPEG) /\ INL nOpID
  IN FDOM (peg_rules cmlPEG) /\ INL nEliteral IN FDOM (peg_rules cmlPEG)
  /\ INL nEbase IN FDOM (peg_rules cmlPEG) /\ INL nEseq IN FDOM (peg_rules
  cmlPEG) /\ INL nEmult IN FDOM (peg_rules cmlPEG) /\ INL nEadd IN FDOM
  (peg_rules cmlPEG) /\ INL nElistop IN FDOM (peg_rules cmlPEG) /\ INL nErel
  IN FDOM (peg_rules cmlPEG) /\ INL nEcomp IN FDOM (peg_rules cmlPEG) /\ INL
  nEbefore IN FDOM (peg_rules cmlPEG) /\ INL nEtyped IN FDOM (peg_rules
  cmlPEG) /\ INL nElogicAND IN FDOM (peg_rules cmlPEG) /\ INL nElogicOR IN
  FDOM (peg_rules cmlPEG) /\ INL nEhandle IN FDOM (peg_rules cmlPEG) /\ INL
  nE IN FDOM (peg_rules cmlPEG) /\ INL nPEs IN FDOM (peg_rules cmlPEG) /\ INL
  nPE IN FDOM (peg_rules cmlPEG) /\ INL nPEsfx IN FDOM (peg_rules cmlPEG)
  /\ INL nAndFDecls IN FDOM (peg_rules cmlPEG) /\ INL nFDecl IN FDOM
  (peg_rules cmlPEG) /\ INL nPbaseList1 IN FDOM (peg_rules cmlPEG) /\ INL
  nType IN FDOM (peg_rules cmlPEG) /\ INL nDType IN FDOM (peg_rules cmlPEG)
  /\ INL nTbase IN FDOM (peg_rules cmlPEG) /\ INL nPTbase IN FDOM (peg_rules
  cmlPEG) /\ INL nTypeList2 IN FDOM (peg_rules cmlPEG) /\ INL nTypeList1 IN
  FDOM (peg_rules cmlPEG) /\ INL nTbaseList IN FDOM (peg_rules cmlPEG) /\ INL
  nTyOp IN FDOM (peg_rules cmlPEG) /\ INL nUQTyOp IN FDOM (peg_rules cmlPEG)
  /\ INL nPType IN FDOM (peg_rules cmlPEG) /\ INL nTypeName IN FDOM
  (peg_rules cmlPEG) /\ INL nTyVarList IN FDOM (peg_rules cmlPEG) /\ INL
  nTypeDec IN FDOM (peg_rules cmlPEG) /\ INL nDtypeDecl IN FDOM (peg_rules
  cmlPEG) /\ INL nDconstructor IN FDOM (peg_rules cmlPEG) /\ INL
  nUQConstructorName IN FDOM (peg_rules cmlPEG) /\ INL nConstructorName IN
  FDOM (peg_rules cmlPEG) /\ INL nPbase IN FDOM (peg_rules cmlPEG) /\ INL
  nPapp IN FDOM (peg_rules cmlPEG) /\ INL nPcons IN FDOM (peg_rules cmlPEG)
  /\ INL nPas IN FDOM (peg_rules cmlPEG) /\ INL nPattern IN FDOM (peg_rules
  cmlPEG) /\ INL nPatternList IN FDOM (peg_rules cmlPEG) /\ INL nPtuple IN
  FDOM (peg_rules cmlPEG) /\ INL nLetDec IN FDOM (peg_rules cmlPEG) /\ INL
  nLetDecs IN FDOM (peg_rules cmlPEG) /\ INL nDecl IN FDOM (peg_rules cmlPEG)
  /\ INL nTypeAbbrevDec IN FDOM (peg_rules cmlPEG) /\ INL nDecls IN FDOM
  (peg_rules cmlPEG) /\ INL nOptTypEqn IN FDOM (peg_rules cmlPEG) /\ INL
  nSpecLine IN FDOM (peg_rules cmlPEG) /\ INL nSpecLineList IN FDOM
  (peg_rules cmlPEG) /\ INL nSignatureValue IN FDOM (peg_rules cmlPEG) /\ INL
  nOptionalSignatureAscription IN FDOM (peg_rules cmlPEG) /\ INL nStructName
  IN FDOM (peg_rules cmlPEG) /\ INL nStructure IN FDOM (peg_rules cmlPEG)
  /\ INL nTopLevelDecs IN FDOM (peg_rules cmlPEG) /\ INL nNonETopLevelDecs IN
  FDOM (peg_rules cmlPEG)`,
  CHEAT_TAC);;
add_simp FDOM_cmlPEG_nts;;

(* HOL4 cmlPEGScript.sml:824-840: a proof *)
(* HOL4 cmlPEGScript.sml:841-842: HOL4 computes this statement *)
let NTS_in_PEG_exprs = prove
 (`peg_nt (INL nV) I IN Gexprs cmlPEG /\ peg_nt (INL nTyvarN) I IN Gexprs
  cmlPEG /\ peg_nt (INL nFQV) I IN Gexprs cmlPEG /\ peg_nt (INL nEapp) I IN
  Gexprs cmlPEG /\ peg_nt (INL nElist1) I IN Gexprs cmlPEG /\ peg_nt (INL
  nMultOps) I IN Gexprs cmlPEG /\ peg_nt (INL nAddOps) I IN Gexprs cmlPEG
  /\ peg_nt (INL nRelOps) I IN Gexprs cmlPEG /\ peg_nt (INL nListOps) I IN
  Gexprs cmlPEG /\ peg_nt (INL nCompOps) I IN Gexprs cmlPEG /\ peg_nt (INL
  nOpID) I IN Gexprs cmlPEG /\ peg_nt (INL nEliteral) I IN Gexprs cmlPEG
  /\ peg_nt (INL nEbase) I IN Gexprs cmlPEG /\ peg_nt (INL nEseq) I IN Gexprs
  cmlPEG /\ peg_nt (INL nEmult) I IN Gexprs cmlPEG /\ peg_nt (INL nEadd) I IN
  Gexprs cmlPEG /\ peg_nt (INL nElistop) I IN Gexprs cmlPEG /\ peg_nt (INL
  nErel) I IN Gexprs cmlPEG /\ peg_nt (INL nEcomp) I IN Gexprs cmlPEG
  /\ peg_nt (INL nEbefore) I IN Gexprs cmlPEG /\ peg_nt (INL nEtyped) I IN
  Gexprs cmlPEG /\ peg_nt (INL nElogicAND) I IN Gexprs cmlPEG /\ peg_nt (INL
  nElogicOR) I IN Gexprs cmlPEG /\ peg_nt (INL nEhandle) I IN Gexprs cmlPEG
  /\ peg_nt (INL nE) I IN Gexprs cmlPEG /\ peg_nt (INL nPEs) I IN Gexprs
  cmlPEG /\ peg_nt (INL nPE) I IN Gexprs cmlPEG /\ peg_nt (INL nPEsfx) I IN
  Gexprs cmlPEG /\ peg_nt (INL nAndFDecls) I IN Gexprs cmlPEG /\ peg_nt (INL
  nFDecl) I IN Gexprs cmlPEG /\ peg_nt (INL nPbaseList1) I IN Gexprs cmlPEG
  /\ peg_nt (INL nType) I IN Gexprs cmlPEG /\ peg_nt (INL nDType) I IN Gexprs
  cmlPEG /\ peg_nt (INL nTbase) I IN Gexprs cmlPEG /\ peg_nt (INL nPTbase) I
  IN Gexprs cmlPEG /\ peg_nt (INL nTypeList2) I IN Gexprs cmlPEG /\ peg_nt
  (INL nTypeList1) I IN Gexprs cmlPEG /\ peg_nt (INL nTbaseList) I IN Gexprs
  cmlPEG /\ peg_nt (INL nTyOp) I IN Gexprs cmlPEG /\ peg_nt (INL nUQTyOp) I
  IN Gexprs cmlPEG /\ peg_nt (INL nPType) I IN Gexprs cmlPEG /\ peg_nt (INL
  nTypeName) I IN Gexprs cmlPEG /\ peg_nt (INL nTyVarList) I IN Gexprs cmlPEG
  /\ peg_nt (INL nTypeDec) I IN Gexprs cmlPEG /\ peg_nt (INL nDtypeDecl) I IN
  Gexprs cmlPEG /\ peg_nt (INL nDconstructor) I IN Gexprs cmlPEG /\ peg_nt
  (INL nUQConstructorName) I IN Gexprs cmlPEG /\ peg_nt (INL
  nConstructorName) I IN Gexprs cmlPEG /\ peg_nt (INL nPbase) I IN Gexprs
  cmlPEG /\ peg_nt (INL nPapp) I IN Gexprs cmlPEG /\ peg_nt (INL nPcons) I IN
  Gexprs cmlPEG /\ peg_nt (INL nPas) I IN Gexprs cmlPEG /\ peg_nt (INL
  nPattern) I IN Gexprs cmlPEG /\ peg_nt (INL nPatternList) I IN Gexprs
  cmlPEG /\ peg_nt (INL nPtuple) I IN Gexprs cmlPEG /\ peg_nt (INL nLetDec) I
  IN Gexprs cmlPEG /\ peg_nt (INL nLetDecs) I IN Gexprs cmlPEG /\ peg_nt (INL
  nDecl) I IN Gexprs cmlPEG /\ peg_nt (INL nTypeAbbrevDec) I IN Gexprs cmlPEG
  /\ peg_nt (INL nDecls) I IN Gexprs cmlPEG /\ peg_nt (INL nOptTypEqn) I IN
  Gexprs cmlPEG /\ peg_nt (INL nSpecLine) I IN Gexprs cmlPEG /\ peg_nt (INL
  nSpecLineList) I IN Gexprs cmlPEG /\ peg_nt (INL nSignatureValue) I IN
  Gexprs cmlPEG /\ peg_nt (INL nOptionalSignatureAscription) I IN Gexprs
  cmlPEG /\ peg_nt (INL nStructName) I IN Gexprs cmlPEG /\ peg_nt (INL
  nStructure) I IN Gexprs cmlPEG /\ peg_nt (INL nTopLevelDecs) I IN Gexprs
  cmlPEG /\ peg_nt (INL nNonETopLevelDecs) I IN Gexprs cmlPEG`,
  CHEAT_TAC);;
add_simp NTS_in_PEG_exprs;;

(* HOL4 cmlPEGScript.sml:844: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
