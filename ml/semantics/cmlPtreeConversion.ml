(* ======================================================== *)
(*  cmlPtreeConversion: ported from HOL4's
    semantics/cmlPtreeConversionScript.sml
    A definition theory, with 61 definitions, 1 datatype and 8
    theorems.  Needed by camlPtreeConversion.ml, cmlParse.ml,
    parserProg.ml and semantics.ml.  *)
(* ======================================================== *)

(*
  Specification of how to convert parse trees to abstract syntax.
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/closLang.ml";;
needs "lib/grammar.ml";;
needs "lib/location.ml";;
needs "semantics/ast.ml";;
needs "semantics/gram.ml";;
needs "semantics/namespace.ml";;
needs "semantics/tokenUtils.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "cmlPtreeConversion"
  ["ast"; "gram"; "namespace"; "tokenUtils"];;

let _ = do_list hide_constant ["assert"; "pmatch"];;

(* handling constructor arities gets very complicated when "open" is
   implemented *)
let PCstate0_FIELDS = define_record "PCstate0"
  ["fixities","(mlstring,num option)fmap";
   "ctr_arities","((mlstring,mlstring)namespace_id,num)fmap"];;
(* recording a fixity of NONE is what you have to do to represent an
   explicit nonfix declaration *)

(* HOL4 cmlPtreeConversionScript.sml:22: the type abbreviation M, which the
   port expands *)

let empty_PCstate0_def = new_definition
  `empty_PCstate0 = mk_PCstate0 FEMPTY FEMPTY`;;

let mpushPC_scope_def = new_definition
  `(mpushPC_scope:PCstate0 list->(1#PCstate0 list) option) = (\pcs. SOME
  (one,CONS empty_PCstate0 pcs))`;;

let fixity_lookup_def,fixity_lookup_ind = define_shaped_rec
  "match"
  `fixity_lookup nm pcs =
     match pcs with
         [] -> NONE
       | CONS pc0 rest ->
           (match FLOOKUP (PCstate0_fixities pc0) nm with
               NONE -> fixity_lookup nm rest
             | SOME NONE -> NONE
             | SOME r -> r)`;;

(* mfixity_lookup : mlstring -> num M
    'fails' if the mlstring has no fixity, even though it is perfectly
    reasonable for a mlstring to be nonfix.
*)
let mfixity_lookup_def = new_definition
  `(mfixity_lookup nm:PCstate0 list->(num#PCstate0 list) option) =
     (\pcs. OPTION_MAP (\r. (r,pcs)) (fixity_lookup nm pcs))`;;

let mFUPD_HD_def = new_definition
  `mFUPD_HD f pcs =
     match pcs with
         [] -> NONE
       | CONS h t -> SOME (one,CONS (f h) t)`;;

(* msetfix : mlstring -> num option -> unit M *)
let msetfix_def = new_definition
  `(msetfix nm fix:PCstate0 list->(1#PCstate0 list) option) =
     mFUPD_HD (\s0. PCstate0_fixities_fupd (\fm. fm |+ (nm,fix)) s0)`;;

(* mpop_anonscope : unit M *)
let mpop_anonscope_def = new_definition
  `(mpopscope:PCstate0 list->(1#PCstate0 list) option) = (\pcs.
     match pcs with
       [] -> NONE
     | CONS _ t -> SOME (one,t))`;;

let mpop_namedscope_def = new_definition
  `(mpop_namedscope (s:mlstring):PCstate0 list->(1#PCstate0 list) option) =
  (\pcs.
     match pcs with
       [] -> NONE
     | [_] -> NONE
     | CONS curr (CONS next' rest) -> SOME (one,CONS next' rest))`;;
(* needs to be adjusted so that constructors (only) declared in the current
   scope get recorded in the next level up with the given name as a prefix.

   Does nothing different at this stage, when I expect just to be handling
   fixities (which are handled in a non-exportable way).
 *)


(* ----------------------------------------------------------------------
    We'll be using the option monad quite a bit in what follows
   ---------------------------------------------------------------------- *)

(* HOL4 cmlPtreeConversionScript.sml:94: the overload lift, which the port
   expands *)

let ifM_def = new_definition
  `ifM bM tM eM =
     OPTION_BIND bM (\b.
        if b then tM else eM)`;;

let mk_binop_def = new_definition
  `cmlPtreeConversion_mk_binop a_op a1 a2 =
     if a_op = Short (implode "::") then ast_Con (SOME (Short (implode
       "::"))) [a1; a2]
     else ast_App ast_Opapp [ast_App ast_Opapp [ast_Var a_op; a1]; a2]`;;

(* HOL4 cmlPtreeConversionScript.sml:110: the overload ', which the port
   expands *)

let tokcheck_def = new_definition
  `cmlPtreeConversion_tokcheck pt tok <=> ((\f a. OPTION_BIND a f)
  tokenUtils_destTOK (tokenUtils_destLf pt) = SOME tok)`;;

let ptree_UQTyop_def = define_cases
  `(ptree_UQTyop (Lf _) = NONE) /\
   (ptree_UQTyop (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nUQTyOp) then NONE
      else match args with
            [pt] ->
            OPTION_BIND (tokenUtils_destLf pt) (\lf. OPTION_BIND
                (tokenUtils_destTOK lf) (\tk. OPTION_CHOICE (destSymbolT tk)
                (destAlphaT tk)))
          | _ -> NONE)`;;

let ptree_TyvarN_def = define_cases
  `(ptree_TyvarN (Lf _) = NONE) /\
   (ptree_TyvarN (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTyvarN) then NONE
      else match args with
            [tyv] -> destTyvarPT tyv
          | _ -> NONE)`;;

let Long_Short_def,Long_Short_ind = define_rec
  `(Long_Short tokens_End (s:mlstring) = Short s) /\
   (Long_Short (tokens_Mod x xs) (s:mlstring) = Long x (Long_Short xs s))`;;

let ptree_Tyop_def = define_cases
  `(ptree_Tyop (Lf _) = NONE) /\
   (ptree_Tyop (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTyOp) then NONE
      else match args with
            [pt] -> OPTION_CHOICE (OPTION_BIND ((\f a. OPTION_BIND a f)
                destLongidT ((\f a. OPTION_BIND a f) tokenUtils_destTOK
                (tokenUtils_destLf pt))) (\(xs,s).
              SOME (Long_Short xs s)))
            (OPTION_BIND (ptree_UQTyop pt) (\nm.
              SOME (Short nm)))
          | _ -> NONE)`;;

make_size "parsetree";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let tokcheckl_def,tokcheckl_ind = define_wf
  `MEASURE (\(x0,x1). parsetree_size1 (\x. 0) (\x. 0) (\x. 0) x0)`
  `tokcheckl pts toks <=>
     (match (pts,toks) with
       ([],[]) -> T
     | (CONS pt prest,CONS tok tokrest) -> cmlPtreeConversion_tokcheck pt
       tok /\ tokcheckl prest tokrest
     | _ -> F)`;;

make_size "MMLnonT";;
make_size "locs";;
make_size "tokens_token";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_linfix_def,ptree_linfix_ind = define_wf
  `MEASURE (\(x0,x1,x2,x3). parsetree_size locs_size MMLnonT_size
  tokens_token_size x3)`
  `ptree_linfix topnt opn elnt (pt:(tokens_token,MMLnonT,locs)parsetree) =
     match pt with
         Lf _ -> NONE
       | Nd nt args ->
         if FST nt = (INL:MMLnonT->MMLnonT+num) topnt then
           match args with
               [pt] -> OPTION_BIND (elnt pt) (\e. SOME [e])
             | [x; op_pt; pt] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD
                   (cmlPtreeConversion_tokcheck op_pt opn)) (OPTION_BIND
                   (ptree_linfix topnt opn elnt x) (\front. OPTION_BIND (elnt
                   pt) (\last.
                 SOME (APPEND front [last]))))
             | _ -> NONE
         else NONE`;;

let tuplify_def = new_definition
  `tuplify tys =
   match tys with
     [] -> NONE
   | [ty] -> SOME ty
   | tys -> SOME (Attup tys)`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_Type_def,ptree_Type_ind = define_wf_clauses
  `MEASURE (sum_measure  (\(x0,x1). parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x1) (sum_measure (\x0. parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x0) (sum_measure (\x0. parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x0) (\x0. parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x0))))`
  [`(cmlPtreeConversion_ptree_Type nt (Lf _):ast_t option) = NONE`;
   `cmlPtreeConversion_ptree_Type nm (Nd nt args) =
         if ~(FST nt = (INL:MMLnonT->MMLnonT+num) nm) then NONE
         else if nm = gram_nType then
           match args with
              [dt] ->
              OPTION_BIND (ptree_PType dt) (\tys.
                tuplify tys)
            | [dt; arrowt; rt] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck arrowt tokens_ArrowT))
                        (OPTION_BIND (ptree_PType dt) (\dtys. OPTION_BIND
                        (tuplify dtys) (\dty. OPTION_BIND
                        (cmlPtreeConversion_ptree_Type gram_nType rt) (\rty.
                    SOME (Atfun dty rty)))))
                | _ -> NONE
         else if nm = gram_nDType then
           match args with
               [pt] -> cmlPtreeConversion_ptree_Type gram_nTbase pt
             | [dt; opn] -> OPTION_BIND (cmlPtreeConversion_ptree_Type
                 gram_nDType dt) (\dty. OPTION_BIND (ptree_Tyop opn) (\opname.
                              SOME (Atapp [dty] opname)))
             | _ -> NONE
         else if nm = gram_nTbase then
           match args with
               [pt] -> OPTION_CHOICE (OPTION_MAP Atvar (destTyvarPT pt))
                    (OPTION_MAP (Atapp []) (ptree_Tyop pt))
             | [lpart; t; rpart] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck lpart tokens_LparT
                        /\ cmlPtreeConversion_tokcheck rpart tokens_RparT)) (
                    cmlPtreeConversion_ptree_Type gram_nType t)
             | [lpart; tl; rpart; opn] ->
                  OPTION_IGNORE_BIND (OPTION_GUARD
                      (cmlPtreeConversion_tokcheck lpart tokens_LparT
                      /\ cmlPtreeConversion_tokcheck rpart tokens_RparT))
                      (OPTION_BIND (ptree_Typelist2 tl) (\tylist. OPTION_BIND
                      (ptree_Tyop opn) (\opname.
                  SOME (Atapp tylist opname))))
             | _ -> NONE
         else NONE`;
   `(ptree_Typelist2 ptree:(ast_t list) option) =
         match ptree with
           Lf _ -> NONE
         | Nd nt args ->
           (if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTypeList2) then
               NONE
           else match args with [dt; commat; tl'] ->
                   OPTION_IGNORE_BIND (OPTION_GUARD
                       (cmlPtreeConversion_tokcheck commat tokens_CommaT))
                       (OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType
                       dt) (\ty. OPTION_BIND (ptree_TypeList1 tl') (\tylist.
                   SOME (CONS ty tylist))))
               | _ -> NONE)`;
   `(ptree_TypeList1 ptree:(ast_t list) option) =
        match ptree with
            Lf _ -> NONE
          | Nd nt args ->
            (if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTypeList1) then
                NONE
            else match args with
                  [dt] ->
                  OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType dt)
                      (\ty.
                    SOME ([ty]))
                | [dt; commat; tl] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck commat tokens_CommaT))
                        (OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType
                        dt) (\ty. OPTION_BIND (ptree_TypeList1 tl) (\tl.
                    SOME (CONS ty tl))))
                | _ -> NONE)`;
   `(ptree_PType ptree:(ast_t list) option) =
         match ptree with
             Lf _ -> NONE
           | Nd nt args ->
             (if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nPType) then
                 NONE
             else match args with
                   [dty_pt] ->
                   OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nDType
                       dty_pt) (\dty.
                     SOME [dty])
                 | [dty_pt; st; pty_pt] ->
                     OPTION_IGNORE_BIND (OPTION_GUARD
                         (cmlPtreeConversion_tokcheck st tokens_StarT))
                         (OPTION_BIND (cmlPtreeConversion_ptree_Type
                         gram_nDType dty_pt) (\dty. OPTION_BIND (ptree_PType
                         pty_pt) (\ptys.
                     SOME (CONS dty ptys))))
                 | _ -> NONE)`];;

let ptree_TypeName_def = new_definition
  `(cmlPtreeConversion_ptree_TypeName ptree:(mlstring list#mlstring) option) =
     match ptree with
       Lf _ -> NONE
     | Nd nt args ->
       if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTypeName then
         match args with
           [opt] -> OPTION_BIND (ptree_UQTyop opt) (\opn. SOME ([],opn))
         | [sym; opt] -> OPTION_BIND (destTyvarPT sym) (\tyvn. OPTION_BIND
           (ptree_UQTyop opt) (\opn.
                            SOME ([tyvn],opn)))
         | [lp; tyvl; rp; opt] ->
             OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
               lp tokens_LparT /\ cmlPtreeConversion_tokcheck rp tokens_RparT))
               (OPTION_BIND (ptree_linfix gram_nTyVarList tokens_CommaT
               ptree_TyvarN tyvl) (\tyvnms. OPTION_BIND (ptree_UQTyop opt)
               (\opn.
             SOME (tyvnms,opn))))
         | _ -> NONE
       else NONE`;;

let ptree_UQConstructorName_def = define_cases
  `(ptree_UQConstructorName (Lf _) = NONE) /\
   (ptree_UQConstructorName (Nd nm args) =
      if ~(FST nm = (INL:MMLnonT->MMLnonT+num) gram_nUQConstructorName)
          then NONE
      else match args with
            [pt] -> (\f a. OPTION_BIND a f) destAlphaT ((\f a. OPTION_BIND
                a f) tokenUtils_destTOK (tokenUtils_destLf pt))
          | _ -> NONE)`;;

let ptree_ConstructorName_def = new_definition
  `ptree_ConstructorName ast =
     match ast with
         Lf _ -> NONE
       | Nd nt args ->
         (if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nConstructorName)
           then NONE
         else match args with
               [pt] -> OPTION_CHOICE (OPTION_BIND (ptree_UQConstructorName
                 pt) (\s.
                 SOME (Short s)))
               (OPTION_BIND ((\f a. OPTION_BIND a f) destLongidT ((\f a.
                 OPTION_BIND a f) tokenUtils_destTOK (tokenUtils_destLf pt)))
                 (\(xs,s).
                 SOME (Long_Short xs s)))
             | _ -> NONE)`;;

let detuplify_def = new_definition
  `detuplify ty =
   match ty with
     Attup args -> args
   | ty -> [ty]`;;

let detuplify_pmatch = prove
 (`!ty.
     detuplify ty =
     match ty with
       Attup args -> args
     | ty -> [ty]`,
  CHEAT_TAC);;

let ptree_PTbase_def = new_definition
  `ptree_PTbase ast =
     match ast with
         Lf _ -> NONE
       | Nd nt args ->
         if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nPTbase then
           match args with
               [pt] -> OPTION_CHOICE (OPTION_MAP Atvar (destTyvarPT pt))
                 (OPTION_MAP (Atapp []) (ptree_Tyop pt))
             | [lpart; t; rpart] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD
                   (cmlPtreeConversion_tokcheck lpart tokens_LparT
                   /\ cmlPtreeConversion_tokcheck rpart tokens_RparT)) (
                 cmlPtreeConversion_ptree_Type gram_nType t)
             | _ -> NONE
         else NONE`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_TbaseList_def,ptree_TbaseList_ind = define_wf
  `MEASURE (\x0. parsetree_size (\x. 0) MMLnonT_size tokens_token_size x0)`
  `ptree_TbaseList ast =
     match ast with
         Lf _ -> NONE
       | Nd nt args ->
         if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTbaseList then
           match args with
               [] -> SOME []
             | [ptb_pt; rest_pt] -> OPTION_BIND (ptree_PTbase ptb_pt) (\b.
               OPTION_BIND (ptree_TbaseList rest_pt) (\rest.
                 SOME (CONS b rest)))
             | _ -> NONE
         else NONE`;;

let ptree_Dconstructor_def = new_definition
  `ptree_Dconstructor ast =
     match ast with
         Lf x -> NONE
       | Nd nt args ->
         if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nDconstructor then
           match args with
               [] -> NONE
             | CONS t ts ->
               OPTION_BIND (ptree_UQConstructorName t) (\cname. OPTION_BIND
                 (match ts with
                              [blist] ->
                              OPTION_BIND (ptree_TbaseList blist) (\args.
                              SOME args)
                              | _ -> NONE) (\types'.
                  SOME (cname,types')))
         else NONE`;;

let ptree_DtypeDecl_def = new_definition
  `ptree_DtypeDecl (pt:(tokens_token,MMLnonT,locs)parsetree) =
     match pt with
         Lf _ -> NONE
       | Nd nt args ->
         if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nDtypeDecl then
           match args with
               [tynm_pt; eqt; dtc_pt] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD
                   (cmlPtreeConversion_tokcheck eqt tokens_EqualsT))
                   (OPTION_BIND (cmlPtreeConversion_ptree_TypeName tynm_pt)
                   (\tynm. OPTION_BIND (ptree_linfix gram_nDtypeCons
                   tokens_BarT ptree_Dconstructor dtc_pt) (\dtc.
                 SOME (FST tynm,SND tynm,dtc))))
             | _ -> NONE
         else NONE`;;

let ptree_TypeDec_def = new_definition
  `(ptree_TypeDec ptree:((mlstring list#mlstring#(mlstring#ast_t list) list)
  list) option) =
     match ptree with
       Lf _ -> NONE
     | Nd nt args ->
       if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTypeDec then
         match args with
             [datatype_pt; pt] ->
               OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                 datatype_pt tokens_DatatypeT)) (
               ptree_linfix gram_nDtypeDecls tokens_AndT ptree_DtypeDecl pt)
           | _ -> NONE
       else NONE`;;

let ptree_TypeAbbrevDec_def = new_definition
  `(ptree_TypeAbbrevDec ptree:dec option) =
     match ptree with
       Lf _ -> NONE
     | Nd nt args ->
       if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTypeAbbrevDec then
         match args with
           [typetok; tynm; eqtok; typ_pt] ->
             OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
               typetok tokens_TypeT /\ cmlPtreeConversion_tokcheck eqtok
               tokens_EqualsT)) (OPTION_BIND (cmlPtreeConversion_ptree_TypeName
               tynm) (\(vars,nm). OPTION_BIND (cmlPtreeConversion_ptree_Type
               gram_nType typ_pt) (\typ.
             SOME (Dtabbrev (SND nt) vars nm typ))))
         | _ -> NONE
       else NONE`;;

let singleSymP_def = new_definition
  `singleSymP P x2 =
   match x2 with
     [pt] -> OPTION_BIND ((\f a. OPTION_BIND a f) destSymbolT ((\f a.
       OPTION_BIND a f) tokenUtils_destTOK (tokenUtils_destLf pt))) (\s.
                         OPTION_IGNORE_BIND (OPTION_GUARD (P s)) (
                         SOME (Short s)))
   | _ -> NONE`;;

let ptree_Op_def = define_general
  `(cmlPtreeConversion_ptree_Op (Lf _) = NONE) /\
   (cmlPtreeConversion_ptree_Op (Nd nt subs) =
      if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nMultOps then
        if tokcheckl subs [tokens_StarT] then SOME (Short (implode "*"))
        else if tokcheckl subs [tokens_AlphaT (implode "mod")] then SOME
            (Short (implode "mod"))
        else if tokcheckl subs [tokens_AlphaT (implode "div")] then SOME
            (Short (implode "div"))
        else singleSymP (validMultSym o explode) subs
      else if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nAddOps then
          singleSymP (validAddSym o explode) subs
      else if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nListOps then
          singleSymP (validListSym o explode) subs
      else if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nRelOps then
          OPTION_CHOICE (singleSymP (validRelSym o explode) subs)
        (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl subs
            [tokens_EqualsT])) (SOME (Short (implode "="))))
      else if FST nt = (INL:MMLnonT->MMLnonT+num) gram_nCompOps then
        if tokcheckl subs [tokens_SymbolT (implode ":=")] then SOME (Short
            (implode ":="))
        else if tokcheckl subs [tokens_AlphaT (implode "o")] then SOME
            (Short (implode "o"))
        else NONE
      else NONE)`;;

let ptree_V_def = define_cases
  `(ptree_V (Lf _) = NONE) /\
   (ptree_V (Nd nt subs) =
           OPTION_IGNORE_BIND (OPTION_GUARD (FST nt =
               (INL:MMLnonT->MMLnonT+num) gram_nV)) (
           match subs with
              [pt] -> OPTION_BIND ((\f a. OPTION_BIND a f)
                  tokenUtils_destTOK (tokenUtils_destLf pt)) (\t. OPTION_CHOICE
                  (destAlphaT t) (destSymbolT t))
            | _ -> NONE))`;;

let ptree_FQV_def = define_cases
  `(ptree_FQV (Lf _) = NONE) /\
   (ptree_FQV (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nFQV) then NONE
      else match args with
            [pt] -> OPTION_CHOICE (OPTION_MAP Short (ptree_V pt))
                    (OPTION_BIND ((\f a. OPTION_BIND a f) destLongidT ((\f
                        a. OPTION_BIND a f) tokenUtils_destTOK
                        (tokenUtils_destLf pt))) (\(xs,s).
                      SOME (Long_Short xs s)))
          | _ -> NONE)`;;

let isSymbolicConstructor_def = new_definition
  `isSymbolicConstructor s =
     SOME (s = "::")`;;

let isConstructor_def = new_definition
  `isConstructor s =
       ifM (isSymbolicConstructor s)
         (SOME T)
         (SOME (match oHD s with NONE -> F | SOME c -> isAlpha c
           /\ isUpper c))`;;

(* third clause below will lead to a failure when the environment is
   consulted to reveal that the long-id given does not correspond to a
   constructor.  We do this rather than fail to make the "totality" theorem
   work *)
let EtoPat_def = new_definition
  `EtoPat x1 =
     match x1 with
       ast_Con x args -> if NULL args then SOME (ast_Pcon x []) else NONE
     | ast_Var (Short n) -> SOME (ast_Pvar n)
     | ast_Var (Long str n) -> SOME (ast_Pcon (SOME (Long str n)) [])
     | _ -> NONE`;;

let ptree_OpID_def = define_cases
  `(ptree_OpID (Lf _) = NONE) /\
   (ptree_OpID (Nd nt subs) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nOpID) then NONE
      else match subs with
            [Lf ((grammar_TOK:tokens_token->(tokens_token
                ,MMLnonT)grammar_symbol) tk,_)] -> OPTION_CHOICE (OPTION_CHOICE
                (OPTION_CHOICE (OPTION_BIND (destAlphaT tk) (\s.
                ifM (isConstructor (explode s))
                    (SOME (ast_Con (SOME (Short s)) []))
                    (SOME (ast_Var (Short s)))))
            (OPTION_BIND (destSymbolT tk) (\s.
                ifM (isSymbolicConstructor (explode s))
                    (SOME (ast_Con (SOME (Short s)) []))
                    (SOME (ast_Var (Short s))))))
            (OPTION_BIND (destLongidT tk) (\(path,s).
                ifM (isConstructor (explode s))
                    (SOME (ast_Con (SOME (Long_Short path s)) []))
                    (SOME (ast_Var (Long_Short path s))))))
            (if tk = tokens_StarT then
               ifM (isSymbolicConstructor "*")
                   (SOME (ast_Con (SOME (Short (implode "*"))) []))
                   (SOME (ast_Var (Short (implode "*"))))
             else if tk = tokens_EqualsT then SOME (ast_Var (Short (implode
                 "=")))
             else NONE)
          | _ -> NONE)`;;

let papply_def = new_definition
  `Papply pat arg =
     match pat with
       ast_Pcon cn args -> ast_Pcon cn (APPEND args [arg])
     | _ -> pat`;;

let maybe_handleRef_def = new_definition
  `maybe_handleRef p =
   match p with
     ast_Pcon (SOME (Short (implode "Ref"))) [pat] -> ast_Pref pat
   | p -> p`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_Pattern_def,ptree_Pattern_ind = define_wf
  `MEASURE (sum_measure  (\(x0,x1). parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x1) (\x0. parsetree_size (\x. 0) MMLnonT_size
  tokens_token_size x0))`
  `(cmlPtreeConversion_ptree_Pattern nt (Lf _) = NONE) /\
   (cmlPtreeConversion_ptree_Pattern nt (Nd nm args) =
        if ~((INL:MMLnonT->MMLnonT+num) nt = FST nm) then NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPbase then
          match args with
              [vic] -> OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
                  (OPTION_CHOICE (cmlPtreeConversion_ptree_Pattern gram_nPtuple
                  vic)
              (OPTION_BIND (ptree_ConstructorName vic) (\cname.
                 SOME (ast_Pcon (SOME cname) []))))
              (OPTION_BIND (ptree_V vic) (\vname. SOME (ast_Pvar vname))))
              (OPTION_BIND (tokenUtils_destLf vic) (\lf. OPTION_BIND
                  (tokenUtils_destTOK lf) (\t.
                (OPTION_CHOICE (OPTION_CHOICE (OPTION_BIND (destIntT t)
                    (\i. SOME (ast_Plit (ast_IntLit i))))
                 (OPTION_BIND (destStringT t) (\s. SOME (ast_Plit
                     (ast_StrLit s)))))
                 (OPTION_BIND (destCharT t) (\c. SOME (ast_Plit (ast_Char
                     c)))))))))
              (OPTION_IGNORE_BIND (OPTION_GUARD
                  (cmlPtreeConversion_tokcheck vic tokens_UnderbarT)) (SOME
                  ast_Pany))
            | [lb; rb] ->
              if tokcheckl args [tokens_LbrackT; tokens_RbrackT] then
                SOME (ast_Pcon (SOME (Short (implode "[]"))) [])
              else if tokcheckl [lb] [tokens_OpT] then
                OPTION_BIND (ptree_OpID rb) (\e. EtoPat e)
              else NONE
            | [lb; plistpt; rb] ->
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lb; rb]
                    [tokens_LbrackT; tokens_RbrackT])) (OPTION_BIND
                    (ptree_Plist plistpt) (\plist.
                SOME (ITLIST (\p a. ast_Pcon (SOME (Short (implode "::")))
                    [p; a])
                            plist
                            (ast_Pcon (SOME (Short (implode "[]"))) []))))
            | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPConApp then
          match args with
            [cn] ->
            OPTION_BIND (ptree_ConstructorName cn) (\cname.
              SOME (ast_Pcon (SOME cname) []))
          | [capp_pt; base_pt] ->
            OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPConApp
                capp_pt) (\capp. OPTION_BIND (cmlPtreeConversion_ptree_Pattern
                gram_nPbase base_pt) (\base.
              SOME (Papply capp base)))
          | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPapp then
          match args with
              [pb] -> cmlPtreeConversion_ptree_Pattern gram_nPbase pb
            | [capp_pt; ppt] ->
              OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPConApp
                  capp_pt) (\capp. OPTION_BIND
                  (cmlPtreeConversion_ptree_Pattern gram_nPbase ppt) (\b.
                SOME (maybe_handleRef (Papply capp b))))
            | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPcons then
          match args with
              [papt] -> cmlPtreeConversion_ptree_Pattern gram_nPapp papt
            | [papt; cons_t; pcons_pt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck cons_t (tokens_SymbolT
                    (implode "::")))) (OPTION_BIND
                    (cmlPtreeConversion_ptree_Pattern gram_nPapp papt) (\pa.
                    OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPcons
                    pcons_pt) (\patt.
                SOME (ast_Pcon (SOME (Short (implode "::"))) [pa; patt]))))
            | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPas then
          match args with
              [papt] -> cmlPtreeConversion_ptree_Pattern gram_nPcons papt
            | [vt; as_t; papt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck as_t tokens_AsT)) (OPTION_BIND
                    (cmlPtreeConversion_ptree_Pattern gram_nPcons papt) (\pa.
                    OPTION_BIND (ptree_V vt) (\vtt.
                SOME (ast_Pas pa vtt))))
            | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPattern then
          match args with
              [pas] -> cmlPtreeConversion_ptree_Pattern gram_nPas pas
            | [pas_pt; colon_t; type_pt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck colon_t tokens_ColonT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPas
                    pas_pt) (\pc'. OPTION_BIND (cmlPtreeConversion_ptree_Type
                    gram_nType type_pt) (\ty.
                SOME (ast_Ptannot pc' ty))))
            | _ -> NONE
        else if FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPtuple then
          match args with
              [lp; rp] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp;
                  rp] [tokens_LparT; tokens_RparT])) (
                             SOME (ast_Pcon NONE []))
            | [lp; pl_pt; rp] ->
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp]
                    [tokens_LparT; tokens_RparT])) (OPTION_BIND (ptree_Plist
                    pl_pt) (\pl.
                match pl with
                    [] -> NONE
                  | [p] -> SOME p
                  | _ -> SOME (ast_Pcon NONE pl)))
            | _ -> NONE
        else NONE) /\
   (ptree_Plist (Lf _) = NONE) /\
   (ptree_Plist (Nd nm args) =
         if ~(FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPatternList) then
             NONE
         else match args with
               [p_pt] ->
               OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPattern
                   p_pt) (\p.
                 SOME [p])
             | [p; ct; pl] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD
                     (cmlPtreeConversion_tokcheck ct tokens_CommaT))
                     (OPTION_BIND (cmlPtreeConversion_ptree_Pattern
                     gram_nPattern p) (\hdpat. OPTION_BIND (ptree_Plist pl)
                     (\tlpats.
                 SOME (CONS hdpat tlpats))))
             | _ -> NONE)`;;

new_type_abbrev("ptree",`:(tokens_token,MMLnonT,locs)parsetree`);;

(* HOL4 cmlPtreeConversionScript.sml:742-745: HOL4 computes this statement *)
(* [compute] *)
let ptree_Pattern_pevaled = prove
 (`(cmlPtreeConversion_ptree_Pattern gram_nPattern (Lf
  (l:(tokens_token,MMLnonT)grammar_symbol#locs)) = NONE
  /\ cmlPtreeConversion_ptree_Pattern gram_nPattern (Nd
  (nm:(MMLnonT+num)#locs) (args:((tokens_token,MMLnonT,locs)parsetree) list))
  = (if ~(FST nm = sum_INL gram_nPattern) then NONE else (match args with []
  -> NONE | (CONS pas v31) -> (match v31 with [] ->
  cmlPtreeConversion_ptree_Pattern gram_nPas pas | (CONS colon_t v71) ->
  (match v71 with [] -> NONE | (CONS type_pt v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck colon_t
  tokens_ColonT)) (OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPas
  pas) (\(pc':ast_pat). OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType
  type_pt) (\(ty:ast_t). SOME (ast_Ptannot pc' ty)))) | (CONS v141 v15) ->
  NONE)))))) /\ (cmlPtreeConversion_ptree_Pattern gram_nPapp (Lf l) = NONE
  /\ cmlPtreeConversion_ptree_Pattern gram_nPapp (Nd nm args) = (if ~(FST nm
  = sum_INL gram_nPapp) then NONE else (match args with [] -> NONE | (CONS pb
  v31) -> (match v31 with [] -> cmlPtreeConversion_ptree_Pattern gram_nPbase
  pb | (CONS ppt v71) -> (match v71 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPConApp pb) (\(capp:ast_pat).
  OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPbase ppt)
  (\(b:ast_pat). SOME (maybe_handleRef (Papply capp b)))) | (CONS v101 v11)
  -> NONE))))) /\ (cmlPtreeConversion_ptree_Pattern gram_nPcons (Lf l) = NONE
  /\ cmlPtreeConversion_ptree_Pattern gram_nPcons (Nd nm args) = (if ~(FST nm
  = sum_INL gram_nPcons) then NONE else (match args with [] -> NONE | (CONS
  papt v31) -> (match v31 with [] -> cmlPtreeConversion_ptree_Pattern
  gram_nPapp papt | (CONS cons_t v71) -> (match v71 with [] -> NONE | (CONS
  pcons_pt v11) -> (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck cons_t (tokens_SymbolT (implode "::"))))
  (OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPapp papt)
  (\(pa:ast_pat). OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPcons
  pcons_pt) (\(patt:ast_pat). SOME (ast_Pcon (SOME (Short (implode "::")))
  [pa; patt])))) | (CONS v141 v15) -> NONE))))))
  /\ (cmlPtreeConversion_ptree_Pattern gram_nPas (Lf l) = NONE
  /\ cmlPtreeConversion_ptree_Pattern gram_nPas (Nd nm args) = (if ~(FST nm =
  sum_INL gram_nPas) then NONE else (match args with [] -> NONE | (CONS papt
  v31) -> (match v31 with [] -> cmlPtreeConversion_ptree_Pattern gram_nPcons
  papt | (CONS as_t v71) -> (match v71 with [] -> NONE | (CONS papt' v11) ->
  (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck as_t tokens_AsT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPcons papt') (\(pa:ast_pat).
  OPTION_BIND (ptree_V papt) (\(vtt:mlstring). SOME (ast_Pas pa vtt)))) |
  (CONS v141 v15) -> NONE)))))) /\ (cmlPtreeConversion_ptree_Pattern
  gram_nPbase (Lf l) = NONE /\ cmlPtreeConversion_ptree_Pattern gram_nPbase
  (Nd nm args) = (if ~(FST nm = sum_INL gram_nPbase) then NONE else (match
  args with [] -> NONE | (CONS vic v31) -> (match v31 with [] ->
  OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
  (cmlPtreeConversion_ptree_Pattern gram_nPtuple vic) (OPTION_BIND
  (ptree_ConstructorName vic) (\(cname:(mlstring,mlstring)namespace_id). SOME
  (ast_Pcon (SOME cname) [])))) (OPTION_BIND (ptree_V vic)
  (\(vname:mlstring). SOME (ast_Pvar vname)))) (OPTION_BIND
  (tokenUtils_destLf vic) (\(lf:(tokens_token,MMLnonT)grammar_symbol).
  OPTION_BIND (tokenUtils_destTOK lf) (\(t:tokens_token). OPTION_CHOICE
  (OPTION_CHOICE (OPTION_BIND (destIntT t) (\(i:int). SOME (ast_Plit
  (ast_IntLit i)))) (OPTION_BIND (destStringT t) (\(s:mlstring). SOME
  (ast_Plit (ast_StrLit s))))) (OPTION_BIND (destCharT t) (\(c:char). SOME
  (ast_Plit (ast_Char c)))))))) (OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck vic tokens_UnderbarT)) (SOME ast_Pany)) |
  (CONS rb v71) -> (match v71 with [] -> (if tokcheckl args [tokens_LbrackT;
  tokens_RbrackT] then SOME (ast_Pcon (SOME (Short (implode "[]"))) []) else
  (if tokcheckl [vic] [tokens_OpT] then OPTION_BIND (ptree_OpID rb)
  (\(e:ast_exp). EtoPat e) else NONE)) | (CONS rb' v11) -> (match v11 with []
  -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [vic; rb'] [tokens_LbrackT;
  tokens_RbrackT])) (OPTION_BIND (ptree_Plist rb) (\(plist:ast_pat list).
  SOME (ITLIST (\(p:ast_pat) (a:ast_pat). ast_Pcon (SOME (Short (implode
  "::"))) [p; a]) plist (ast_Pcon (SOME (Short (implode "[]"))) [])))) |
  (CONS v141 v15) -> NONE)))))) /\ (cmlPtreeConversion_ptree_Pattern
  gram_nPConApp (Lf l) = NONE /\ cmlPtreeConversion_ptree_Pattern
  gram_nPConApp (Nd nm args) = (if ~(FST nm = sum_INL gram_nPConApp) then
  NONE else (match args with [] -> NONE | (CONS cn v31) -> (match v31 with []
  -> OPTION_BIND (ptree_ConstructorName cn)
  (\(cname:(mlstring,mlstring)namespace_id). SOME (ast_Pcon (SOME cname) []))
  | (CONS base_pt v71) -> (match v71 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPConApp cn) (\(capp:ast_pat).
  OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPbase base_pt)
  (\(base:ast_pat). SOME (Papply capp base))) | (CONS v101 v11) -> NONE)))))
  /\ cmlPtreeConversion_ptree_Pattern gram_nPtuple (Lf l) = NONE
  /\ cmlPtreeConversion_ptree_Pattern gram_nPtuple (Nd nm args) = (if ~(FST
  nm = sum_INL gram_nPtuple) then NONE else (match args with [] -> NONE |
  (CONS lp v4) -> (match v4 with [] -> NONE | (CONS rp v10) -> (match v10
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp; rp]
  [tokens_LparT; tokens_RparT])) (SOME (ast_Pcon NONE [])) | (CONS rp' v14)
  -> (match v14 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lp;
  rp'] [tokens_LparT; tokens_RparT])) (OPTION_BIND (ptree_Plist rp)
  (\(pl:ast_pat list). (match pl with [] -> NONE | (CONS p v3) -> (match v3
  with [] -> SOME p | (CONS v6 v7) -> SOME (ast_Pcon NONE pl))))) | (CONS v17
  v18) -> NONE)))))`,
  CHEAT_TAC);;

(* HOL4 cmlPtreeConversionScript.sml:747-748: HOL4 computes this statement *)
(* [compute] *)
let ptree_Plist_thm = prove
 (`(!(nm:(MMLnonT+num)#'a) (args:((tokens_token,MMLnonT,'a)parsetree) list).
  ptree_Plist (Nd nm args) = (if ~(FST nm = sum_INL gram_nPatternList) then
  NONE else (match args with [] -> NONE | (CONS p_pt v3) -> (match v3 with []
  -> OPTION_BIND (cmlPtreeConversion_ptree_Pattern gram_nPattern p_pt)
  (\(p:ast_pat). SOME [p]) | (CONS ct v7) -> (match v7 with [] -> NONE |
  (CONS pl v11) -> (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck ct tokens_CommaT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern p_pt) (\(hdpat:ast_pat).
  OPTION_BIND (ptree_Plist pl) (\(tlpats:ast_pat list). SOME (CONS hdpat
  tlpats)))) | (CONS v14 v15) -> NONE))))))
  /\ (!(v1:(tokens_token,MMLnonT)grammar_symbol#'a). ptree_Plist (Lf v1) =
  NONE)`,
  CHEAT_TAC);;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_PbaseList1_def,ptree_PbaseList1_ind = define_wf
  `MEASURE (\x0. parsetree_size (\x. 0) MMLnonT_size tokens_token_size x0)`
  `(ptree_PbaseList1 (Lf _) = NONE) /\
   (ptree_PbaseList1 (Nd nm args) =
         if ~(FST nm = (INL:MMLnonT->MMLnonT+num) gram_nPbaseList1) then
             NONE
         else match args with
               [p_pt] -> OPTION_MAP SINGL (cmlPtreeConversion_ptree_Pattern
                   gram_nPbase p_pt)
             | [p_pt; pl_pt] ->
                   OPTION_MAP2 CONS
                         (cmlPtreeConversion_ptree_Pattern gram_nPbase
                             p_pt)
                         (ptree_PbaseList1 pl_pt)
             | _ -> NONE)`;;

make_size "ast_exp";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let eseq_encode_def,eseq_encode_ind = define_wf
  `MEASURE (\x0. ast_exp_size3 x0)`
  `Eseq_encode x1 =
     match x1 with
       [] -> NONE
     | [e] -> SOME e
     | CONS e es ->
      OPTION_BIND (Eseq_encode es) (\body.
        SOME (ast_Let NONE e body))`;;

let dest_Conk_def = new_definition
  `dest_Conk x1' k v =
     match x1' with
       ast_Con x y -> k x y
     | _ -> v`;;

let destFFIop_def = new_definition
  `destFFIop x1'' =
     match x1'' with
       ast_FFI s -> SOME s
     | _ -> NONE`;;
add_simp destFFIop_def;;

let strip_loc_expr_def,strip_loc_expr_ind = define_shaped_rec
  "match"
  `strip_loc_expr e =
     match e with
       ast_Lannot e l ->
       (match (strip_loc_expr e) with
         (e0,_) -> (e0,SOME l))
     | e -> (e,NONE)`;;

let merge_locsopt_def = new_definition
  `merge_locsopt x1''' x2 =
   match (x1''',x2) with
     (SOME l1,SOME l2) -> SOME (merge_locs l1 l2)
   | (_,_) -> NONE`;;

let optLannot_def = define_cases
  `(optLannot NONE e = e) /\
   (optLannot (SOME l) e = ast_Lannot e l)`;;

let mkAst_App_def = new_definition
  `mkAst_App a1 a2 =
     let (a10,loc1) = strip_loc_expr a1 in
       dest_Conk a10
         (\nm_opt args.
           if nm_opt = SOME (Short (implode "Ref")) /\ NULL args then
             ast_App ast_Opref [a2]
           else let (a2',loc2) = strip_loc_expr a2 in
               optLannot (merge_locsopt loc1 loc2) (ast_Con nm_opt (APPEND
                 args [a2'])))
         (match a10 with
            ast_App opn args ->
              (match (destFFIop opn) with
                 NONE -> ast_App ast_Opapp [a1; a2]
               | SOME s -> ast_App opn (APPEND args [a2]))
          | _ -> ast_App ast_Opapp [a1; a2])`;;

let dePat_def = new_definition
  `dePat p b =
     match p with
       ast_Pvar v -> (v,b)
     | p -> ((implode ""),ast_Mat (ast_Var (Short (implode ""))) [(p,b)])`;;

let mkFun_def = new_definition
  `mkFun p b = UNCURRY ast_Fun (dePat p b)`;;

let ptree_Eliteral_def = define_cases
  `(ptree_Eliteral (Lf _) = NONE) /\
   (ptree_Eliteral (Nd nt subs) =
        OPTION_IGNORE_BIND (OPTION_GUARD (LENGTH subs = 1 /\ FST nt =
            (INL:MMLnonT->MMLnonT+num) gram_nEliteral)) (OPTION_BIND
            (tokenUtils_destLf (HD subs)) (\lf. OPTION_BIND (tokenUtils_destTOK
            lf) (\t.
        (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
            (OPTION_BIND (destIntT t) (\i. SOME (ast_Lit (ast_IntLit i))))
         (OPTION_BIND (destCharT t) (\c. SOME (ast_Lit (ast_Char c)))))
         (OPTION_BIND (destStringT t) (\s. SOME (ast_Lit (ast_StrLit s)))))
         (OPTION_BIND (destWordT t) (\n. SOME (ast_Lit (ast_Word64 (n2w
             n))))))
         (OPTION_BIND (destFFIT t) (\s. SOME (ast_App (ast_FFI s)
             []))))))))`;;

let bind_loc_def = new_definition
  `bind_loc e l' =
   match e with
     ast_Lannot e l -> ast_Lannot e l
   | e -> ast_Lannot e l'`;;

let letFromPat_def = new_definition
  `letFromPat p rhs body =
     match p with
       ast_Pany -> ast_Let NONE rhs body
     | ast_Pvar v -> ast_Let (SOME v) rhs body
     | _ -> ast_Mat rhs [(p,body)]`;;

let ptree_Expr_def,ptree_Expr_ind = assume_definition_rec
  "the port cannot make this definition"
  `(cmlPtreeConversion_ptree_Expr ent (Lf _) = NONE) /\
   (cmlPtreeConversion_ptree_Expr ent (Nd (nt,loc) subs) =
    OPTION_BIND (if (INL:MMLnonT->MMLnonT+num) ent = nt then
        if nt = (INL:MMLnonT->MMLnonT+num) gram_nEbase then
          match subs with
              [lpart; pt; rpart] ->
                (if cmlPtreeConversion_tokcheck lpart tokens_LparT then
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck rpart tokens_RparT))
                        (OPTION_BIND (ptree_Eseq pt) (\eseq.
                    Eseq_encode eseq))
                else
                    OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart;
                        rpart] [tokens_LbrackT; tokens_RbrackT])) (OPTION_BIND
                        (ptree_Exprlist gram_nElist1 pt) (\elist.
                    SOME (ITLIST (\e acc. ast_Con (SOME (Short (implode
                        "::"))) [e; acc])
                           elist
                              (ast_Con (SOME (Short (implode "[]")))
                                  [])))))
            | [single] -> OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
                (ptree_Eliteral single)
                (OPTION_BIND (ptree_FQV single) (\s.
                  SOME (ast_Var s))))
                (OPTION_BIND (ptree_ConstructorName single) (\cname.
                   SOME (ast_Con (SOME cname) []))))
                (cmlPtreeConversion_ptree_Expr gram_nEtuple single)
            | [lp; rp] -> if tokcheckl [lp; rp] [tokens_LparT;
                tokens_RparT] then
                           SOME (ast_Con NONE [])
                         else if tokcheckl [lp; rp] [tokens_LbrackT;
                             tokens_RbrackT] then
                           SOME (ast_Con (SOME (Short (implode "[]"))) [])
                         else if cmlPtreeConversion_tokcheck lp tokens_OpT
                             then
                           ptree_OpID rp
                         else NONE
            | [lett; letdecs_pt; intok; ept; endt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lett; intok;
                    endt] [tokens_LetT; tokens_InT; tokens_EndT])) (OPTION_BIND
                    (ptree_LetDecs letdecs_pt) (\letdecs. OPTION_BIND
                    (ptree_Eseq ept) (\eseq. OPTION_BIND (Eseq_encode eseq)
                    (\e.
                SOME (ITLIST (\df acc. match df with
                              INL (p,e0) -> letFromPat p e0 acc
                              | INR fds -> ast_Letrec fds acc)
                           letdecs
                           e)))))
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEapp then
          match subs with
              [t1; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nEapp t1) (\a1. OPTION_BIND
                  (cmlPtreeConversion_ptree_Expr gram_nEbase t2) (\a2.
                            SOME (mkAst_App a1 a2)))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nEbase t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEtuple then
          match subs with
              [lpart; el2; rpart] ->
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart]
                    [tokens_LparT; tokens_RparT])) (OPTION_BIND (ptree_Exprlist
                    gram_nElist2 el2) (\es.
                SOME (ast_Con NONE es)))
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEmult then
          match subs with
            [t1; opt; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                gram_nEmult t1) (\
              // s will be *, /, div, or mod
              a1. OPTION_BIND (cmlPtreeConversion_ptree_Op opt) (\a_op.
                  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEapp t2)
                  (\a2.
              SOME (cmlPtreeConversion_mk_binop a_op a1 a2))))
          | [t] -> cmlPtreeConversion_ptree_Expr gram_nEapp t
          | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEadd then
          match subs with
              [t1; opt; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nEadd t1) (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Op
                  opt) (\a_op. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nEmult t2) (\a2.
                SOME (cmlPtreeConversion_mk_binop a_op a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nEmult t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nElistop then
          match subs with
              [t1; opt; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nEadd t1) (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Op
                  opt) (\a_op. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nElistop t2) (\a2.
                SOME (cmlPtreeConversion_mk_binop a_op a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nEadd t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nErel then
          match subs with
              [t1; opt; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nErel t1) (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Op
                  opt) (\a_op. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nElistop t2) (\a2.
                SOME (cmlPtreeConversion_mk_binop a_op a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nElistop t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEcomp then
          match subs with
              [t1; opt; t2] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                  gram_nEcomp t1) (\a1. OPTION_BIND
                  (cmlPtreeConversion_ptree_Op opt) (\a_op. OPTION_BIND
                  (cmlPtreeConversion_ptree_Expr gram_nErel t2) (\a2.
                SOME (cmlPtreeConversion_mk_binop a_op a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nErel t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEbefore then
          match subs with
            [t1; opt; t2] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                  opt (tokens_AlphaT (implode "before")))) (OPTION_BIND
                  (cmlPtreeConversion_ptree_Expr gram_nEbefore t1) (\a1.
                  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEcomp t2)
                  (\a2.
              SOME (cmlPtreeConversion_mk_binop (Short (implode "before"))
                  a1 a2))))
          | [t] -> cmlPtreeConversion_ptree_Expr gram_nEcomp t
          | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEtyped then
          match subs with
            [e_pt; colon; ty_pt] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                  colon tokens_ColonT)) (OPTION_BIND
                  (cmlPtreeConversion_ptree_Expr gram_nEbefore e_pt) (\e.
                  OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType ty_pt)
                  (\ty.
              SOME (ast_Tannot e ty))))
          | [t] -> cmlPtreeConversion_ptree_Expr gram_nEbefore t
          | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nElogicAND then
          match subs with
              [t1; andt; t2] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck andt tokens_AndalsoT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicAND
                    t1) (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                    gram_nEtyped t2) (\a2.
                SOME (ast_Log Andalso a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nEtyped t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nElogicOR then
          match subs with
              [t1; ort; t2] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck ort tokens_OrelseT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
                    t1) (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                    gram_nElogicAND t2) (\a2.
                SOME (ast_Log Orelse a1 a2))))
            | [t] -> cmlPtreeConversion_ptree_Expr gram_nElogicAND t
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nEhandle then
          match subs with
              [pt] -> cmlPtreeConversion_ptree_Expr gram_nElogicOR pt
            | [e1pt; handlet; ent] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck handlet tokens_HandleT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
                    e1pt) (\e. OPTION_BIND (ptree_PEs ent) (\pes.
                SOME (ast_Handle e pes))))
            | _ -> NONE
        else if nt = (INL:MMLnonT->MMLnonT+num) gram_nE then
          match subs with [t] -> cmlPtreeConversion_ptree_Expr
              gram_nEhandle t
            | [raiset; ept] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck raiset tokens_RaiseT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE ept)
                    (\e.
                SOME (ast_Raise e)))
            | [fnt; pnt; arrowt; ent] -> OPTION_CHOICE (
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt; arrowt]
                    [tokens_FnT; tokens_DarrowT])) (OPTION_BIND
                    (cmlPtreeConversion_ptree_Pattern gram_nPattern pnt) (\p.
                    OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE ent)
                    (\e.
                SOME (mkFun p e))))) (
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fnt; arrowt]
                    [tokens_CaseT; tokens_OfT])) (OPTION_BIND
                    (cmlPtreeConversion_ptree_Expr gram_nE pnt) (\e.
                    OPTION_BIND (ptree_PEs ent) (\pes.
                SOME (ast_Mat e pes)))))
            | [ift; g; thent; te; elset; ee] ->
                OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [ift; thent;
                    elset] [tokens_IfT; tokens_ThenT; tokens_ElseT]))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE g)
                    (\a1. OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
                    te) (\a2. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                    gram_nE ee) (\a3.
                SOME (ast_If a1 a2 a3)))))
            | _ -> NONE
        else NONE
      else NONE) (\e.
      SOME (bind_loc e loc))) /\
   (ptree_Exprlist nm ast =
         match ast with
             Lf _ -> NONE
           | Nd (nt,_) subs ->
             if nt = (INL:MMLnonT->MMLnonT+num) gram_nElist1 then
               match subs with
                   [sing] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
                       gram_nE sing) (\e. SOME [e])
                 | [e; ct; el1] ->
                     OPTION_IGNORE_BIND (OPTION_GUARD
                         (cmlPtreeConversion_tokcheck ct tokens_CommaT))
                         (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e)
                         (\front. OPTION_BIND (ptree_Exprlist gram_nElist1 el1)
                         (\back.
                     SOME (CONS front back))))
                 | _ -> NONE
             else if nt = (INL:MMLnonT->MMLnonT+num) gram_nElist2 then
               match subs with
                   [e; ct; el1] ->
                     OPTION_IGNORE_BIND (OPTION_GUARD
                         (cmlPtreeConversion_tokcheck ct tokens_CommaT))
                         (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e)
                         (\front. OPTION_BIND (ptree_Exprlist gram_nElist1 el1)
                         (\back.
                     SOME (CONS front back))))
                 | _ -> NONE
             else NONE) /\
   (ptree_AndFDecls ast =
      (match ast with
          Lf _ -> NONE
        | Nd (nt,_) subs ->
          if nt = (INL:MMLnonT->MMLnonT+num) gram_nAndFDecls then
            match subs with
                [single] -> OPTION_BIND (ptree_FDecl single) (\fdec. SOME
                    ([fdec]))
              | [fdecspt; andt; fdecpt] ->
                  OPTION_IGNORE_BIND (OPTION_GUARD
                      (cmlPtreeConversion_tokcheck andt tokens_AndT))
                      (OPTION_BIND (ptree_AndFDecls fdecspt) (\fdecs.
                      OPTION_BIND (ptree_FDecl fdecpt) (\fdec.
                  SOME (APPEND fdecs [fdec]))))
              | _ -> NONE
          else NONE)) /\
   (ptree_FDecl ast =
        match ast with
            Lf _ -> NONE
          | Nd (nt,_) subs ->
            if nt = (INL:MMLnonT->MMLnonT+num) gram_nFDecl then
              match subs with
                  [fname_pt; pats_pt; eqt; body_pt] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck eqt tokens_EqualsT))
                        (OPTION_BIND (ptree_V fname_pt) (\fname. OPTION_BIND
                        (ptree_PbaseList1 pats_pt) (\ps. OPTION_BIND (oHD ps)
                        (\p1. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                        gram_nE body_pt) (\body0.
                    SOME (fname,dePat p1 (ITLIST mkFun (TL ps) body0)))))))
                | _ -> NONE
            else NONE) /\
   (ptree_LetDecs ptree =
        match ptree with
            Lf _ -> NONE
          | Nd (nt,_) args ->
            (if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nLetDecs) then NONE
            else match args with
                  [] -> SOME []
                | [ld_pt; lds_pt] ->
                  (if cmlPtreeConversion_tokcheck ld_pt tokens_SemicolonT
                      then ptree_LetDecs lds_pt
                  else OPTION_BIND (ptree_LetDec ld_pt) (\ld. OPTION_BIND
                      (ptree_LetDecs lds_pt) (\lds.
                      SOME (CONS ld lds))))
                | _ -> NONE)) /\
   (ptree_LetDec ptree =
        match ptree with
            Lf _ -> NONE
          | Nd (nt,_) args ->
            (if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nLetDec) then NONE
            else match args with
                  [funtok; andfdecls_pt] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD
                        (cmlPtreeConversion_tokcheck funtok tokens_FunT))
                        (OPTION_BIND (ptree_AndFDecls andfdecls_pt) (\fds.
                    SOME (INR fds)))
                | [valtok; p_pt; eqtok; e_pt] ->
                    OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok;
                        eqtok] [tokens_ValT; tokens_EqualsT])) (OPTION_BIND
                        (cmlPtreeConversion_ptree_Pattern gram_nPattern p_pt)
                        (\p. OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
                        e_pt) (\e.
                    SOME (INL (p,e)))))
                | _ -> NONE)) /\
   (ptree_PEs (Lf _) = (NONE:((ast_pat#ast_exp) list) option)) /\
   (ptree_PEs (Nd (nt,_) args) =
        ((if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nPEs) then NONE
        else match args with
              [pattern_pt; arrow_pt; pe_pt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck arrow_pt tokens_DarrowT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Pattern
                    gram_nPattern pattern_pt) (\pat. OPTION_BIND (ptree_PE
                    pe_pt) (\(e,pes).
                SOME (CONS (pat,e) pes))))
            | _ -> NONE):((ast_pat#ast_exp) list) option)) /\
   (ptree_PE (Lf _) = NONE) /\
   (ptree_PE (Nd (nt,_) args) =
         if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nPE) then NONE
         else match args with
               [eorraise_pt; pesfx_pt] -> OPTION_CHOICE (
                 OPTION_IGNORE_BIND (OPTION_GUARD
                     (cmlPtreeConversion_tokcheck eorraise_pt tokens_RaiseT))
                     (OPTION_BIND (ptree_PE pesfx_pt) (\(e,pes).
                 SOME (ast_Raise e,pes))))
               (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
                   eorraise_pt) (\e. OPTION_BIND (ptree_PEsfx pesfx_pt)
                   (\(handlep,pes).
                 SOME (if handlep then (ast_Handle e pes,[])
                       else (e,pes)))))
             | [fncase_tok; epat_pt; arrowof_tok; last_pt] -> OPTION_CHOICE
                 (
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok;
                     arrowof_tok] [tokens_FnT; tokens_DarrowT])) (OPTION_BIND
                     (cmlPtreeConversion_ptree_Pattern gram_nPattern epat_pt)
                     (\pat. OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
                     last_pt) (\e.
                 SOME (mkFun pat e,[])))))
               (
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [fncase_tok;
                     arrowof_tok] [tokens_CaseT; tokens_OfT])) (OPTION_BIND
                     (cmlPtreeConversion_ptree_Expr gram_nE epat_pt) (\e.
                     OPTION_BIND (ptree_PEs last_pt) (\pes.
                 SOME (ast_Mat e pes,[])))))
             | [iftok; ge_pt; thentok; then_pt; elsetok; else_pt] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [iftok;
                     thentok; elsetok] [tokens_IfT; tokens_ThenT;
                     tokens_ElseT])) (OPTION_BIND
                     (cmlPtreeConversion_ptree_Expr gram_nE ge_pt) (\ge.
                     OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
                     then_pt) (\te. OPTION_BIND (ptree_PE else_pt) (\(ee,rest).
                 SOME (ast_If ge te ee,rest)))))
             | _ -> NONE) /\
   ((ptree_PEsfx (Lf _):(bool#(ast_pat#ast_exp) list) option) = NONE) /\
   (ptree_PEsfx (Nd (nt,_) args) =
         if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nPEsfx) then NONE
         else match args with
               [] -> SOME (F,[])
             | [handlebar_tok; pes_pt] -> OPTION_CHOICE (
                 OPTION_IGNORE_BIND (OPTION_GUARD
                     (cmlPtreeConversion_tokcheck handlebar_tok
                     tokens_HandleT)) (OPTION_BIND (ptree_PEs pes_pt) (\pes.
                 SOME (T,pes))))
               (
                 OPTION_IGNORE_BIND (OPTION_GUARD
                     (cmlPtreeConversion_tokcheck handlebar_tok tokens_BarT))
                     (OPTION_BIND (ptree_PEs pes_pt) (\pes.
                 SOME (F,pes))))
             | _ -> NONE) /\
   (ptree_Eseq (Lf _) = NONE) /\
   (ptree_Eseq (Nd (nt,_) args) =
        if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nEseq) then NONE
        else match args with
              [single] ->
              OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE single)
                  (\e.
                SOME [e])
            | [e_pt; semi; seq_pt] ->
                OPTION_IGNORE_BIND (OPTION_GUARD
                    (cmlPtreeConversion_tokcheck semi tokens_SemicolonT))
                    (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e_pt)
                    (\e. OPTION_BIND (ptree_Eseq seq_pt) (\seq.
                SOME (CONS e seq))))
            | _ -> NONE)`;;

(* [local] *)
let dumb1 = prove
 (`COND (p = q) t e = COND (q = p) t e`,
  CHEAT_TAC);;
(* [local] *)
let dumb2 = prove
 (`COND gd t NONE = OPTION_IGNORE_BIND (OPTION_GUARD gd) t`,
  CHEAT_TAC);;
(* HOL4 cmlPtreeConversionScript.sml:1259-1262: HOL4 computes this statement *)
(* [local] *)
let ptree_Expr_def' = prove
 (`(!(v0:(tokens_token,MMLnonT)grammar_symbol#locs) (ent:MMLnonT).
  cmlPtreeConversion_ptree_Expr ent (Lf v0) = NONE)
  /\ (!(subs:((tokens_token,MMLnonT,locs)parsetree) list) (nt:MMLnonT+num)
  (loc:locs) (ent:MMLnonT). cmlPtreeConversion_ptree_Expr ent (Nd (nt,loc)
  subs) = OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL ent))
  (if ent = gram_nEbase then (match subs with [] -> NONE | (CONS lpart v41)
  -> (match v41 with [] -> OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE
  (ptree_Eliteral lpart) (OPTION_BIND (ptree_FQV lpart)
  (\(s:(mlstring,mlstring)namespace_id). SOME (ast_Var s)))) (OPTION_BIND
  (ptree_ConstructorName lpart) (\(cname:(mlstring,mlstring)namespace_id).
  SOME (ast_Con (SOME cname) [])))) (cmlPtreeConversion_ptree_Expr
  gram_nEtuple lpart) | (CONS pt v81) -> (match v81 with [] -> (if tokcheckl
  [lpart; pt] [tokens_LparT; tokens_RparT] then SOME (ast_Con NONE []) else
  (if tokcheckl [lpart; pt] [tokens_LbrackT; tokens_RbrackT] then SOME
  (ast_Con (SOME (Short (implode "[]"))) []) else OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck lpart tokens_OpT)) (ptree_OpID
  pt))) | (CONS rpart v12) -> (match v12 with [] -> (if
  cmlPtreeConversion_tokcheck lpart tokens_LparT then OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck rpart tokens_RparT))
  (OPTION_BIND (ptree_Eseq pt) (\(eseq:ast_exp list). Eseq_encode eseq)) else
  OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [tokens_LbrackT;
  tokens_RbrackT])) (OPTION_BIND (ptree_Exprlist gram_nElist1 pt)
  (\(elist:ast_exp list). SOME (ITLIST (\(e:ast_exp) (acc:ast_exp). ast_Con
  (SOME (Short (implode "::"))) [e; acc]) elist (ast_Con (SOME (Short
  (implode "[]"))) []))))) | (CONS ept v16) -> (match v16 with [] -> NONE |
  (CONS endt v20) -> (match v20 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (tokcheckl [lpart; rpart; endt] [tokens_LetT; tokens_InT; tokens_EndT]))
  (OPTION_BIND (ptree_LetDecs pt)
  (\(letdecs:(ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list) list).
  OPTION_BIND (ptree_Eseq ept) (\(eseq:ast_exp list). OPTION_BIND
  (Eseq_encode eseq) (\(e:ast_exp). SOME (ITLIST
  (\(df:ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list) (acc:ast_exp).
  (match df with sum_INL v9 -> (match v9 with (p,e0) -> letFromPat p e0 acc)
  | sum_INR fds -> ast_Letrec fds acc)) letdecs e))))) | (CONS v231 v24) ->
  NONE)))))) else (if ent = gram_nEapp then (match subs with [] -> NONE |
  (CONS t1 v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr
  gram_nEbase t1 | (CONS t2 v7) -> (match v7 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEapp t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEbase t2) (\(a2:ast_exp). SOME
  (mkAst_App a1 a2))) | (CONS v10 v11) -> NONE))) else (if ent = gram_nEtuple
  then (match subs with [] -> NONE | (CONS lpart v3) -> (match v3 with [] ->
  NONE | (CONS el2 v7) -> (match v7 with [] -> NONE | (CONS rpart v11) ->
  (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart;
  rpart] [tokens_LparT; tokens_RparT])) (OPTION_BIND (ptree_Exprlist
  gram_nElist2 el2) (\(es:ast_exp list). SOME (ast_Con NONE es))) | (CONS v14
  v15) -> NONE)))) else (if ent = gram_nEmult then (match subs with [] ->
  NONE | (CONS t1 v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr
  gram_nEapp t1 | (CONS opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11)
  -> (match v11 with [] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nEmult t1) (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Op
  opt) (\(a_op:(mlstring,mlstring)namespace_id). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEapp t2) (\(a2:ast_exp). SOME
  (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nEadd then (match subs with [] -> NONE | (CONS t1 v3)
  -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nEmult t1 |
  (CONS opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11
  with [] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEadd t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Op opt)
  (\(a_op:(mlstring,mlstring)namespace_id). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEmult t2) (\(a2:ast_exp). SOME
  (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nElistop then (match subs with [] -> NONE | (CONS t1
  v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nEadd t1 |
  (CONS opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11
  with [] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEadd t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Op opt)
  (\(a_op:(mlstring,mlstring)namespace_id). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nElistop t2) (\(a2:ast_exp). SOME
  (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nErel then (match subs with [] -> NONE | (CONS t1 v3)
  -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nElistop t1 |
  (CONS opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11
  with [] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nErel t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Op opt)
  (\(a_op:(mlstring,mlstring)namespace_id). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nElistop t2) (\(a2:ast_exp). SOME
  (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nEcomp then (match subs with [] -> NONE | (CONS t1 v3)
  -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nErel t1 | (CONS
  opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11 with []
  -> OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEcomp t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Op opt)
  (\(a_op:(mlstring,mlstring)namespace_id). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nErel t2) (\(a2:ast_exp). SOME
  (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nEbefore then (match subs with [] -> NONE | (CONS t1
  v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nEcomp t1 |
  (CONS opt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
  opt (tokens_AlphaT (implode "before")))) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEbefore t1) (\(a1:ast_exp).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEcomp t2) (\(a2:ast_exp).
  SOME (cmlPtreeConversion_mk_binop (Short (implode "before")) a1 a2)))) |
  (CONS v14 v15) -> NONE)))) else (if ent = gram_nEtyped then (match subs
  with [] -> NONE | (CONS e_pt v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEbefore e_pt | (CONS colon v7) ->
  (match v7 with [] -> NONE | (CONS ty_pt v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck colon
  tokens_ColonT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEbefore
  e_pt) (\(e:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType
  ty_pt) (\(ty:ast_t). SOME (ast_Tannot e ty)))) | (CONS v14 v15) -> NONE))))
  else (if ent = gram_nElogicAND then (match subs with [] -> NONE | (CONS t1
  v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr gram_nEtyped t1 |
  (CONS andt v7) -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
  andt tokens_AndalsoT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicAND t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEtyped t2) (\(a2:ast_exp). SOME
  (ast_Log Andalso a1 a2)))) | (CONS v14 v15) -> NONE)))) else (if ent =
  gram_nElogicOR then (match subs with [] -> NONE | (CONS t1 v3) -> (match v3
  with [] -> cmlPtreeConversion_ptree_Expr gram_nElogicAND t1 | (CONS ort v7)
  -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck ort
  tokens_OrelseT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
  t1) (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicAND t2) (\(a2:ast_exp). SOME (ast_Log Orelse a1 a2)))) | (CONS
  v14 v15) -> NONE)))) else (if ent = gram_nEhandle then (match subs with []
  -> NONE | (CONS pt v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nElogicOR pt | (CONS handlet v7) ->
  (match v7 with [] -> NONE | (CONS ent' v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck handlet
  tokens_HandleT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
  pt) (\(e:ast_exp). OPTION_BIND (ptree_PEs ent') (\(pes:(ast_pat#ast_exp)
  list). SOME (ast_Handle e pes)))) | (CONS v14 v15) -> NONE)))) else
  OPTION_IGNORE_BIND (OPTION_GUARD (ent = gram_nE)) (match subs with [] ->
  NONE | (CONS t v3) -> (match v3 with [] -> cmlPtreeConversion_ptree_Expr
  gram_nEhandle t | (CONS ept v7) -> (match v7 with [] -> OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck t tokens_RaiseT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ept) (\(e:ast_exp). SOME (ast_Raise
  e))) | (CONS arrowt v11) -> (match v11 with [] -> NONE | (CONS ent' v15) ->
  (match v15 with [] -> OPTION_CHOICE (OPTION_IGNORE_BIND (OPTION_GUARD
  (tokcheckl [t; arrowt] [tokens_FnT; tokens_DarrowT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern ept) (\(p:ast_pat).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE ent') (\(e:ast_exp).
  SOME (mkFun p e))))) (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t;
  arrowt] [tokens_CaseT; tokens_OfT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ept) (\(e:ast_exp). OPTION_BIND
  (ptree_PEs ent') (\(pes:(ast_pat#ast_exp) list). SOME (ast_Mat e pes))))) |
  (CONS elset v19) -> (match v19 with [] -> NONE | (CONS ee1 v23) -> (match
  v23 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt;
  elset] [tokens_IfT; tokens_ThenT; tokens_ElseT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ept) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ent') (\(a2:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ee1) (\(a3:ast_exp). SOME (ast_If a1
  a2 a3))))) | (CONS v26 v27) -> NONE))))))))))))))))))))) (\(e:ast_exp).
  SOME (bind_loc e loc))) /\ (!(nm:MMLnonT)
  (ast:(tokens_token,MMLnonT,locs)parsetree). ptree_Exprlist nm ast =
  parsetree_CASE ast (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v13:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v13 with (nt,v51) -> (if nt = sum_INL gram_nElist1 then
  (match subs with [] -> NONE | (CONS sing v3) -> (match v3 with [] ->
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE sing) (\(e:ast_exp).
  SOME [e]) | (CONS ct v7) -> (match v7 with [] -> NONE | (CONS el1 v11) ->
  (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck ct tokens_CommaT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE sing) (\(front:ast_exp). OPTION_BIND
  (ptree_Exprlist gram_nElist1 el1) (\(back:ast_exp list). SOME (CONS front
  back)))) | (CONS v14 v15) -> NONE)))) else OPTION_IGNORE_BIND (OPTION_GUARD
  (nt = sum_INL gram_nElist2)) (match subs with [] -> NONE | (CONS e1 v3) ->
  (match v3 with [] -> NONE | (CONS ct v7) -> (match v7 with [] -> NONE |
  (CONS el1 v11) -> (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck ct tokens_CommaT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE e1) (\(front:ast_exp). OPTION_BIND
  (ptree_Exprlist gram_nElist1 el1) (\(back:ast_exp list). SOME (CONS front
  back)))) | (CONS v14 v15) -> NONE))))))))
  /\ (!(ast:(tokens_token,MMLnonT,locs)parsetree). ptree_AndFDecls ast =
  parsetree_CASE ast (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v13:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v13 with (nt,v51) -> OPTION_IGNORE_BIND (OPTION_GUARD (nt =
  sum_INL gram_nAndFDecls)) (match subs with [] -> NONE | (CONS single v3) ->
  (match v3 with [] -> OPTION_BIND (ptree_FDecl single)
  (\(fdec:mlstring#mlstring#ast_exp). SOME [fdec]) | (CONS andt v7) -> (match
  v7 with [] -> NONE | (CONS fdecpt v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck andt
  tokens_AndT)) (OPTION_BIND (ptree_AndFDecls single)
  (\(fdecs:(mlstring#mlstring#ast_exp) list). OPTION_BIND (ptree_FDecl
  fdecpt) (\(fdec:mlstring#mlstring#ast_exp). SOME (OPTION_CHOICE fdecs
  [fdec])))) | (CONS v14 v15) -> NONE)))))))
  /\ (!(ast:(tokens_token,MMLnonT,locs)parsetree). ptree_FDecl ast =
  parsetree_CASE ast (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v13:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v13 with (nt,v51) -> OPTION_IGNORE_BIND (OPTION_GUARD (nt =
  sum_INL gram_nFDecl)) (match subs with [] -> NONE | (CONS fname_pt v3) ->
  (match v3 with [] -> NONE | (CONS pats_pt v7) -> (match v7 with [] -> NONE
  | (CONS eqt v11) -> (match v11 with [] -> NONE | (CONS body_pt v15) ->
  (match v15 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck eqt tokens_EqualsT)) (OPTION_BIND (ptree_V
  fname_pt) (\(fname:mlstring). OPTION_BIND (ptree_PbaseList1 pats_pt)
  (\(ps:ast_pat list). OPTION_BIND (oHD ps) (\(p1:ast_pat). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE body_pt) (\(body0:ast_exp). SOME
  (fname,dePat p1 (ITLIST mkFun (TL ps) body0))))))) | (CONS v18 v19) ->
  NONE)))))))) /\ (!(ptree:(tokens_token,MMLnonT,locs)parsetree).
  ptree_LetDecs ptree = parsetree_CASE ptree
  (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v13:(MMLnonT+num)#locs) (args:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v13 with (nt,v51) -> (if ~(nt = sum_INL gram_nLetDecs) then
  NONE else (match args with [] -> SOME [] | (CONS ld_pt v3) -> (match v3
  with [] -> NONE | (CONS lds_pt v7) -> (match v7 with [] -> (if
  cmlPtreeConversion_tokcheck ld_pt tokens_SemicolonT then ptree_LetDecs
  lds_pt else OPTION_BIND (ptree_LetDec ld_pt)
  (\(ld:ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list). OPTION_BIND
  (ptree_LetDecs lds_pt) (\(lds:(ast_pat#ast_exp+(mlstring#mlstring#ast_exp)
  list) list). SOME (CONS ld lds)))) | (CONS v10 v11) -> NONE)))))))
  /\ (!(ptree:(tokens_token,MMLnonT,locs)parsetree). ptree_LetDec ptree =
  parsetree_CASE ptree (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v13:(MMLnonT+num)#locs) (args:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v13 with (nt,v51) -> (if ~(nt = sum_INL gram_nLetDec) then
  NONE else (match args with [] -> NONE | (CONS funtok v3) -> (match v3 with
  [] -> NONE | (CONS andfdecls_pt v7) -> (match v7 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck funtok
  tokens_FunT)) (OPTION_BIND (ptree_AndFDecls andfdecls_pt)
  (\(fds:(mlstring#mlstring#ast_exp) list). SOME (sum_INR fds))) | (CONS
  eqtok v11) -> (match v11 with [] -> NONE | (CONS e_pt v15) -> (match v15
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [funtok; eqtok]
  [tokens_ValT; tokens_EqualsT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern andfdecls_pt)
  (\(p:ast_pat). OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e_pt)
  (\(e:ast_exp). SOME (sum_INL (p,e))))) | (CONS v18 v19) -> NONE)))))))))
  /\ (!(v1:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PEs (Lf v1) =
  NONE) /\ (!(v2:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PEs (Nd (nt,v2)
  args) = (if ~(nt = sum_INL gram_nPEs) then NONE else (match args with [] ->
  NONE | (CONS pattern_pt v3) -> (match v3 with [] -> NONE | (CONS arrow_pt
  v7) -> (match v7 with [] -> NONE | (CONS pe_pt v11) -> (match v11 with []
  -> OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck arrow_pt
  tokens_DarrowT)) (OPTION_BIND (cmlPtreeConversion_ptree_Pattern
  gram_nPattern pattern_pt) (\(pat:ast_pat). OPTION_BIND (ptree_PE pe_pt)
  (\((e:ast_exp),(pes:(ast_pat#ast_exp) list)). SOME (CONS (pat,e) pes)))) |
  (CONS v14 v15) -> NONE))))))
  /\ (!(v31:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PE (Lf v31) =
  NONE) /\ (!(v4:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PE (Nd (nt,v4)
  args) = (if ~(nt = sum_INL gram_nPE) then NONE else (match args with [] ->
  NONE | (CONS eorraise_pt v3) -> (match v3 with [] -> NONE | (CONS pesfx_pt
  v7) -> (match v7 with [] -> OPTION_CHOICE (OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck eorraise_pt tokens_RaiseT)) (OPTION_BIND
  (ptree_PE pesfx_pt) (\((e:ast_exp),(pes:(ast_pat#ast_exp) list)). SOME
  (ast_Raise e,pes)))) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicOR eorraise_pt) (\(e:ast_exp). OPTION_BIND (ptree_PEsfx
  pesfx_pt) (\((handlep:bool),(pes:(ast_pat#ast_exp) list)). SOME (if handlep
  then (ast_Handle e pes,[]) else (e,pes))))) | (CONS arrowof_tok v11) ->
  (match v11 with [] -> NONE | (CONS last_pt v15) -> (match v15 with [] ->
  OPTION_CHOICE (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt;
  arrowof_tok] [tokens_FnT; tokens_DarrowT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern pesfx_pt) (\(pat:ast_pat).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE last_pt) (\(e:ast_exp).
  SOME (mkFun pat e,[]))))) (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl
  [eorraise_pt; arrowof_tok] [tokens_CaseT; tokens_OfT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE pesfx_pt) (\(e:ast_exp). OPTION_BIND
  (ptree_PEs last_pt) (\(pes:(ast_pat#ast_exp) list). SOME (ast_Mat e
  pes,[]))))) | (CONS elsetok v19) -> (match v19 with [] -> NONE | (CONS
  else_pt v23) -> (match v23 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (tokcheckl [eorraise_pt; arrowof_tok; elsetok] [tokens_IfT; tokens_ThenT;
  tokens_ElseT])) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
  pesfx_pt) (\(ge:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE last_pt) (\(te:ast_exp). OPTION_BIND (ptree_PE else_pt)
  (\((ee:ast_exp),(rest:(ast_pat#ast_exp) list)). SOME (ast_If ge te
  ee,rest))))) | (CONS v26 v27) -> NONE)))))))))
  /\ (!(v5:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PEsfx (Lf v5) =
  NONE) /\ (!(v6:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PEsfx (Nd (nt,v6)
  args) = (if ~(nt = sum_INL gram_nPEsfx) then NONE else (match args with []
  -> SOME (F,[]) | (CONS handlebar_tok v3) -> (match v3 with [] -> NONE |
  (CONS pes_pt v7) -> (match v7 with [] -> OPTION_CHOICE (OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck handlebar_tok tokens_HandleT))
  (OPTION_BIND (ptree_PEs pes_pt) (\(pes:(ast_pat#ast_exp) list). SOME
  (T,pes)))) (OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
  handlebar_tok tokens_BarT)) (OPTION_BIND (ptree_PEs pes_pt)
  (\(pes:(ast_pat#ast_exp) list). SOME (F,pes)))) | (CONS v10 v11) ->
  NONE))))) /\ (!(v71:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_Eseq
  (Lf v71) = NONE) /\ (!(v8:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_Eseq (Nd (nt,v8)
  args) = (if ~(nt = sum_INL gram_nEseq) then NONE else (match args with []
  -> NONE | (CONS single v3) -> (match v3 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE single) (\(e:ast_exp). SOME [e]) |
  (CONS semi v7) -> (match v7 with [] -> NONE | (CONS seq_pt v11) -> (match
  v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck semi tokens_SemicolonT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE single) (\(e:ast_exp). OPTION_BIND
  (ptree_Eseq seq_pt) (\(seq:ast_exp list). SOME (CONS e seq)))) | (CONS v14
  v15) -> NONE))))))`,
  CHEAT_TAC);;

(* HOL4 cmlPtreeConversionScript.sml:1264-1271: HOL4 computes this statement *)
(* [compute] *)
let ptree_Expr_pevaled = prove
 (`(cmlPtreeConversion_ptree_Expr gram_nEbase (Lf
  (l1:(tokens_token,MMLnonT)grammar_symbol#locs)) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEbase (Nd
  ((nt:MMLnonT+num),(l:locs)) (args:((tokens_token,MMLnonT,locs)parsetree)
  list)) = OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL
  gram_nEbase)) (match args with [] -> NONE | (CONS lpart v4) -> (match v4
  with [] -> OPTION_CHOICE (OPTION_CHOICE (OPTION_CHOICE (ptree_Eliteral
  lpart) (OPTION_BIND (ptree_FQV lpart)
  (\(s:(mlstring,mlstring)namespace_id). SOME (ast_Var s)))) (OPTION_BIND
  (ptree_ConstructorName lpart) (\(cname:(mlstring,mlstring)namespace_id).
  SOME (ast_Con (SOME cname) [])))) (cmlPtreeConversion_ptree_Expr
  gram_nEtuple lpart) | (CONS pt v8) -> (match v8 with [] -> (if tokcheckl
  [lpart; pt] [tokens_LparT; tokens_RparT] then SOME (ast_Con NONE []) else
  (if tokcheckl [lpart; pt] [tokens_LbrackT; tokens_RbrackT] then SOME
  (ast_Con (SOME (Short (implode "[]"))) []) else OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck lpart tokens_OpT)) (ptree_OpID
  pt))) | (CONS rpart v12) -> (match v12 with [] -> (if
  cmlPtreeConversion_tokcheck lpart tokens_LparT then OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck rpart tokens_RparT))
  (OPTION_BIND (ptree_Eseq pt) (\(eseq:ast_exp list). Eseq_encode eseq)) else
  OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart] [tokens_LbrackT;
  tokens_RbrackT])) (OPTION_BIND (ptree_Exprlist gram_nElist1 pt)
  (\(elist:ast_exp list). SOME (ITLIST (\(e:ast_exp) (acc:ast_exp). ast_Con
  (SOME (Short (implode "::"))) [e; acc]) elist (ast_Con (SOME (Short
  (implode "[]"))) []))))) | (CONS ept v16) -> (match v16 with [] -> NONE |
  (CONS endt v20) -> (match v20 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (tokcheckl [lpart; rpart; endt] [tokens_LetT; tokens_InT; tokens_EndT]))
  (OPTION_BIND (ptree_LetDecs pt)
  (\(letdecs:(ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list) list).
  OPTION_BIND (ptree_Eseq ept) (\(eseq:ast_exp list). OPTION_BIND
  (Eseq_encode eseq) (\(e:ast_exp). SOME (ITLIST
  (\(df:ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list) (acc:ast_exp).
  (match df with sum_INL v -> (match v with (p,e0) -> letFromPat p e0 acc) |
  sum_INR fds -> ast_Letrec fds acc)) letdecs e))))) | (CONS v231 v24) ->
  NONE))))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEtuple (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEtuple (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEtuple))
  (match args with [] -> NONE | (CONS lpart v3) -> (match v3 with [] -> NONE
  | (CONS el2 v7) -> (match v7 with [] -> NONE | (CONS rpart v11) -> (match
  v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [lpart; rpart]
  [tokens_LparT; tokens_RparT])) (OPTION_BIND (ptree_Exprlist gram_nElist2
  el2) (\(es:ast_exp list). SOME (ast_Con NONE es))) | (CONS v14 v15) ->
  NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nElist2 (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nElist2 (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nElist2))
  NONE) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nElist1 (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nElist1 (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nElist1))
  NONE) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEapp (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEapp (Nd (nt,l) args) = OPTION_BIND
  (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEapp)) (match args
  with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEbase t1 | (CONS t2 v7) -> (match v7
  with [] -> OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEapp t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEbase t2)
  (\(a2:ast_exp). SOME (mkAst_App a1 a2))) | (CONS v10 v11) -> NONE))))
  (\(e:ast_exp). SOME (bind_loc e l))) /\ (cmlPtreeConversion_ptree_Expr
  gram_nEmult (Lf l1) = NONE /\ cmlPtreeConversion_ptree_Expr gram_nEmult (Nd
  (nt,l) args) = OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL
  gram_nEmult)) (match args with [] -> NONE | (CONS t1 v3) -> (match v3 with
  [] -> cmlPtreeConversion_ptree_Expr gram_nEapp t1 | (CONS opt v7) -> (match
  v7 with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEmult t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Op opt) (\(a_op:(mlstring,mlstring)namespace_id).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEapp t2) (\(a2:ast_exp).
  SOME (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) ->
  NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEadd (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEadd (Nd (nt,l) args) = OPTION_BIND
  (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEadd)) (match args
  with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEmult t1 | (CONS opt v7) -> (match v7
  with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEadd t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Op opt) (\(a_op:(mlstring,mlstring)namespace_id).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEmult t2) (\(a2:ast_exp).
  SOME (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) ->
  NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nElistop (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nElistop (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nElistop))
  (match args with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEadd t1 | (CONS opt v7) -> (match v7
  with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEadd t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Op opt) (\(a_op:(mlstring,mlstring)namespace_id).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElistop t2)
  (\(a2:ast_exp). SOME (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS
  v14 v15) -> NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nErel (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nErel (Nd (nt,l) args) = OPTION_BIND
  (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nErel)) (match args
  with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nElistop t1 | (CONS opt v7) -> (match v7
  with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nErel t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Op opt) (\(a_op:(mlstring,mlstring)namespace_id).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElistop t2)
  (\(a2:ast_exp). SOME (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS
  v14 v15) -> NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEcomp (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEcomp (Nd (nt,l) args) = OPTION_BIND
  (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEcomp)) (match args
  with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nErel t1 | (CONS opt v7) -> (match v7
  with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEcomp t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Op opt) (\(a_op:(mlstring,mlstring)namespace_id).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nErel t2) (\(a2:ast_exp).
  SOME (cmlPtreeConversion_mk_binop a_op a1 a2)))) | (CONS v14 v15) ->
  NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEbefore (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEbefore (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEbefore))
  (match args with [] -> NONE | (CONS t1 v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEcomp t1 | (CONS opt v7) -> (match v7
  with [] -> NONE | (CONS t2 v11) -> (match v11 with [] -> OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck opt (tokens_AlphaT (implode
  "before")))) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEbefore t1)
  (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEcomp t2)
  (\(a2:ast_exp). SOME (cmlPtreeConversion_mk_binop (Short (implode
  "before")) a1 a2)))) | (CONS v14 v15) -> NONE))))) (\(e:ast_exp). SOME
  (bind_loc e l))) /\ (cmlPtreeConversion_ptree_Expr gram_nEtyped (Lf l1) =
  NONE /\ cmlPtreeConversion_ptree_Expr gram_nEtyped (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEtyped))
  (match args with [] -> NONE | (CONS e_pt v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEbefore e_pt | (CONS colon v7) ->
  (match v7 with [] -> NONE | (CONS ty_pt v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck colon
  tokens_ColonT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nEbefore
  e_pt) (\(e:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Type gram_nType
  ty_pt) (\(ty:ast_t). SOME (ast_Tannot e ty)))) | (CONS v14 v15) ->
  NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nElogicAND (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nElogicAND (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL
  gram_nElogicAND)) (match args with [] -> NONE | (CONS t1 v3) -> (match v3
  with [] -> cmlPtreeConversion_ptree_Expr gram_nEtyped t1 | (CONS andt v7)
  -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck andt
  tokens_AndalsoT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicAND t1) (\(a1:ast_exp). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nEtyped t2) (\(a2:ast_exp). SOME
  (ast_Log Andalso a1 a2)))) | (CONS v14 v15) -> NONE))))) (\(e:ast_exp).
  SOME (bind_loc e l))) /\ (cmlPtreeConversion_ptree_Expr gram_nElogicOR (Lf
  l1) = NONE /\ cmlPtreeConversion_ptree_Expr gram_nElogicOR (Nd (nt,l) args)
  = OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL
  gram_nElogicOR)) (match args with [] -> NONE | (CONS t1 v3) -> (match v3
  with [] -> cmlPtreeConversion_ptree_Expr gram_nElogicAND t1 | (CONS ort v7)
  -> (match v7 with [] -> NONE | (CONS t2 v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck ort
  tokens_OrelseT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
  t1) (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicAND t2) (\(a2:ast_exp). SOME (ast_Log Orelse a1 a2)))) | (CONS
  v14 v15) -> NONE))))) (\(e:ast_exp). SOME (bind_loc e l)))
  /\ (cmlPtreeConversion_ptree_Expr gram_nEhandle (Lf l1) = NONE
  /\ cmlPtreeConversion_ptree_Expr gram_nEhandle (Nd (nt,l) args) =
  OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL gram_nEhandle))
  (match args with [] -> NONE | (CONS pt v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nElogicOR pt | (CONS handlet v7) ->
  (match v7 with [] -> NONE | (CONS ent' v11) -> (match v11 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck handlet
  tokens_HandleT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nElogicOR
  pt) (\(e:ast_exp). OPTION_BIND (ptree_PEs ent') (\(pes:(ast_pat#ast_exp)
  list). SOME (ast_Handle e pes)))) | (CONS v14 v15) -> NONE)))))
  (\(e:ast_exp). SOME (bind_loc e l))) /\ cmlPtreeConversion_ptree_Expr
  gram_nE (Lf l1) = NONE /\ cmlPtreeConversion_ptree_Expr gram_nE (Nd (nt,l)
  args) = OPTION_BIND (OPTION_IGNORE_BIND (OPTION_GUARD (nt = sum_INL
  gram_nE)) (match args with [] -> NONE | (CONS t v3) -> (match v3 with [] ->
  cmlPtreeConversion_ptree_Expr gram_nEhandle t | (CONS ept v7) -> (match v7
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck t
  tokens_RaiseT)) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE ept)
  (\(e:ast_exp). SOME (ast_Raise e))) | (CONS arrowt v11) -> (match v11 with
  [] -> NONE | (CONS ent' v15) -> (match v15 with [] -> OPTION_CHOICE
  (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt] [tokens_FnT;
  tokens_DarrowT])) (OPTION_BIND (cmlPtreeConversion_ptree_Pattern
  gram_nPattern ept) (\(p:ast_pat). OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE ent') (\(e:ast_exp). SOME (mkFun p
  e))))) (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt]
  [tokens_CaseT; tokens_OfT])) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE ept) (\(e:ast_exp). OPTION_BIND (ptree_PEs ent')
  (\(pes:(ast_pat#ast_exp) list). SOME (ast_Mat e pes))))) | (CONS elset v19)
  -> (match v19 with [] -> NONE | (CONS ee v23) -> (match v23 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [t; arrowt; elset] [tokens_IfT;
  tokens_ThenT; tokens_ElseT])) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE ept) (\(a1:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE ent') (\(a2:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE ee) (\(a3:ast_exp). SOME (ast_If a1 a2 a3))))) | (CONS v26 v27) ->
  NONE)))))))) (\(e:ast_exp). SOME (bind_loc e l))`,
  CHEAT_TAC);;

(* HOL4 cmlPtreeConversionScript.sml:1273-1274: HOL4 computes this statement *)
(* [compute] *)
let ptree_Expr_others = prove
 (`(!(nm:MMLnonT) (ast:(tokens_token,MMLnonT,locs)parsetree). ptree_Exprlist
  nm ast = parsetree_CASE ast
  (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v12:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v12 with (nt,v51) -> (if nt = sum_INL gram_nElist1 then
  (match subs with [] -> NONE | (CONS sing v3) -> (match v3 with [] ->
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE sing) (\(e:ast_exp).
  SOME [e]) | (CONS ct v7) -> (match v7 with [] -> NONE | (CONS el1 v11) ->
  (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck ct tokens_CommaT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE sing) (\(front:ast_exp). OPTION_BIND
  (ptree_Exprlist gram_nElist1 el1) (\(back:ast_exp list). SOME (CONS front
  back)))) | (CONS v14 v15) -> NONE)))) else (if nt = sum_INL gram_nElist2
  then (match subs with [] -> NONE | (CONS e1 v3) -> (match v3 with [] ->
  NONE | (CONS ct v7) -> (match v7 with [] -> NONE | (CONS el1 v11) -> (match
  v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck ct tokens_CommaT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE e1) (\(front:ast_exp). OPTION_BIND
  (ptree_Exprlist gram_nElist1 el1) (\(back:ast_exp list). SOME (CONS front
  back)))) | (CONS v14 v15) -> NONE)))) else NONE)))))
  /\ (!(ast:(tokens_token,MMLnonT,locs)parsetree). ptree_AndFDecls ast =
  parsetree_CASE ast (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v12:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v12 with (nt,v51) -> (if nt = sum_INL gram_nAndFDecls then
  (match subs with [] -> NONE | (CONS single v3) -> (match v3 with [] ->
  OPTION_BIND (ptree_FDecl single) (\(fdec:mlstring#mlstring#ast_exp). SOME
  [fdec]) | (CONS andt v7) -> (match v7 with [] -> NONE | (CONS fdecpt v11)
  -> (match v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck andt tokens_AndT)) (OPTION_BIND
  (ptree_AndFDecls single) (\(fdecs:(mlstring#mlstring#ast_exp) list).
  OPTION_BIND (ptree_FDecl fdecpt) (\(fdec:mlstring#mlstring#ast_exp). SOME
  (OPTION_CHOICE fdecs [fdec])))) | (CONS v14 v15) -> NONE)))) else NONE))))
  /\ (!(ast:(tokens_token,MMLnonT,locs)parsetree). ptree_FDecl ast =
  parsetree_CASE ast (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v12:(MMLnonT+num)#locs) (subs:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v12 with (nt,v51) -> (if nt = sum_INL gram_nFDecl then (match
  subs with [] -> NONE | (CONS fname_pt v3) -> (match v3 with [] -> NONE |
  (CONS pats_pt v7) -> (match v7 with [] -> NONE | (CONS eqt v11) -> (match
  v11 with [] -> NONE | (CONS body_pt v15) -> (match v15 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck eqt
  tokens_EqualsT)) (OPTION_BIND (ptree_V fname_pt) (\(fname:mlstring).
  OPTION_BIND (ptree_PbaseList1 pats_pt) (\(ps:ast_pat list). OPTION_BIND
  (oHD ps) (\(p1:ast_pat). OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
  body_pt) (\(body0:ast_exp). SOME (fname,dePat p1 (ITLIST mkFun (TL ps)
  body0))))))) | (CONS v18 v19) -> NONE))))) else NONE))))
  /\ (!(ptree:(tokens_token,MMLnonT,locs)parsetree). ptree_LetDecs ptree =
  parsetree_CASE ptree (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v12:(MMLnonT+num)#locs) (args:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v12 with (nt,v51) -> (if ~(nt = sum_INL gram_nLetDecs) then
  NONE else (match args with [] -> SOME [] | (CONS ld_pt v3) -> (match v3
  with [] -> NONE | (CONS lds_pt v7) -> (match v7 with [] -> (if
  cmlPtreeConversion_tokcheck ld_pt tokens_SemicolonT then ptree_LetDecs
  lds_pt else OPTION_BIND (ptree_LetDec ld_pt)
  (\(ld:ast_pat#ast_exp+(mlstring#mlstring#ast_exp) list). OPTION_BIND
  (ptree_LetDecs lds_pt) (\(lds:(ast_pat#ast_exp+(mlstring#mlstring#ast_exp)
  list) list). SOME (CONS ld lds)))) | (CONS v10 v11) -> NONE)))))))
  /\ (!(ptree:(tokens_token,MMLnonT,locs)parsetree). ptree_LetDec ptree =
  parsetree_CASE ptree (\(v:(tokens_token,MMLnonT)grammar_symbol#locs). NONE)
  (\(v12:(MMLnonT+num)#locs) (args:((tokens_token,MMLnonT,locs)parsetree)
  list). (match v12 with (nt,v51) -> (if ~(nt = sum_INL gram_nLetDec) then
  NONE else (match args with [] -> NONE | (CONS funtok v3) -> (match v3 with
  [] -> NONE | (CONS andfdecls_pt v7) -> (match v7 with [] ->
  OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck funtok
  tokens_FunT)) (OPTION_BIND (ptree_AndFDecls andfdecls_pt)
  (\(fds:(mlstring#mlstring#ast_exp) list). SOME (sum_INR fds))) | (CONS
  eqtok v11) -> (match v11 with [] -> NONE | (CONS e_pt v15) -> (match v15
  with [] -> OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [funtok; eqtok]
  [tokens_ValT; tokens_EqualsT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern andfdecls_pt)
  (\(p:ast_pat). OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e_pt)
  (\(e:ast_exp). SOME (sum_INL (p,e))))) | (CONS v18 v19) -> NONE)))))))))
  /\ (!(v1:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PEs (Lf v1) =
  NONE) /\ (!(v2:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PEs (Nd (nt,v2)
  args) = (if ~(nt = sum_INL gram_nPEs) then NONE else (match args with [] ->
  NONE | (CONS pattern_pt v3) -> (match v3 with [] -> NONE | (CONS arrow_pt
  v7) -> (match v7 with [] -> NONE | (CONS pe_pt v11) -> (match v11 with []
  -> OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck arrow_pt
  tokens_DarrowT)) (OPTION_BIND (cmlPtreeConversion_ptree_Pattern
  gram_nPattern pattern_pt) (\(pat:ast_pat). OPTION_BIND (ptree_PE pe_pt)
  (\((e:ast_exp),(pes:(ast_pat#ast_exp) list)). SOME (CONS (pat,e) pes)))) |
  (CONS v14 v15) -> NONE))))))
  /\ (!(v31:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PE (Lf v31) =
  NONE) /\ (!(v4:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PE (Nd (nt,v4)
  args) = (if ~(nt = sum_INL gram_nPE) then NONE else (match args with [] ->
  NONE | (CONS eorraise_pt v3) -> (match v3 with [] -> NONE | (CONS pesfx_pt
  v7) -> (match v7 with [] -> OPTION_CHOICE (OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck eorraise_pt tokens_RaiseT)) (OPTION_BIND
  (ptree_PE pesfx_pt) (\((e:ast_exp),(pes:(ast_pat#ast_exp) list)). SOME
  (ast_Raise e,pes)))) (OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nElogicOR eorraise_pt) (\(e:ast_exp). OPTION_BIND (ptree_PEsfx
  pesfx_pt) (\((handlep:bool),(pes:(ast_pat#ast_exp) list)). SOME (if handlep
  then (ast_Handle e pes,[]) else (e,pes))))) | (CONS arrowof_tok v11) ->
  (match v11 with [] -> NONE | (CONS last_pt v15) -> (match v15 with [] ->
  OPTION_CHOICE (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [eorraise_pt;
  arrowof_tok] [tokens_FnT; tokens_DarrowT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Pattern gram_nPattern pesfx_pt) (\(pat:ast_pat).
  OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE last_pt) (\(e:ast_exp).
  SOME (mkFun pat e,[]))))) (OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl
  [eorraise_pt; arrowof_tok] [tokens_CaseT; tokens_OfT])) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE pesfx_pt) (\(e:ast_exp). OPTION_BIND
  (ptree_PEs last_pt) (\(pes:(ast_pat#ast_exp) list). SOME (ast_Mat e
  pes,[]))))) | (CONS elsetok v19) -> (match v19 with [] -> NONE | (CONS
  else_pt v23) -> (match v23 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (tokcheckl [eorraise_pt; arrowof_tok; elsetok] [tokens_IfT; tokens_ThenT;
  tokens_ElseT])) (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE
  pesfx_pt) (\(ge:ast_exp). OPTION_BIND (cmlPtreeConversion_ptree_Expr
  gram_nE last_pt) (\(te:ast_exp). OPTION_BIND (ptree_PE else_pt)
  (\((ee:ast_exp),(rest:(ast_pat#ast_exp) list)). SOME (ast_If ge te
  ee,rest))))) | (CONS v26 v27) -> NONE)))))))))
  /\ (!(v5:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_PEsfx (Lf v5) =
  NONE) /\ (!(v6:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_PEsfx (Nd (nt,v6)
  args) = (if ~(nt = sum_INL gram_nPEsfx) then NONE else (match args with []
  -> SOME (F,[]) | (CONS handlebar_tok v3) -> (match v3 with [] -> NONE |
  (CONS pes_pt v7) -> (match v7 with [] -> OPTION_CHOICE (OPTION_IGNORE_BIND
  (OPTION_GUARD (cmlPtreeConversion_tokcheck handlebar_tok tokens_HandleT))
  (OPTION_BIND (ptree_PEs pes_pt) (\(pes:(ast_pat#ast_exp) list). SOME
  (T,pes)))) (OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
  handlebar_tok tokens_BarT)) (OPTION_BIND (ptree_PEs pes_pt)
  (\(pes:(ast_pat#ast_exp) list). SOME (F,pes)))) | (CONS v10 v11) ->
  NONE))))) /\ (!(v71:(tokens_token,MMLnonT)grammar_symbol#locs). ptree_Eseq
  (Lf v71) = NONE) /\ (!(v8:locs) (nt:MMLnonT+num)
  (args:((tokens_token,MMLnonT,locs)parsetree) list). ptree_Eseq (Nd (nt,v8)
  args) = (if ~(nt = sum_INL gram_nEseq) then NONE else (match args with []
  -> NONE | (CONS single v3) -> (match v3 with [] -> OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE single) (\(e:ast_exp). SOME [e]) |
  (CONS semi v7) -> (match v7 with [] -> NONE | (CONS seq_pt v11) -> (match
  v11 with [] -> OPTION_IGNORE_BIND (OPTION_GUARD
  (cmlPtreeConversion_tokcheck semi tokens_SemicolonT)) (OPTION_BIND
  (cmlPtreeConversion_ptree_Expr gram_nE single) (\(e:ast_exp). OPTION_BIND
  (ptree_Eseq seq_pt) (\(seq:ast_exp list). SOME (CONS e seq)))) | (CONS v14
  v15) -> NONE))))))`,
  CHEAT_TAC);;

let ptree_StructName_def = define_cases
  `(ptree_StructName (Lf _) = NONE) /\
   (ptree_StructName (Nd nm args) =
      if ~(FST nm = (INL:MMLnonT->MMLnonT+num) gram_nStructName) then NONE
      else match args with
            [pt] -> (\f a. OPTION_BIND a f) destAlphaT ((\f a. OPTION_BIND
                a f) tokenUtils_destTOK (tokenUtils_destLf pt))
          | _ -> NONE)`;;

let ptree_OptTypEqn_def = define_cases
  `(ptree_OptTypEqn (Lf _) = (NONE:(ast_t option) option)) /\
   (ptree_OptTypEqn (Nd nt args) =
      ((if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nOptTypEqn) then NONE
      else match args with
            [] -> SOME NONE
          | [eqtok; typ_pt] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                  eqtok tokens_EqualsT)) (OPTION_BIND
                  (cmlPtreeConversion_ptree_Type gram_nType typ_pt) (\typ.
              SOME (SOME typ)))
          | _ -> NONE):(ast_t option) option))`;;

let ptree_SpecLine_def = define_cases
  `(ptree_SpecLine (Lf _) = NONE) /\
   (ptree_SpecLine (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nSpecLine) then NONE
      else match args with
            [td_pt] ->
            OPTION_BIND (ptree_TypeDec td_pt) (\td.
              SOME one)
          | [exntok; dcon_pt] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                  exntok tokens_ExceptionT)) (OPTION_BIND (ptree_Dconstructor
                  dcon_pt) (\(nm,tys).
              SOME one))
          | [typetok; tynm_pt; opteqn_pt] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (cmlPtreeConversion_tokcheck
                  typetok tokens_TypeT)) (OPTION_BIND
                  (cmlPtreeConversion_ptree_TypeName tynm_pt) (\(vs,nm).
                  OPTION_BIND (ptree_OptTypEqn opteqn_pt) (\opteqn.
              SOME one)))
          | [valtok; vname_pt; coltok; type_pt] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok; coltok]
                  [tokens_ValT; tokens_ColonT])) (OPTION_BIND (ptree_V
                  vname_pt) (\vname. OPTION_BIND (cmlPtreeConversion_ptree_Type
                  gram_nType type_pt) (\ty.
              SOME one)))
          | _ -> NONE)
   // (Stype td)
   // (Sexn nm tys)
   // (case opteqn of
   // NONE => Stype_opq vs nm
   // | SOME ty => Stabbrev vs nm ty)
   // (SDefinition vname ty)`;;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_SpeclineList_def,ptree_SpeclineList_ind = define_wf
  `MEASURE (\x0. parsetree_size locs_size MMLnonT_size tokens_token_size x0)`
  `(ptree_SpeclineList (Lf _) = NONE) /\
   (ptree_SpeclineList (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nSpecLineList) then
          NONE
      else match args with
            [] -> SOME one
          | [
             // []
             sl_pt; sll_pt] ->
            (if cmlPtreeConversion_tokcheck sl_pt tokens_SemicolonT then
                ptree_SpeclineList sll_pt
            else OPTION_BIND (ptree_SpecLine sl_pt) (\sl. OPTION_BIND
                (ptree_SpeclineList sll_pt) (\sll.
                SOME one)))
          | _ -> NONE)
   // (sl::sll)`;;

let ptree_SignatureValue_def = define_cases
  `(ptree_SignatureValue (Lf _) = NONE) /\
   (ptree_SignatureValue (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nSignatureValue) then
          NONE
      else match args with
            [sigtok; sll_pt; endtok] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [sigtok; endtok]
                  [tokens_SigT; tokens_EndT])) (
              ptree_SpeclineList sll_pt)
          | _ -> NONE)`;;

(* the clauses in two quotations: nt is 'b inf and ('b inf # 'locs), which
   one quotation cannot typecheck *)
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_Decl_def,ptree_Decl_ind = define_wf_clauses
  `MEASURE (sum_measure  (\x0. parsetree_size locs_size MMLnonT_size
  tokens_token_size x0) (sum_measure  (\x0. parsetree_size locs_size
  MMLnonT_size tokens_token_size x0) (\x0. parsetree_size locs_size
  MMLnonT_size tokens_token_size x0)))`
  [`((ptree_Decl pt:dec option) =
        match pt with
           Lf _ -> NONE
         | Nd (nt,locs) args ->
           (if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nDecl) then NONE
           else match args with
                 [dt] -> OPTION_CHOICE (OPTION_CHOICE (OPTION_BIND
                     (ptree_TypeDec dt) (\tydec.
                   SOME (Dtype (locs) tydec))) (ptree_TypeAbbrevDec dt))
                       (ptree_Structure dt)
               | [funtok; fdecls] -> OPTION_CHOICE (
                   OPTION_IGNORE_BIND (OPTION_GUARD
                       (cmlPtreeConversion_tokcheck funtok tokens_FunT))
                       (OPTION_BIND (ptree_AndFDecls fdecls) (\fdecs.
                   SOME (Dletrec (locs) fdecs))))
                 (
                   OPTION_IGNORE_BIND (OPTION_GUARD
                       (cmlPtreeConversion_tokcheck funtok tokens_ExceptionT))
                       (OPTION_BIND (ptree_Dconstructor fdecls) (\(enm,etys).
                   SOME (Dexn (locs) enm etys))))
               | [valtok; patpt; eqtok; ept] ->
                   OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [valtok;
                       eqtok] [tokens_ValT; tokens_EqualsT])) (OPTION_BIND
                       (cmlPtreeConversion_ptree_Pattern gram_nPattern patpt)
                       (\pat. OPTION_BIND (cmlPtreeConversion_ptree_Expr
                       gram_nE ept) (\e.
                   SOME (Dlet (locs) pat e))))
               | [localtok; decls1_pt; intok; decls2_pt; endtok] ->
                   OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [localtok;
                       intok; endtok] [tokens_LocalT; tokens_InT;
                       tokens_EndT])) (OPTION_BIND (ptree_Decls decls1_pt)
                       (\decls1. OPTION_BIND (ptree_Decls decls2_pt) (\decls2.
                   SOME (Dlocal decls1 decls2))))
               | _ -> NONE)) /\
    (ptree_Decls (Lf _) = NONE) /\
    (ptree_Decls (Nd (nt,_) args) =
        if ~(nt = (INL:MMLnonT->MMLnonT+num) gram_nDecls) then NONE
        else match args with
              [] -> SOME []
            | [d_pt; ds_pt] ->
              (if cmlPtreeConversion_tokcheck d_pt tokens_SemicolonT then
                  ptree_Decls ds_pt
              else OPTION_BIND (ptree_Decl d_pt) (\d. OPTION_BIND
                  (ptree_Decls ds_pt) (\ds.
                  SOME (CONS d ds))))
            | _ -> NONE) /\
    (ptree_Structure (Lf _) = NONE)`;
   `ptree_Structure (Nd nt args) =
      if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nStructure) then NONE
      else match args with
            [structuretok; sname_pt; asc_opt; eqtok; structtok; ds_pt;
                endtok] ->
              OPTION_IGNORE_BIND (OPTION_GUARD (tokcheckl [structtok;
                  structuretok; eqtok; endtok]
                              [tokens_StructT; tokens_StructureT;
                                  tokens_EqualsT; tokens_EndT])) (OPTION_BIND
                                  (ptree_StructName sname_pt) (\sname.
                                  OPTION_BIND (match asc_opt with
                         Lf _ -> NONE
                       | Nd nt args ->
                           (if ~(FST nt = (INL:MMLnonT->MMLnonT+num)
                               gram_nOptionalSignatureAscription) then
                             NONE
                           else match args with
                              [] -> SOME NONE
                              | [sealtok; sig_pt] ->
                              OPTION_IGNORE_BIND (OPTION_GUARD
                                  (cmlPtreeConversion_tokcheck sealtok
                                  tokens_SealT)) (OPTION_BIND
                                  (ptree_SignatureValue sig_pt) (\sigv.
                              SOME (SOME sigv)))
                              | _ -> NONE)) (\asc. OPTION_BIND (ptree_Decls
                                  ds_pt) (\ds.
              SOME (Dmod sname
                  // asc
                  ds)))))
          | _ -> NONE`];;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let ptree_TopLevelDecs_def,ptree_TopLevelDecs_ind = define_wf
  `MEASURE (sum_measure  (\x0. parsetree_size locs_size MMLnonT_size
  tokens_token_size x0) (\x0. parsetree_size locs_size MMLnonT_size
  tokens_token_size x0))`
  `(ptree_TopLevelDecs (Lf _) = NONE) /\
   (ptree_TopLevelDecs (Nd nt args) =
         if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nTopLevelDecs) then
             NONE
         else match args with
               [] -> SOME []
             | [td_pt; tds_pt] ->
               (if cmlPtreeConversion_tokcheck td_pt tokens_SemicolonT then
                   ptree_TopLevelDecs tds_pt
               else OPTION_BIND (ptree_Decl td_pt) (\td. OPTION_BIND
                   (ptree_NonETopLevelDecs tds_pt) (\tds.
                   SOME (CONS td tds))))
             | [e_pt; semitok; tds_pt] ->
                 OPTION_IGNORE_BIND (OPTION_GUARD
                     (cmlPtreeConversion_tokcheck semitok tokens_SemicolonT))
                     (OPTION_BIND (cmlPtreeConversion_ptree_Expr gram_nE e_pt)
                     (\e. OPTION_BIND (ptree_TopLevelDecs tds_pt) (\tds.
                 SOME (CONS (Dlet (SND nt) (ast_Pvar (implode "it")) e)
                     tds))))
             | _ -> NONE) /\
   (ptree_NonETopLevelDecs (Lf _) = NONE) /\
   (ptree_NonETopLevelDecs (Nd nt args) =
         if ~(FST nt = (INL:MMLnonT->MMLnonT+num) gram_nNonETopLevelDecs)
             then NONE
         else match args with
             [] -> SOME []
           | [pt1; pt2] ->
             (if cmlPtreeConversion_tokcheck pt1 tokens_SemicolonT then
                 ptree_TopLevelDecs pt2
             else OPTION_BIND (ptree_Decl pt1) (\td. OPTION_BIND
                 (ptree_NonETopLevelDecs pt2) (\tds.
                 SOME (CONS td tds))))
           | _ -> NONE)`;;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["assert";
   "pmatch"];;

(* and the interface *)
let _ = unhide_overloads ();;
