(* ======================================================== *)
(*  gramProps: ported from HOL4's
    semantics/proofs/gramPropsScript.sml
    A proof theory about gram.ml, with 2 definitions and 12
    theorems.  Needed by cmlNTProps.ml, pegComplete.ml and
    pegSound.ml.  *)
(* ======================================================== *)

(*
  Properties of the CakeML CFG, including automatically derived
  nullability results for various non-terminals, and results about
  the grammar’s rules finite map.
*)

needs "lib/NTproperties.ml";;
needs "lib/grammar.ml";;
needs "lib/location.ml";;
needs "semantics/gram.ml";;
needs "semantics/tokens.ml";;
needs "semantics/typeSystem.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "gramProps"
  ["gram"];;
(* HOL4 ancestors outside the port: pred_set *)

(* HOL4 gramPropsScript.sml:12-13: ML code, not ported *)

(* HOL4 gramPropsScript.sml:15-19: ML code, not ported *)

(* HOL4 gramPropsScript.sml:21-32: ML code, not ported *)

(* HOL4 gramPropsScript.sml:34-36: ML code, not ported *)

let NT_rank_def = new_definition
  `NT_rank N =
     match N with INR _ -> 0
       | INL n ->
         if n = nElist1 then 16
         else if n = nEseq then 16
         else if n = nTopLevelDecs then 16
         else if n = nElist2 then 16
         else if n = nE then 15
         else if n = nEhandle then 14
         else if n = nPE then 14
         else if n = nElogicOR then 13
         else if n = nElogicAND then 12
         else if n = nEtyped then 11
         else if n = nEbefore then 10
         else if n = nEcomp then 9
         else if n = nErel then 8
         else if n = nElistop then 7
         else if n = nEadd then 6
         else if n = nEmult then 5
         else if n = nEapp then 4
         else if n = nEbase then 3
         else if n = nFQV then 2
         else if n = nV then 1
         else if n = nDtypeCons then 3
         else if n = nDconstructor then 2
         else if n = nConstructorName then 2
         else if n = nUQConstructorName then 1
         else if n = nTypeList2 then 8
         else if n = nTypeList1 then 7
         else if n = nType then 6
         else if n = nPType then 5
         else if n = nDType then 4
         else if n = nTbaseList then 4
         else if n = nPTbase then 3
         else if n = nTbase then 3
         else if n = nTyOp then 2
         else if n = nTypeName then 2
         else if n = nUQTyOp then 1
         else if n = nNonETopLevelDecs then 4
         else if n = nDecls then 3
         else if n = nStructure then 1
         else if n = nDecl then 2
         else if n = nTypeDec then 1
         else if n = nSpecLineList then 3
         else if n = nSpecLine then 2
         else if n = nPtuple then 2
         else if n = nPbase then 3
         else if n = nPbaseList1 then 4
         else if n = nPapp then 4
         else if n = nPcons then 5
         else if n = nPas then 6
         else if n = nPattern then 7
         else if n = nPatternList then 8
         else if n = nPEs then 9
         else if n = nLetDecs then 2
         else if n = nLetDec then 1
         else if n = nDtypeDecl then 3
         else if n = nAndFDecls then 3
         else if n = nFDecl then 2
         else if n = nTyVarList then 2
         else if n = nTyvarN then 1
         else 0`;;

(* HOL4 gramPropsScript.sml:104-131: a theorem that HOL4 states as the value
   of an ML expression: cmlG_applied *)
(* HOL4 gramPropsScript.sml:104-131: the ML values that the definitions
   below antiquote *)

(* HOL4 gramPropsScript.sml:133-134: HOL4 computes this statement *)
let cmlG_FDOM = prove
 (`FDOM (grammar_rules cmlG) = INL nNonETopLevelDecs INSERT INL nTopLevelDecs
  INSERT INL nStructure INSERT INL nDecls INSERT INL nDecl INSERT INL
  nOptionalSignatureAscription INSERT INL nSignatureValue INSERT INL
  nSpecLineList INSERT INL nOptTypEqn INSERT INL nSpecLine INSERT INL
  nStructName INSERT INL nPEs INSERT INL nPEsfx INSERT INL nPE INSERT INL
  nPbaseList1 INSERT INL nPatternList INSERT INL nPtuple INSERT INL nPattern
  INSERT INL nPas INSERT INL nPcons INSERT INL nPapp INSERT INL nPConApp
  INSERT INL nPbase INSERT INL nLetDecs INSERT INL nLetDec INSERT INL
  nAndFDecls INSERT INL nFDecl INSERT INL nE INSERT INL nEhandle INSERT INL
  nElogicOR INSERT INL nElogicAND INSERT INL nEtyped INSERT INL nEbefore
  INSERT INL nEcomp INSERT INL nErel INSERT INL nElistop INSERT INL nEadd
  INSERT INL nEmult INSERT INL nListOps INSERT INL nCompOps INSERT INL
  nRelOps INSERT INL nAddOps INSERT INL nMultOps INSERT INL nEapp INSERT INL
  nElist1 INSERT INL nElist2 INSERT INL nEtuple INSERT INL nEseq INSERT INL
  nEbase INSERT INL nEliteral INSERT INL nOpID INSERT INL nFQV INSERT INL nV
  INSERT INL nConstructorName INSERT INL nUQConstructorName INSERT INL
  nTypeAbbrevDec INSERT INL nTypeDec INSERT INL nDtypeDecls INSERT INL
  nDtypeDecl INSERT INL nDtypeCons INSERT INL nDconstructor INSERT INL
  nTyVarList INSERT INL nTypeName INSERT INL nPTbase INSERT INL nTbaseList
  INSERT INL nType INSERT INL nPType INSERT INL nDType INSERT INL nTbase
  INSERT INL nTypeList2 INSERT INL nTypeList1 INSERT INL nTyOp INSERT INL
  nTyvarN INSERT INL nUQTyOp INSERT EMPTY`,
  CHEAT_TAC);;

(* [local] *)
let paireq = prove
 (`(x,y) = z <=> x = FST z /\ y = SND z`,
  CHEAT_TAC);;

(* [local] *)
let GSPEC_INTER = prove
 (`{x | ?y. (x,T) = f y} INTER Q = {x | ?y. x = FST (f y) /\ SND (f y)
   /\ Q x}`,
  CHEAT_TAC);;

(* [local] *)
let RIGHT_INTER_OVER_UNION = prove
 (`(a UNION b) INTER c = (a INTER c) UNION (b INTER c)`,
  CHEAT_TAC);;

(* [local] *)
let GSPEC_applied = prove
 (`GSPEC f x <=> x IN GSPEC f`,
  CHEAT_TAC);;

(* HOL4 gramPropsScript.sml:162-167: the ML values that the definitions
   below antiquote *)

(* HOL4 gramPropsScript.sml:169-175: ML code, not ported *)

(* HOL4 gramPropsScript.sml:177: ML code, not ported *)

(* HOL4 gramPropsScript.sml:179: ML code, not ported *)

(* [local] *)
let nullloop_th = prove
 (`nullableML G (N INSERT sn) (CONS (grammar_NT N) rest) = F`,
  CHEAT_TAC);;

(* [local] *)
let null2 = prove
 (`nullableML G sn (CONS x (CONS y z)) <=>
       nullableML G sn [x] /\ nullableML G sn [y] /\
       nullableML G sn z`,
  CHEAT_TAC);;


(* HOL4 gramPropsScript.sml:197-243: the ML values that the definitions
   below antiquote *)

(* HOL4 gramPropsScript.sml:245-249: ML code, not ported *)

(* HOL4 gramPropsScript.sml:251-260: ML code, not ported *)

(* HOL4 gramPropsScript.sml:262-274: ML code, not ported *)

(* HOL4 gramPropsScript.sml:276-280: ML code, not ported *)

(* HOL4 gramPropsScript.sml:282-286: ML code, not ported *)

let fringe_lengths_def = new_definition
  `fringe_lengths G sf = {LENGTH i | (\G. RTC (derive G)) G sf (MAP
  grammar_TOK i)}`;;

(* HOL4 gramPropsScript.sml:292: ML code, not ported *)
let fringe_length_ptree = prove
 (`!G i pt. ptree_fringe pt = MAP grammar_TOK i /\ valid_ptree G pt ==>
           LENGTH i IN fringe_lengths G [ptree_head pt]`,
  CHEAT_TAC);;

let fringe_length_not_nullable = prove
 (`!G s. ~(nullable G [s]) ==>
          (!pt. ptree_head pt = s ==> valid_ptree G pt ==>
               0 < LENGTH (ptree_fringe pt))`,
  CHEAT_TAC);;

let derives_singleTOK = prove
 (`(\G. RTC (derive G)) G [grammar_TOK t] l <=> (l = [grammar_TOK t])`,
  CHEAT_TAC);;
add_simp derives_singleTOK;;

let fringe_lengths_V = prove
 (`fringe_lengths cmlG [grammar_NT ((INL:MMLnonT->MMLnonT+num) nV)] = {1}`,
  CHEAT_TAC);;

(* HOL4 gramPropsScript.sml:340-350: HOL4 computes this statement *)
let parsing_ind = prove
 (`!(P:(tokens_token,MMLnonT,locs)parsetree->bool).
  (!(x:(tokens_token,MMLnonT,locs)parsetree).
  (!(y:(tokens_token,MMLnonT,locs)parsetree). LENGTH (real_fringe y) < LENGTH
  (real_fringe x) \/ real_fringe y = real_fringe x /\ (match ptree_head y
  with grammar_TOK v -> 0 | grammar_NT n -> NT_rank n) < (match ptree_head x
  with grammar_TOK v -> 0 | grammar_NT n -> NT_rank n) ==> P y) ==> P x) ==>
  (!(x:(tokens_token,MMLnonT,locs)parsetree). P x)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
