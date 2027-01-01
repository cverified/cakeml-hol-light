(* ======================================================== *)
(*  flat_elim: ported from HOL4's
    compiler/backend/flat_elimScript.sml
    A definition theory, with 15 definitions and 3 theorems.  Needed
    by backend_passes.ml, flat_elimProof.ml, source_to_flat.ml,
    source_to_flatProof.ml and to_data_cv.ml.  *)
(* ======================================================== *)

(*
  Implementation for flatLang dead-code elimination.

  Analyses code to give a next-step function as a num_set num_map.
  Closes this next-step function to give a set of reachable globals.
  Removes unreachable globals from the code.
*)

needs "basis/pure/mlstring.ml";;
needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/flatLang.ml";;
needs "lib/spt_closure.ml";;
needs "lib/sptree.ml";;
needs "misc/misc.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "flat_elim"
  ["flatLang"; "misc"];;

(**************************** ANALYSIS FUNCTIONS *****************************)

(* is_hidden exp = T means there is no direct execution of GlobalVarLookup *)
make_size "flat_exp";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let is_hidden_def,is_hidden_ind = define_wf
  `MEASURE (\x0. flat_exp_size x0)`
  `is_hidden x1 =
     match x1 with
       flat_Raise t e -> is_hidden e
     // raise exception
     | flat_Handle t e pes -> F
     // exception handler
     | flat_Lit t l -> T
     // literal
     | flat_Con t id_option es -> ALL is_hidden es
     // constructor
     | flat_Var_local t str -> T
     // local var
     | flat_Fun t name body -> T
     // function abstraction
     | flat_App t (flat_Src ast_Opapp) l -> F
     // function application
     | flat_App t (flat_GlobalVarInit g) [e] -> is_hidden e
     // GlobalVarInit
     | flat_App t (flat_GlobalVarLookup g) [e] -> F
     // GlobalVarLookup
     | flat_If t e1 e2 e3 -> (is_hidden e1 /\ is_hidden e2 /\ is_hidden e3)
     // if expression
     | flat_Mat t e1 [p,e2] -> (is_hidden e1 /\ is_hidden e2)
     // SINGLE pattern match
     | flat_Let t opt e1 e2 -> (is_hidden e1 /\ is_hidden e2)
     // let-expression
     | flat_Letrec t funs e -> is_hidden e
     // local def of mutually recursive funs
     | _ -> F`;;

(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let total_pat_def,total_pat_ind = define_shaped_rec_cheat
  "maplist>measure"
  `(total_pat flat_Pany = T) /\
   (total_pat (flat_Pvar _) = T) /\
   (total_pat (flat_Pcon NONE xs) = total_pat_list xs) /\
   (total_pat (flat_Pas p _) = total_pat p) /\
   (total_pat _ = F) /\
   (total_pat_list [] = T) /\
   (total_pat_list (CONS p ps) = (total_pat p /\ total_pat_list ps))`;;

(* check if expression is pure in that it does not make any visible changes
    (other than writing to globals) *)
(* the termination relation that HOL4 gives, with
   the names that the port gives the constants *)
(* HOL4 flat_elimScript.sml:75-80: the tactic that proves the termination *)
let flat_elim_is_pure_def,flat_elim_is_pure_ind = define_wf
  `MEASURE (\e. flat_exp_size e)`
  `flat_elim_is_pure x1 =
     match x1 with
       flat_Handle t e pes -> flat_elim_is_pure e
     | flat_Lit t l -> T
     | flat_Con t id_option es -> ALL flat_elim_is_pure es
     | flat_Var_local t str -> T
     | flat_Fun t name body -> T
     | flat_App t (flat_GlobalVarInit g) es -> ALL flat_elim_is_pure es
     | flat_If t e1 e2 e3 -> (flat_elim_is_pure e1 /\ flat_elim_is_pure e2
       /\ flat_elim_is_pure e3)
     | flat_Mat t e1 pes ->
         (flat_elim_is_pure e1 /\ ALL flat_elim_is_pure (MAP SND pes) /\ EX
           total_pat (MAP FST pes))
     | flat_Let t opt e1 e2 -> (flat_elim_is_pure e1 /\ flat_elim_is_pure
       e2)
     | flat_Letrec t funs e -> flat_elim_is_pure e
     | _ -> F`;;

(* HOL4 flat_elimScript.sml:82: HOL4 computes this statement *)
let is_pure_def1 = prove
 (`(!(t1:tra) (pes:(flat_pat#flat_exp) list) (e:flat_exp). flat_elim_is_pure
  (flat_Handle t1 e pes) <=> flat_elim_is_pure e) /\ (!(t1:tra) (l:lit).
  flat_elim_is_pure (flat_Lit t1 l) <=> T) /\ (!(t1:tra) (id_option:(num#num
  option) option) (es:flat_exp list). flat_elim_is_pure (flat_Con t1
  id_option es) <=> ALL flat_elim_is_pure es) /\ (!(t1:tra) (str:mlstring).
  flat_elim_is_pure (flat_Var_local t1 str) <=> T) /\ (!(t:mlstring)
  (name:mlstring) (body:flat_exp). flat_elim_is_pure (flat_Fun t name body)
  <=> T) /\ (!(t1:tra) (g:num) (es:flat_exp list). flat_elim_is_pure
  (flat_App t1 (flat_GlobalVarInit g) es) <=> ALL flat_elim_is_pure es)
  /\ (!(t1:tra) (e3:flat_exp) (e2:flat_exp) (e1:flat_exp). flat_elim_is_pure
  (flat_If t1 e1 e2 e3) <=> flat_elim_is_pure e1 /\ flat_elim_is_pure e2
  /\ flat_elim_is_pure e3) /\ (!(t1:tra) (pes:(flat_pat#flat_exp) list)
  (e1:flat_exp). flat_elim_is_pure (flat_Mat t1 e1 pes) <=> flat_elim_is_pure
  e1 /\ ALL flat_elim_is_pure (MAP SND pes) /\ EX total_pat (MAP FST pes))
  /\ (!(t1:tra) (opt:mlstring option) (e2:flat_exp) (e1:flat_exp).
  flat_elim_is_pure (flat_Let t1 opt e1 e2) <=> flat_elim_is_pure e1
  /\ flat_elim_is_pure e2) /\ (!(t:mlstring)
  (funs:(mlstring#mlstring#flat_exp) list) (e:flat_exp). flat_elim_is_pure
  (flat_Letrec t funs e) <=> flat_elim_is_pure e) /\ (!(v1:flat_exp) (v:tra).
  flat_elim_is_pure (flat_Raise v v1) <=> F) /\ (!(v64:ast_op) (v17:flat_exp
  list) (v15:tra). flat_elim_is_pure (flat_App v15 (flat_Src v64) v17) <=> F)
  /\ (!(v65:num) (v17:flat_exp list) (v15:tra). flat_elim_is_pure (flat_App
  v15 (flat_GlobalVarAlloc v65) v17) <=> F) /\ (!(v67:num) (v17:flat_exp
  list) (v15:tra). flat_elim_is_pure (flat_App v15 (flat_GlobalVarLookup v67)
  v17) <=> F) /\ (!(v69:num) (v68:num) (v17:flat_exp list) (v15:tra).
  flat_elim_is_pure (flat_App v15 (flat_TagLenEq v68 v69) v17) <=> F)
  /\ (!(v70:num) (v17:flat_exp list) (v15:tra). flat_elim_is_pure (flat_App
  v15 (flat_LenEq v70) v17) <=> F) /\ (!(v71:num) (v17:flat_exp list)
  (v15:tra). flat_elim_is_pure (flat_App v15 (flat_El v71) v17) <=> F)
  /\ (!(v17:flat_exp list) (v15:tra). flat_elim_is_pure (flat_App v15 flat_Id
  v17) <=> F)`,
  CHEAT_TAC);;

(* the clauses in three quotations: es is (exp list) and (_)list; fs is
   (_#_#_)list and (_)list; pes is ((pat # exp) list), (_)list and (_#_)list,
   which one quotation cannot typecheck *)
let has_Eval_def,has_Eval_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(has_Eval (flat_App t op es) <=> op = flat_Src ast_Eval \/ has_Eval_list
    es) /\
    (has_Eval (flat_Letrec _ funs e) <=> has_Eval e \/ has_Eval_funs funs) /\
    (has_Eval (flat_Raise _ e) <=> has_Eval e) /\
    (has_Eval (flat_Con _ _ es) <=> has_Eval_list es) /\
    (has_Eval (flat_Fun _ _ e) <=> has_Eval e) /\
    (has_Eval (flat_If _ e1 e2 e3) <=> has_Eval e1 \/ has_Eval e2 \/
    has_Eval e3) /\
    (has_Eval (flat_Let _ _ e1 e2) <=> has_Eval e1 \/ has_Eval e2) /\
    (has_Eval _ <=> F) /\
    (has_Eval_list [] <=> F) /\
    (has_Eval_list (CONS e es) <=> has_Eval e \/ has_Eval_list es) /\
    (has_Eval_pats [] <=> F) /\
    (has_Eval_funs [] <=> F)`;
   `(has_Eval (flat_Mat _ e pes) <=> has_Eval e \/ has_Eval_pats pes) /\
    (has_Eval (flat_Handle _ e pes) <=> has_Eval e \/ has_Eval_pats pes) /\
    (has_Eval_pats (CONS (p,e) pes) <=> has_Eval e \/ has_Eval_pats pes)`;
   `has_Eval_funs (CONS (_,_,e) fs) <=> has_Eval e \/ has_Eval_funs fs`];;

let dest_GlobalVarInit_def = new_definition
  `dest_GlobalVarInit x1 =
   match x1 with
   flat_GlobalVarInit n -> SOME n
   | _ -> NONE`;;

let dest_GlobalVarLookup_def = new_definition
  `dest_GlobalVarLookup x1' =
   match x1' with
   flat_GlobalVarLookup n -> SOME n
   | _ -> NONE`;;

make_size "flat_pat";;
let exp_size_map_snd = prove
 (`!p_es. list_size flat_exp_size (MAP SND p_es) <= list_size (pair_size
  flat_pat_size flat_exp_size) p_es`,
  CHEAT_TAC);;

make_size "mlstring";;
let exp_size_map_snd_snd = prove
 (`!vv_es. list_size flat_exp_size (MAP (\x. SND (SND x)) vv_es) <= list_size
  (pair_size mlstring_size
           (pair_size mlstring_size flat_exp_size)) vv_es`,
  CHEAT_TAC);;

(* the clauses in two quotations: es is (exp list) and (_)list; p_es is ((pat
   # exp) list) and (_#_)list; vv_es is ((varN # varN # exp) list) and
   (_#_)list, which one quotation cannot typecheck *)
let find_loc_def,find_loc_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(find_loc ((flat_Raise _ er):flat_exp) = ((find_loc er):1 spt)) /\
    (find_loc (flat_Handle _ eh p_es) =
            ((sptree_union (find_loc eh) (find_locL (MAP SND p_es))):1
                spt)) /\
    (find_loc (flat_Lit _ _) = (LN:1 spt)) /\
    (find_loc (flat_Con _ _ es) = ((find_locL es):1 spt)) /\
    (find_loc (flat_Var_local _ _) = ((LN):1 spt)) /\
    (find_loc (flat_Fun _ _ ef) = ((find_loc ef):1 spt)) /\
    (find_loc (flat_App _ op es) = (((match (dest_GlobalVarInit op) with SOME n
    -> (sptree_insert n one (find_locL es))
            | NONE -> find_locL es)):1 spt)) /\
    (find_loc (flat_If _ ei1 ei2 ei3) =
            ((sptree_union (find_loc ei1) (sptree_union (find_loc ei2)
                (find_loc ei3))):1 spt)) /\
    (find_loc (flat_Mat _ em p_es) =
            ((sptree_union (find_loc em) (find_locL (MAP SND p_es))):1
                spt)) /\
    (find_loc (flat_Let _ _ el1 el2) = ((sptree_union (find_loc el1)
    (find_loc el2)):1 spt)) /\
    (find_locL [] = LN) /\
    (find_locL (CONS e es) = sptree_union (find_loc e) (find_locL es))`;
   `find_loc (flat_Letrec _ vv_es elr1) =
            ((sptree_union (find_locL (MAP (SND o SND) vv_es))
                (find_loc elr1)):1 spt)`];;

(* the clauses in two quotations: es is (exp list) and (_)list; p_es is ((pat
   # exp) list) and (_#_)list; vv_es is ((varN # varN # exp) list) and
   (_#_)list, which one quotation cannot typecheck *)
let find_lookups_def,find_lookups_ind = assume_definition_rec_clauses
  "termination (CHEAT_TAC)"
  [`(find_lookups (flat_Raise _ er) = find_lookups er) /\
    (find_lookups (flat_Handle _ eh p_es) =
            sptree_union (find_lookups eh) (find_lookupsL (MAP SND
                p_es))) /\
    (find_lookups (flat_Lit _ _) = LN) /\
    (find_lookups (flat_Con _ _ es) = find_lookupsL es) /\
    (find_lookups (flat_Var_local _ _) = LN) /\
    (find_lookups (flat_Fun _ _ ef) = find_lookups ef) /\
    (find_lookups (flat_App _ op es) = (match (dest_GlobalVarLookup op) with
    SOME n -> (sptree_insert n one (find_lookupsL es))
            | NONE -> find_lookupsL es)) /\
    (find_lookups (flat_If _ ei1 ei2 ei3) =
            sptree_union (find_lookups ei1)
                (sptree_union (find_lookups ei2) (find_lookups ei3))) /\
    (find_lookups (flat_Mat _ em p_es) =
            sptree_union (find_lookups em) (find_lookupsL (MAP SND
                p_es))) /\
    (find_lookups (flat_Let _ _ el1 el2) =
            sptree_union (find_lookups el1) (find_lookups el2)) /\
    (find_lookupsL [] = LN) /\
    (find_lookupsL (CONS e es) = sptree_union (find_lookups e)
    (find_lookupsL es))`;
   `find_lookups (flat_Letrec _ vv_es elr1) =
            sptree_union (find_lookupsL (MAP (SND o SND) vv_es))
                (find_lookups elr1)`];;

let analyse_exp_def = new_definition
  `analyse_exp e = let locs = (find_loc e) in let lookups = (find_lookups e) in
       if flat_elim_is_pure e then (
           if (is_hidden e) then (LN,sptree_map (K lookups) locs)
           else (locs,sptree_map (K lookups) locs)) else (
           (sptree_union locs lookups,(sptree_map (K LN) (sptree_union
             locs lookups))))`;;

let code_analysis_union_def = new_definition
  `code_analysis_union (r1,t1) (r2,t2) =
       ((sptree_union r1 r2),(num_set_tree_union t1 t2))`;;

let analyse_code_def,analyse_code_ind = define_rec
  `(analyse_code [] = (LN,LN)) /\
   (analyse_code (CONS e cs) =
        code_analysis_union (analyse_exp e) (analyse_code cs))`;;


(**************************** REMOVAL FUNCTIONS *****************************)

let keep_def = new_definition
  `keep reachable e =
       // if none of the global variables that e may assign to are in
       // the reachable set, then e is candidate for removal
       // -> if any are in, then keep e
       // -> however if e is not pure (can have side-effects),
       // then it must be kept
       if (\t. t = LN) (inter (find_loc e) reachable) then
         (~(flat_elim_is_pure e)) else T`;;

let remove_unreachable_def = new_definition
  `remove_unreachable reachable l = FILTER (keep reachable) l`;;

let has_Eval_dec_def = new_definition
  `has_Eval_dec e = has_Eval e`;;

let remove_flat_prog_def = new_definition
  `remove_flat_prog code =
     if EX has_Eval_dec code then code
     else let (r,t) = analyse_code code in
       let reachable = closure_spt r t in
       remove_unreachable reachable code`;;

(* and the interface *)
let _ = unhide_overloads ();;
