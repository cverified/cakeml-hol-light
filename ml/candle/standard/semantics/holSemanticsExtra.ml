(* ======================================================== *)
(*  holSemanticsExtra: ported from HOL4's
    candle/standard/semantics/holSemanticsExtraScript.sml
    A definition theory, with 1 definition and 45 theorems.  Needed
    by holAxioms.ml, holBool.ml, holConsistency.ml, holExtension.ml,
    holLightConsistency.ml and holSoundness.ml.  *)
(* ======================================================== *)

(*
  Some lemmas about the semantics.
*)

needs "basis/pure/mlstring.ml";;
needs "candle/set-theory/setSpec.ml";;
needs "candle/standard/semantics/holSemantics.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "candle/standard/syntax/holSyntaxExtra.ml";;
needs "candle/syntax-lib/holSyntaxLib.ml";;
needs "misc/misc.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "holSemanticsExtra"
  ["holSemantics"; "holSyntax"; "holSyntaxExtra"; "holSyntaxLib"; "setSpec"];;

let _ = do_list hide_constant ["Bool"; "Equal"; "Fun"; "subterm"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["vars","term_vars"];;

let _ = do_list hide_constant ["mem"];;

(* HOL4 holSemanticsExtraScript.sml:16: the ML values that the definitions
   below antiquote *)

let is_std_interpretation_is_type = prove
 (`(is_std_interpretation0 mem) i ==> (is_std_type_assignment0 mem) (FST i)`,
  CHEAT_TAC);;

(* typesem *)

let typesem_inhabited = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!tyenv delta' tau ty.
    (is_type_valuation0 mem) tau /\
    (is_type_assignment0 mem) tyenv delta' /\
    type_ok tyenv ty ==>
    (\s. ?x. (mem:'U->'U->bool) x s) (typesem delta' tau ty))`,
  CHEAT_TAC);;

let typesem_Fun = prove
 (`!delta' tau dom rng.
    (is_std_type_assignment0 mem) delta' ==>
    typesem delta' tau ((\s t. holSyntax_Tyapp (implode "fun") [s; t]) dom
      rng) =
    (funspace mem) (typesem delta' tau dom) (typesem delta' tau rng)`,
  CHEAT_TAC);;

let typesem_Bool = prove
 (`!delta' tau.
    (is_std_type_assignment0 mem) delta' ==>
    typesem delta' tau (holSyntax_Tyapp (implode "bool") []) = ((two mem))`,
  CHEAT_TAC);;

let typesem_TYPE_SUBST = prove
 (`!tyin ty delta' tau.
      typesem delta' tau (TYPE_SUBST tyin ty) =
      typesem delta' (\x. typesem delta' tau (TYPE_SUBST tyin
        (holSyntax_Tyvar x))) ty`,
  CHEAT_TAC);;

let typesem_tyvars = prove
 (`!delta' tau ty tau'.
    (!x. MEM x (holSyntax_tyvars ty) ==> tau' x = tau x) ==>
    typesem delta' tau' ty = typesem delta' tau ty`,
  CHEAT_TAC);;

let typesem_consts = prove
 (`!delta'' tau ty delta'.
    (!name args. RTC subtype1 (holSyntax_Tyapp name args) ty ==>
      delta' name = delta'' name \/
      (?vars. args = MAP holSyntax_Tyvar vars /\
             delta' name (MAP tau vars) = delta'' name (MAP tau vars)))
               ==> typesem delta' tau ty = typesem delta'' tau ty`,
  CHEAT_TAC);;

(* termsem *)

let termsem_typesem = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!sig i tm v delta' tau tmenv.
      delta' = FST i /\ tau = FST v /\
      (is_valuation0 mem) (FST sig) delta' v /\
      (is_interpretation0 mem) sig i /\
      (is_std_type_assignment0 mem) delta' /\
      holSyntax_term_ok sig tm /\ tmenv = SND sig ==> (mem:'U->'U->bool)
        ((termsem0 mem) tmenv i v tm) (typesem delta' tau (typeof tm)))`,
  CHEAT_TAC);;

let termsem_typesem_matchable = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
     (!sig i tm v delta' tau tmenv ty.
       delta' = (FST:(mlstring->'U list->'U)#(mlstring->'U
         list->'U)->mlstring->'U list->'U) i /\ tau =
         (FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v
         /\ (is_valuation0 mem) (FST sig) delta' v /\
       (is_interpretation0 mem) sig i /\ (is_std_type_assignment0 mem)
         delta' /\
       holSyntax_term_ok sig tm /\ tmenv = SND sig /\
       ty = typesem delta' tau (typeof tm) ==> (mem:'U->'U->bool)
         ((termsem0 mem) tmenv i v tm) ty)`,
  CHEAT_TAC);;

let termsem_consts = prove
 (`!tmsig i v tm i'.
      welltyped tm /\
      (!name ty. VFREE_IN (holSyntax_Const name ty) tm ==>
                 instance tmsig i' name ty
                   ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v) =
                 instance tmsig i name ty
                   ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v))
                   /\
      (!t. RTC subterm1 t tm ==>
         typesem ((FST:(mlstring->'U list->'U)#(mlstring->'U
           list->'U)->mlstring->'U list->'U) i')
           ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v) (typeof
           t) =
         typesem ((FST:(mlstring->'U list->'U)#(mlstring->'U
           list->'U)->mlstring->'U list->'U) i)
           ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v) (typeof
           t)) ==>
      (termsem0 mem) tmsig i' v tm = (termsem0 mem) tmsig i v tm`,
  CHEAT_TAC);;

(* HOL4 holSemanticsExtraScript.sml:193-197: ML code, not ported *)

(* HOL4 holSemanticsExtraScript.sml:199-224: this statement as HOL4 prints
   it *)
let termsem_Equal = prove
 (`is_set_theory (mem':'U->'U->bool) ==>
  (!(Gamma:(mlstring,num)fmap#(mlstring,type)fmap) (i:(mlstring->'U
  list->'U)#(mlstring->'U list->'U)) (v:(mlstring->'U)#(mlstring#type->'U))
  (ty:type). is_structure0 mem' Gamma i v /\ type_ok (FST Gamma) ty ==>
  termsem0 mem' (SND Gamma) i v (holSyntax_Const (implode "=")
  (holSyntax_Tyapp (implode "fun") [ty; holSyntax_Tyapp (implode "fun") [ty;
  holSyntax_Tyapp (implode "bool") []]])) = (\(l:'U list). abstract mem' (HD
  l) (funspace mem' (HD l) (two mem')) (\(x:'U). abstract mem' (HD l) (two
  mem') (\(y:'U). boolean mem' (x = y)))) [typesem (FST i) (FST v) ty])`,
  CHEAT_TAC);;

(* equations *)

let termsem_equation = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!sig i v s t tmenv.
    (is_structure0 mem) sig i v /\
    holSyntax_term_ok sig ((===) s t) /\
    tmenv = SND sig ==> (termsem0 mem) tmenv i v ((===) s t) = (boolean mem)
      ((termsem0 mem) tmenv i v s = (termsem0 mem) tmenv i v t))`,
  CHEAT_TAC);;

(* aconv *)

let termsem_raconv = prove
 (`!env tp. RACONV env tp ==>
      (!Gamma i v1 v2.
        (FST v1 = FST v2) /\
        (!x1 ty1 x2 ty2.
          ALPHAVARS env (holSyntax_Var x1 ty1,holSyntax_Var x2 ty2) ==>
            ((termsem0 mem) Gamma i v1 (holSyntax_Var x1 ty1) =
             (termsem0 mem) Gamma i v2 (holSyntax_Var x2 ty2))) /\
        ALL (\(x,y). welltyped x /\ welltyped y /\ typeof x = typeof y) env
          /\
        welltyped (FST tp) /\ welltyped (SND tp) ==>
        (termsem0 mem) Gamma i v1 (FST tp) = (termsem0 mem) Gamma i v2
          (SND tp))`,
  CHEAT_TAC);;

let termsem_aconv = prove
 (`!Gamma i v t1 t2. ACONV t1 t2 /\ welltyped t1 /\ welltyped t2 ==>
  (termsem0 mem) Gamma i v t1 = (termsem0 mem) Gamma i v t2`,
  CHEAT_TAC);;

(* semantics only depends on valuation of free variables *)

let termsem_frees = prove
 (`!Gamma i t v1 v2.
      welltyped t /\ FST v1 = FST v2 /\
      (!x ty. VFREE_IN (holSyntax_Var x ty) t ==> SND v1 (x,ty) = SND v2
        (x,ty)) ==> (termsem0 mem) Gamma i v1 t = (termsem0 mem) Gamma i v2 t`,
  CHEAT_TAC);;

let typesem_frees = prove
 (`!ty tau1 tau2 delta'.
      (!a. MEM a (holSyntax_tyvars ty) ==> tau1 a = tau2 a) ==>
      typesem delta' tau1 ty = typesem delta' tau2 ty`,
  CHEAT_TAC);;

(* HOL4 holSemanticsExtraScript.sml:326-356: this statement as HOL4 prints
   it *)
let termsem_tyfrees = prove
 (`!(Gamma:(mlstring,num)fmap#(mlstring,type)fmap) (i:(mlstring->'U
  list->'U)#(mlstring->'U list->'U)) (t:holSyntax_term)
  (v1:(mlstring->'U)#(mlstring#type->'U))
  (v2:(mlstring->'U)#(mlstring#type->'U)) (tmenv:(mlstring,type)fmap).
  holSyntax_term_ok Gamma t /\ SND v1 = SND v2 /\ (!(a:mlstring). a IN
  set_of_list (tvars t) ==> FST v1 a = FST v2 a) /\ tmenv = SND Gamma ==>
  termsem0 (mem':'U->'U->bool) tmenv i v1 t = termsem0 mem' tmenv i v2 t`,
  CHEAT_TAC);;

(* semantics of substitution *)

let termsem_simple_subst = prove
 (`!tm ilist.
      welltyped tm /\
      DISJOINT (set_of_list (bv_names tm)) {y | ?ty u. VFREE_IN
        (holSyntax_Var y ty) u /\ MEM u (MAP FST ilist)} /\
      (!s s'. MEM (s',s) ilist ==> (?x ty. s = holSyntax_Var x ty
        /\ has_type s' ty)) ==>
      (!Gamma i v.
        (termsem0 mem) Gamma i v (simple_subst ilist tm) =
        (termsem0 mem) Gamma i
          (FST v,UPDATE_LIST (SND v)
                  (MAP ((holSyntax_dest_var ## (termsem0 mem) Gamma i v) o
                    (\(s',s). (s,s')))
                      (REVERSE ilist)))
          tm)`,
  CHEAT_TAC);;

let termsem_VSUBST = prove
 (`!tm ilist.
     welltyped tm /\
     (!s s'. MEM (s',s) ilist ==> (?x ty. s = holSyntax_Var x ty /\ has_type
       s' ty)) ==>
     (!Gamma i v.
      (termsem0 mem) Gamma i v (VSUBST ilist tm) =
      (termsem0 mem) Gamma i (FST v,UPDATE_LIST (SND v)
                   (MAP ((holSyntax_dest_var ## (termsem0 mem) Gamma i v) o
                     (\(s',s). (s,s')))
                     (REVERSE ilist))) tm)`,
  CHEAT_TAC);;

(* semantics of instantiation *)

(* HOL4 holSemanticsExtraScript.sml:470-518: this statement as HOL4 prints
   it *)
let termsem_simple_inst = prove
 (`!(Gamma:(mlstring,num)fmap#(mlstring,type)fmap) (tm:holSyntax_term)
  (tyin:(type#type) list) (tmenv:(mlstring,type)fmap). welltyped tm
  /\ holSyntax_term_ok Gamma tm /\ ALL_DISTINCT (bv_names tm) /\ DISJOINT
  (set_of_list (bv_names tm)) {(x:mlstring) | ?(ty:type). VFREE_IN
  (holSyntax_Var x ty) tm} /\ tmenv = SND Gamma ==> (!(i:(mlstring->'U
  list->'U)#(mlstring->'U list->'U)) (v:(mlstring->'U)#(mlstring#type->'U)).
  termsem0 (mem':'U->'U->bool) tmenv i v (simple_inst tyin tm) = termsem0
  mem' tmenv i ((\(x:mlstring). typesem (FST i) (FST v) (TYPE_SUBST tyin
  (holSyntax_Tyvar x))),(\((x:mlstring),(ty:type)). SND v (x,TYPE_SUBST tyin
  ty))) tm)`,
  CHEAT_TAC);;

(* HOL4 holSemanticsExtraScript.sml:520-546: this statement as HOL4 prints
   it *)
let termsem_INST = prove
 (`!(Gamma:(mlstring,num)fmap#(mlstring,type)fmap) (tm:holSyntax_term)
  (tyin:(type#type) list) (tmenv:(mlstring,type)fmap). holSyntax_term_ok
  Gamma tm /\ tmenv = SND Gamma ==> (!(i:(mlstring->'U
  list->'U)#(mlstring->'U list->'U)) (v:(mlstring->'U)#(mlstring#type->'U)).
  termsem0 (mem':'U->'U->bool) tmenv i v (holSyntax_INST tyin tm) = termsem0
  mem' tmenv i ((\(x:mlstring). typesem (FST i) (FST v) (TYPE_SUBST tyin
  (holSyntax_Tyvar x))),(\((x:mlstring),(ty:type)). SND v (x,TYPE_SUBST tyin
  ty))) tm)`,
  CHEAT_TAC);;

(* extending the context doesn't change the semantics *)

let termsem_extend = prove
 (`!tyenv tmenv tyenv' tmenv' tm.
      tmenv SUBMAP tmenv' /\
      holSyntax_term_ok (tyenv,tmenv) tm ==>
      (!i v. (termsem0 mem) tmenv' i v tm =
            (termsem0 mem) tmenv i v tm)`,
  CHEAT_TAC);;

let is_valuation_reduce = prove
 (`!tyenv tyenv' delta' v. tyenv SUBMAP tyenv' /\ (is_valuation0 mem) tyenv'
  delta' v ==>
    (is_valuation0 mem) tyenv delta' v`,
  CHEAT_TAC);;

let satisfies_extend = prove
 (`!tyenv tmenv tyenv' tmenv' tm i h c.
      tmenv SUBMAP tmenv' /\ tyenv SUBMAP tyenv' /\
      ALL (holSyntax_term_ok (tyenv,tmenv)) (CONS c h) /\ satisfies0 mem i
        ((tyenv,tmenv),h,c) ==> satisfies0 mem i ((tyenv',tmenv'),h,c)`,
  CHEAT_TAC);;

(* one interpretation being compatible with another in a signature *)

let equal_on_def = new_definition
  `equal_on (sig:(mlstring,num)fmap#(mlstring,type)fmap) i i' <=>
   (!name. name IN FDOM (FST sig) ==> (FST:(mlstring->'U
     list->'U)#(mlstring->'U list->'U)->mlstring->'U list->'U) i' name =
     (FST:(mlstring->'U list->'U)#(mlstring->'U list->'U)->mlstring->'U
     list->'U) i name) /\
   (!name. name IN FDOM (SND sig) ==> (SND:(mlstring->'U
     list->'U)#(mlstring->'U list->'U)->mlstring->'U list->'U) i' name =
     (SND:(mlstring->'U list->'U)#(mlstring->'U list->'U)->mlstring->'U
     list->'U) i name)`;;

let equal_on_refl = prove
 (`!sig i. equal_on sig i i`,
  CHEAT_TAC);;

let equal_on_sym = prove
 (`!sig i i'. equal_on sig i i' ==> equal_on sig i' i`,
  CHEAT_TAC);;

let equal_on_trans = prove
 (`!sig i1 i2 i3.
    equal_on sig i1 i2 /\ equal_on sig i2 i3 ==> equal_on sig i1 i3`,
  CHEAT_TAC);;

let equal_on_interprets = prove
 (`!sig i1 i2 name args ty m.
      equal_on sig i1 i2 /\ (interprets0 mem)
      ((SND:(mlstring->'U list->'U)#(mlstring->'U list->'U)->mlstring->'U
        list->'U) i1) name args m /\
      (FLOOKUP (SND sig) name = SOME ty) /\
      type_ok (FST sig) ty /\
      (set_of_list (holSyntax_tyvars ty) = set_of_list args) ==>
        (interprets0 mem)
      ((SND:(mlstring->'U list->'U)#(mlstring->'U list->'U)->mlstring->'U
        list->'U) i2) name args m`,
  CHEAT_TAC);;

let equal_on_reduce = prove
 (`!ls ctxt i i'.
    equal_on ((\(ctxt:holSyntax_update list). ((\ctxt. alist_to_fmap
      ((\ctxt. FLAT (MAP types_of_upd ctxt)) ctxt)) ctxt,(\ctxt. alist_to_fmap
      ((\ctxt. FLAT (MAP consts_of_upd ctxt)) ctxt)) ctxt)) (APPEND ls ctxt)) i
      i' /\
                 DISJOINT (FDOM ((\ctxt. alist_to_fmap ((\ctxt. FLAT (MAP
                   types_of_upd ctxt)) ctxt)) ls)) (FDOM ((\ctxt. alist_to_fmap
                   ((\ctxt. FLAT (MAP types_of_upd ctxt)) ctxt)) ctxt)) /\
                 DISJOINT (FDOM ((\ctxt. alist_to_fmap ((\ctxt. FLAT (MAP
                   consts_of_upd ctxt)) ctxt)) ls)) (FDOM ((\ctxt.
                   alist_to_fmap ((\ctxt. FLAT (MAP consts_of_upd ctxt))
                   ctxt)) ctxt)) ==> equal_on ((\(ctxt:holSyntax_update
                   list). ((\ctxt. alist_to_fmap ((\ctxt. FLAT (MAP
                   types_of_upd ctxt)) ctxt)) ctxt,(\ctxt. alist_to_fmap
                   ((\ctxt. FLAT (MAP consts_of_upd ctxt)) ctxt)) ctxt))
                   ctxt) i i'`,
  CHEAT_TAC);;

(* semantics only depends on interpretation of things in the term's signature *)

let typesem_sig = prove
 (`!ty tau delta'' delta' tyenv. type_ok tyenv ty /\ (!name. name IN FDOM tyenv
  ==> delta' name = delta'' name) ==>
                    typesem delta' tau ty = typesem delta'' tau ty`,
  CHEAT_TAC);;

(* HOL4 holSemanticsExtraScript.sml:657-694: this statement as HOL4 prints
   it *)
let termsem_sig = prove
 (`!(tm:holSyntax_term) (Gamma:(mlstring,num)fmap#(mlstring,type)fmap)
  (i:(mlstring->'U list->'U)#(mlstring->'U list->'U))
  (v:(mlstring->'U)#(mlstring#type->'U)) (i':(mlstring->'U
  list->'U)#(mlstring->'U list->'U)) (tmenv:(mlstring,type)fmap). is_std_sig
  Gamma /\ holSyntax_term_ok Gamma tm /\ tmenv = SND Gamma /\ equal_on Gamma
  i i' ==> termsem0 (mem':'U->'U->bool) tmenv i' v tm = termsem0 mem' tmenv i
  v tm`,
  CHEAT_TAC);;

let satisfies_sig = prove
 (`!i i' sig h c.
    is_std_sig sig /\
    ALL (holSyntax_term_ok sig) (CONS c h) /\
    equal_on sig i i' /\ satisfies0 mem i (sig,h,c) ==> satisfies0 mem i'
      (sig,h,c)`,
  CHEAT_TAC);;

(* valuations exist *)

let term_valuation_exists = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!tyenv delta' tau. (is_type_valuation0 mem) tau /\ (is_type_assignment0
      mem) tyenv delta' ==>
      (?sigma. (is_valuation0 mem) tyenv delta' (tau,sigma)))`,
  CHEAT_TAC);;

(* HOL4 holSemanticsExtraScript.sml:726-728: a theorem that HOL4 states as
   the value of an ML expression: is_type_valuation_exists *)

let valuation_exists = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!tyenv delta'. (is_type_assignment0 mem) tyenv delta' ==>
      (?v. (is_valuation0 mem) tyenv delta' v))`,
  CHEAT_TAC);;

let extend_valuation_exists = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!tysig delta' v tysig'.
    (is_valuation0 mem) tysig delta' v /\ tysig SUBMAP tysig' /\
    (is_type_assignment0 mem) tysig' delta' ==>
    (?v'. (is_valuation0 mem) tysig' delta' v' /\
         ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v' =
           (FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v) /\
         (!x ty. type_ok tysig ty ==>
           ((SND:(mlstring->'U)#(mlstring#type->'U)->mlstring#type->'U) v
           (x,ty) =
           (SND:(mlstring->'U)#(mlstring#type->'U)->mlstring#type->'U) v'
           (x,ty)))))`,
  CHEAT_TAC);;

let is_type_valuation_UPDATE_LIST = prove
 (`!t ls. (is_type_valuation0 mem) t /\ ALL ((\s. ?x. (mem:'U->'U->bool) x s) o
  SND) ls ==>
           (is_type_valuation0 mem) (UPDATE_LIST t ls)`,
  CHEAT_TAC);;

(* identity instance *)

let identity_instance = prove
 (`!tmenv (i:(mlstring->'U list->'U)#(mlstring->'U list->'U)) name ty tau.
  FLOOKUP tmenv name = SOME ty ==>
      instance tmenv i name ty = (\tau. (SND:(mlstring->'U
        list->'U)#(mlstring->'U list->'U)->mlstring->'U list->'U) i name (MAP
        tau (MAP implode (STRING_SORT (MAP explode (holSyntax_tyvars ty))))))`,
  CHEAT_TAC);;

(* special cases of interprets *)

(* HOL4 holSemanticsExtraScript.sml:780: the ML values that the definitions
   below antiquote *)
(* HOL4 holSemanticsExtraScript.sml:781-783: HOL4 computes this statement *)
let interprets_nil = prove
 (`is_set_theory (mem':'U->'U->bool) ==> (!(gamma:'a->'U list->'b) (name:'a)
  (f:'U list->'b). interprets0 mem' gamma name [] f <=> gamma name [] = f [])`,
  CHEAT_TAC);;

let interprets_one = prove
 (`(interprets0 mem)
      i name [v] f <=>
       (!x. (\s. ?x. (mem:'U->'U->bool) x s) x ==> (i name [x] = f [x]))`,
  CHEAT_TAC);;

(* for models, reducing the context *)

let is_type_assignment_reduce = prove
 (`!tyenv tyenv' delta'.
     tyenv SUBMAP tyenv' /\
     (is_type_assignment0 mem) tyenv' delta' ==>
     (is_type_assignment0 mem) tyenv delta'`,
  CHEAT_TAC);;

let is_term_assignment_reduce = prove
 (`!tmenv tmenv' delta' gamma.
     tmenv SUBMAP tmenv' /\
     (is_term_assignment0 mem) tmenv' delta' gamma ==>
     (is_term_assignment0 mem) tmenv delta' gamma`,
  CHEAT_TAC);;

let is_interpretation_reduce = prove
 (`!i tyenv tmenv tyenv' tmenv'.
     tyenv SUBMAP tyenv' /\ tmenv SUBMAP tmenv' /\
     (is_interpretation0 mem) (tyenv',tmenv') i ==>
     (is_interpretation0 mem) (tyenv,tmenv) i`,
  CHEAT_TAC);;

let is_valuation_extend_sig = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!tyenv tyenv' tyass v.
    (is_valuation0 mem) tyenv tyass v /\
    (is_type_assignment0 mem) tyenv' tyass /\
    tyenv SUBMAP tyenv' ==>
    (?v'.
      ((FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v' =
        (FST:(mlstring->'U)#(mlstring#type->'U)->mlstring->'U) v) /\
      (!ty. type_ok tyenv ty ==> (!x.
        (SND:(mlstring->'U)#(mlstring#type->'U)->mlstring#type->'U) v' (x,ty) =
        (SND:(mlstring->'U)#(mlstring#type->'U)->mlstring#type->'U) v (x,ty)))
        /\
      (is_valuation0 mem) tyenv' tyass v'))`,
  CHEAT_TAC);;

let satisfies_reduce = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!i tyenv tmenv tyenv' tmenv' h c.
      is_std_sig (tyenv,tmenv) /\
      tyenv SUBMAP tyenv' /\
      tmenv SUBMAP tmenv' /\
      ALL (holSyntax_term_ok (tyenv,tmenv)) (CONS c h) /\
      (is_type_assignment0 mem) tyenv' ((FST:(mlstring->'U
        list->'U)#(mlstring->'U list->'U)->mlstring->'U list->'U) i)
        /\ satisfies0 mem i ((tyenv',tmenv'),h,c) ==> satisfies0 mem i
        ((tyenv,tmenv),h,c))`,
  CHEAT_TAC);;

let models_reduce = prove
 (`is_set_theory (mem:'U->'U->bool) ==>
    (!i tyenv tmenv axs tyenv' tmenv' axs'.
     is_std_sig (tyenv,tmenv) /\
     tyenv SUBMAP tyenv' /\ tmenv SUBMAP tmenv' /\ (axs SUBSET axs')
       /\ models0 mem i ((tyenv',tmenv'),axs') /\
     (!p. p IN axs ==> (holSyntax_term_ok (tyenv,tmenv)) p) ==> models0
       mem i ((tyenv,tmenv),axs))`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["Bool";
   "Equal";
   "Fun";
   "mem";
   "subterm"];;

(* and the interface *)
let _ = unhide_overloads ();;
