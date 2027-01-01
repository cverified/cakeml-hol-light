(* ======================================================== *)
(*  Word8ArrayProof: ported from HOL4's
    basis/Word8ArrayProofScript.sml
    A proof theory, with 1 definition and 13 theorems.  Needed by
    CommandLineProof.ml, MarshallingProg.ml and TextIOProof.ml.  *)
(* ======================================================== *)

(*
  Proof about the code in the byte-array module Word8Array.
*)

needs "basis/Word8ArrayProg.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "lib/set_sep.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "Word8ArrayProof"
  ["Word8ArrayProg"; "cf"; "ml_prog"; "ml_translator"];;

let _ = do_list hide_constant ["fv"];;

(* HOL4 Word8ArrayProofScript.sml:10: ML code, not ported *)

(* HOL4 Word8ArrayProofScript.sml:12: ML code, not ported *)

(* HOL4 Word8ArrayProofScript.sml:14-29: a proof *)

cake_declare "Word8Array_array_v" `:semanticPrimitives_v`;;

let w8array_alloc_spec = prove
 (`!n nv w wv.
     NUM n nv /\ WORD w wv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_array_v) [nv; wv]
       emp (POSTv (\v. W8ARRAY v (REPLICATE n w)))`,
  CHEAT_TAC);;

cake_declare "Word8Array_sub_v" `:semanticPrimitives_v`;;

let w8array_sub_spec = prove
 (`!a av n nv.
     NUM n nv /\ n < LENGTH a ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_sub_v) [av; nv]
       (W8ARRAY av a) (POSTv (\v. cond (WORD (EL n a) v) * W8ARRAY av a))`,
  CHEAT_TAC);;

cake_declare "Word8Array_length_v" `:semanticPrimitives_v`;;

let w8array_length_spec = prove
 (`!a av.
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_length_v) [av]
       (W8ARRAY av a) (POSTv (\v. cond (NUM (LENGTH a) v) * W8ARRAY av a))`,
  CHEAT_TAC);;

cake_declare "Word8Array_update_v" `:semanticPrimitives_v`;;

let w8array_update_spec = prove
 (`!a av n nv w wv.
     NUM n nv /\ n < LENGTH a /\ WORD w wv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_update_v)
       [av; nv; wv]
       (W8ARRAY av a)
       (POSTv (\v. cond (UNIT_TYPE one v) * W8ARRAY av (LUPDATE w n a)))`,
  CHEAT_TAC);;

cake_declare "Word8Array_copy_v" `:semanticPrimitives_v`;;

let w8array_copy_spec = prove
 (`!src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src /\
     dstoff + len <= LENGTH dst ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_copy_v)
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (W8ARRAY srcv src * W8ARRAY dstv dst)
       (POSTv (\v. cond (UNIT_TYPE one v) * W8ARRAY srcv src *
                 W8ARRAY dstv (APPEND (APPEND (TAKE dstoff dst)
                              (TAKE len (DROP srcoff src)))
                              (DROP (dstoff + len) dst))))`,
  CHEAT_TAC);;

cake_declare "Word8Array_copyVec_v" `:semanticPrimitives_v`;;

let w8array_copyVec_spec = prove
 (`!src srcv srcoff srcoffv len lenv dst dstv dstoff dstoffv.
     NUM srcoff srcoffv /\ NUM dstoff dstoffv /\ NUM len lenv /\ STRING_TYPE
       src srcv /\
     srcoff + len <= strlen src /\
     dstoff + len <= LENGTH dst ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_copyVec_v)
       [srcv; srcoffv; lenv; dstv; dstoffv]
       (W8ARRAY dstv dst)
       (POSTv (\v. cond (UNIT_TYPE one v) *
                 W8ARRAY dstv (APPEND (APPEND (TAKE dstoff dst)
                              (MAP (n2w o ORD) (explode (substring src
                                srcoff len))))
                              (DROP (dstoff + len) dst))))`,
  CHEAT_TAC);;

cake_declare "Word8Array_substring_v" `:semanticPrimitives_v`;;

let w8array_substring_spec = prove
 (`!src srcv srcoff srcoffv len lenv.
     NUM srcoff srcoffv /\ NUM len lenv /\
     srcoff + len <= LENGTH src ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       (Word8Array_substring_v)
       [srcv; srcoffv; lenv]
       (W8ARRAY srcv src)
       (POSTv (\v. cond (STRING_TYPE (implode (MAP (CHR o w2n) (TAKE len
         (DROP srcoff src)))) v) *
                 W8ARRAY srcv src))`,
  CHEAT_TAC);;

let Word8ArrayProof_findi_def,Word8ArrayProof_findi_ind = define_guess
  `(Word8ArrayProof_findi f [] = NONE) /\
   (Word8ArrayProof_findi f (CONS x xs) =
      if (f x) then SOME ((0:num),x) else match Word8ArrayProof_findi f xs
          with NONE -> NONE
        | SOME (n,x) -> SOME (n + 1,x))`;;

let findi_spec_SOME = prove
 (`!f arr i.
   Word8ArrayProof_findi f arr = SOME (i,x) ==>
     EL i arr = x /\
     f (EL i arr) /\ (!m. m < i ==> ~(f (EL m arr))) /\ i < LENGTH (arr)`,
  CHEAT_TAC);;

let findi_spec_SOME_rev = prove
 (`!i arr f.
     EL i arr = x /\
     i < LENGTH (arr) /\ f (EL i arr) /\ (!m. m < i ==> ~(f (EL m arr))) ==>
     Word8ArrayProof_findi f arr = SOME (i,x)`,
  CHEAT_TAC);;

let findi_spec_NONE = prove
 (`!f arr i.
   Word8ArrayProof_findi f arr = NONE ==>
     (!i. i < LENGTH arr ==> ~(f (EL i arr)))`,
  CHEAT_TAC);;

let findi_spec_NONE_rev = prove
 (`!f arr i.
     (!i. i < LENGTH arr ==> ~(f (EL i arr))) ==>
     Word8ArrayProof_findi f arr = NONE`,
  CHEAT_TAC);;

let w8array_find_aux_spec = prove
 (`!arr arrv f fv' av n nv old p.
     Word8ArrayProof_findi f old = NONE /\
     (Arrow (WORD:word8->semanticPrimitives_v->bool) BOOL) f fv' /\ NUM
       (LENGTH arr + LENGTH old) av /\ NUM (LENGTH old) nv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       Word8Array_findi_aux_v
       [fv'; arrv; av; nv]
       (W8ARRAY arrv (APPEND old arr))
       (POSTv (\v. W8ARRAY arrv (APPEND old arr) *
           cond (OPTION_TYPE (PAIR_TYPE NUM
             (WORD:word8->semanticPrimitives_v->bool)) (Word8ArrayProof_findi
             f (APPEND old arr)) v)))`,
  CHEAT_TAC);;

let w8array_find_spec = prove
 (`!f fv' arr arrv.
     (Arrow (WORD:word8->semanticPrimitives_v->bool) BOOL) f fv' ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       Word8Array_findi_v [fv'; arrv]
       (W8ARRAY arrv arr)
       (POSTv (\v. W8ARRAY arrv arr *
           cond (OPTION_TYPE (PAIR_TYPE NUM
             (WORD:word8->semanticPrimitives_v->bool)) (Word8ArrayProof_findi
             f arr) v)))`,
  CHEAT_TAC);;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["fv"];;

(* and the interface *)
let _ = unhide_overloads ();;
