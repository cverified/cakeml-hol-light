(* ======================================================== *)
(*  SexpProg: ported from HOL4's
    basis/SexpProgScript.sml
    A definition theory, with 2 definitions and 9 theorems.  Needed
    by basisProg.ml and candle_kernel_perms.ml.  *)
(* ======================================================== *)

(*
  Module for parsing and pretty-printing s-expressions.
*)

needs "basis/TextIOProg.ml";;
needs "basis/TextIOProof.ml";;
needs "basis/fsFFIProps.ml";;
(* forwardFD_o *)
needs "basis/mlbasicsProg.ml";;
(* Fail_exn *)
needs "basis/pure/mlsexp.ml";;
needs "basis/pure/mlstring.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfFFIType.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "lib/set_sep.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;
needs "translator/std_prelude.ml";;
(* OPTION_TYPE *)

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "SexpProg"
  ["TextIOProg"; "TextIOProof"; "cf"; "fsFFIProps"; "ml_prog";
   "ml_translator"; "mlbasicsProg"; "mlsexp"; "std_prelude"];;

let _ = do_list hide_constant ["exn"];;

(*--------------------------------------------------------------*
   Translation
 *--------------------------------------------------------------*)

(* HOL4 SexpProgScript.sml:24: ML code, not ported *)

(* HOL4 SexpProgScript.sml:26: ML code, not ported *)

(* Temporarily disable full type names to avoid mlsexp_sexp as the exported type name *)
(* HOL4 SexpProgScript.sml:29-30: ML code, not ported *)

(* Pretty printing function for s-expressions used by the REPL *)
(* HOL4 SexpProgScript.sml:33-41: ML code, not ported *)

(* We will define two functions to generate s-expressions:
   1. fromString, which is
       - simple,
       - fails with None (in the style of the SML basis)
       - translated from mlsexp.
   2. inputSexp, which is
       - efficient (buffered input),
       - fails with exceptions,
       - written in CakeML, proved equivalent to definitions in mlsexp using
         characteristic formulae (cf).

   OPT If needed, fromString can be made more efficient by using mlstring
     instead of a char list.
 *)

(* HOL4 SexpProgScript.sml:58: ML code, not ported *)

(* Shared, but private, helpers and types *)
(* HOL4 SexpProgScript.sml:61-62: ML code, not ported *)

(* Private helpers for fromString *)
(* HOL4 SexpProgScript.sml:65-67: ML code, not ported *)

(* HOL4 SexpProgScript.sml:69: ML code, not ported *)

(* lex_aux_ind, which the next block uses, is made by ML code of the source;
   this is its definition *)
let lex_aux_ind_def = new_definition
  `lex_aux_ind <=> (!(P:num->char list->mlsexp_token list->bool). (!(v11:num)
  (v12:char list) (v13:mlsexp_token list). (!(x10_v10_:char) (x9_v9_:char
  list). v12 = CONS x10_v10_ x9_v9_ ==> (isSpace x10_v10_ ==> P v11 x9_v9_
  v13) /\ (~(isSpace x10_v10_) ==> (x10_v10_ = CHR' 40 ==> P (v11 + 1) x9_v9_
  (CONS OPEN v13)) /\ (~(x10_v10_ = CHR' 40) ==> (x10_v10_ = CHR' 41 ==>
  (!(x1_n_:num). v11 = SUC x1_n_ ==> ~(SUC x1_n_ = 1) ==> P (SUC x1_n_ - 1)
  x9_v9_ (CONS CLOSE v13) /\ 1 <= SUC x1_n_)) /\ (~(x10_v10_ = CHR' 41) ==>
  (x10_v10_ = CHR' 34 ==> (!(x5_v6_:mlstring#char list). mlsexp_read_string
  x9_v9_ = INR x5_v6_ ==> (!(x4_v5_:mlstring) (x3_v4_:char list). x5_v6_ =
  (x4_v5_,x3_v4_) ==> (!(x2_n_:num). v11 = SUC x2_n_ ==> P (SUC x2_n_) x3_v4_
  (CONS (SYMBOL x4_v5_) v13))))) /\ (~(x10_v10_ = CHR' 34) ==>
  (!(x8_v8_:mlstring) (x7_v7_:char list). read_symbol x9_v9_ [x10_v10_] =
  (x8_v8_,x7_v7_) ==> (!(x6_n_:num). v11 = SUC x6_n_ ==> P (SUC x6_n_) x7_v7_
  (CONS (SYMBOL x8_v8_) v13)))))))) ==> P v11 v12 v13) ==> (!(v11:num)
  (v12:char list) (v13:mlsexp_token list). P v11 v12 v13))`;;

(* [local] *)
let lex_aux_ind = prove
 (`lex_aux_ind`,
  CHEAT_TAC);;

(* HOL4 SexpProgScript.sml:84: ML code, not ported *)

(* HOL4 SexpProgScript.sml:86-87: ML code, not ported *)

(* Private helpers for inputSexp *)
(* HOL4 SexpProgScript.sml:90-109: ML code, not ported *)

(* HOL4 SexpProgScript.sml:111-113: ML code, not ported *)

(* HOL4 SexpProgScript.sml:115-125: ML code, not ported *)

(* HOL4 SexpProgScript.sml:127-147: ML code, not ported *)

(* HOL4 SexpProgScript.sml:149-151: ML code, not ported *)

(* HOL4 SexpProgScript.sml:153: ML code, not ported *)

(* Exported functions *)
(* HOL4 SexpProgScript.sml:156-157: ML code, not ported *)

(* If we were 100% consistent, we should call this parse_imp. Since it isn't a
   neat name, and parse is already taken by the translated pure version, we
   use inputSexp. *)
(* HOL4 SexpProgScript.sml:162-167: ML code, not ported *)


(* HOL4 SexpProgScript.sml:170: ML code, not ported *)

(* HOL4 SexpProgScript.sml:172-182: ML code, not ported *)

(* str_every_side, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let str_every_side_def = new_specification ["str_every_side"] (prove
 (`?(str_every_side':(char->bool)->num->mlstring->bool). !(a0:char->bool)
  (a1:num) (a2:mlstring). str_every_side' a0 a1 a2 <=> (!(x1_n_:num). a1 =
  SUC x1_n_ ==> ((SUC x1_n_ < 1 + strlen a2 /\ 0 < strlen a2) /\ 1 <= SUC
  x1_n_) /\ (a0 (strsub a2 (SUC x1_n_ - 1)) ==> (T /\ str_every_side' a0 (SUC
  x1_n_ - 1) a2) /\ 1 <= SUC x1_n_))`,
  CHEAT_TAC));;

let str_every_side = prove
 (`!x n P. n <= strlen x ==> str_every_side P n x`,
  CHEAT_TAC);;

(* make_str_safe_side, which the next block uses, is made by ML code of the
   source; this is its definition *)
let make_str_safe_side_def = new_definition
  `make_str_safe_side (v1:mlstring) <=> ~(v1 = implode []) ==> str_every_side
  is_safe_char (strlen v1) v1`;;

(* [local] *)
let make_str_safe_side = prove
 (`!x. make_str_safe_side x = T`,
  CHEAT_TAC);;

(* HOL4 SexpProgScript.sml:198: ML code, not ported *)

(* HOL4 SexpProgScript.sml:200-201: ML code, not ported *)

(* HOL4 SexpProgScript.sml:203: ML code, not ported *)

(* HOL4 SexpProgScript.sml:205-206: ML code, not ported *)

(* HOL4 SexpProgScript.sml:208-211: ML code, not ported *)

(* HOL4 SexpProgScript.sml:213-214: ML code, not ported *)

(*--------------------------------------------------------------*
   Prove equivalence to mlsexp
 *--------------------------------------------------------------*)

(* HOL4 SexpProgScript.sml:220: ML code, not ported *)

let read_string_aux_imp_post_def = new_definition
  `read_string_aux_imp_post s acc fs is fd =
     (match read_string_aux s acc with INL (msg,rest) ->
          POSTe (\exn'. SEP_EXISTS (\k.
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (Fail_exn msg exn')))
      | INR (slit,rest) ->
          POSTv (\slitv. SEP_EXISTS (\k.
            STDIO (forwardFD fs fd k) *
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (STRING_TYPE slit slitv))))`;;

(* Can be used in read_string_aux_imp_spec to finish proofs about base cases.
 * k indicates how much we moved forward (passed to forwardFD) *)
(* HOL4 SexpProgScript.sml:238-240: a proof *)

(* Useful when finishing up recursive cases. Takes care of instantiating k in
 * forward fs fd k. *)
(* HOL4 SexpProgScript.sml:244-248: a proof *)

(* Sexp_read_string_aux_imp_v, which the next block uses, is made by ML code
   of the source; its value is a program that the port leaves out *)
let sexp_read_string_aux_imp_v_def = new_specification
  ["Sexp_read_string_aux_imp_v"] (prove
 (`?(Sexp_read_string_aux_imp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* [local] *)
let read_string_aux_imp_spec = prove
 (`!s acc accv p is fs fd.
     LIST_TYPE CHAR acc accv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       Sexp_read_string_aux_imp_v [is; accv]
       (STDIO fs * INSTREAM_STR fd is s fs)
       (read_string_aux_imp_post s acc fs is fd)`,
  CHEAT_TAC);;

(* Sexp_read_string_imp_v, which the next block uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let sexp_read_string_imp_v_def = new_specification
  ["Sexp_read_string_imp_v"] (prove
 (`?(Sexp_read_string_imp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let read_string_imp_spec = prove
 (`app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
  list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
  Sexp_read_string_imp_v [is]
     (STDIO fs * INSTREAM_STR fd is s fs)
     (match mlsexp_read_string s with INL (msg,rest) ->
          POSTe (\exn'. SEP_EXISTS (\k.
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (Fail_exn msg exn')))
      | INR (slit,rest) ->
          POSTv (\slitv. SEP_EXISTS (\k.
            STDIO (forwardFD fs fd k) *
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (STRING_TYPE slit slitv))))`,
  CHEAT_TAC);;

(* Sexp_read_symbol_imp_v, which the next block uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let sexp_read_symbol_imp_v_def = new_specification
  ["Sexp_read_symbol_imp_v"] (prove
 (`?(Sexp_read_symbol_imp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* [local] *)
let read_symbol_imp_spec = prove
 (`!s acc accv p is fs fd.
     LIST_TYPE CHAR acc accv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       Sexp_read_symbol_imp_v [is; accv]
       (STDIO fs * INSTREAM_STR fd is s fs)
       (match read_symbol s acc with (slit,rest) ->
            POSTv (\slitv. SEP_EXISTS (\k.
              STDIO (forwardFD fs fd k) *
              INSTREAM_STR fd is rest (forwardFD fs fd k) *
              cond (STRING_TYPE slit slitv))))`,
  CHEAT_TAC);;

(* MLSEXP_TOKEN_TYPE, which the next block uses, is made by ML code of the
   source; this is what HOL4 knows of it *)
let MLSEXP_TOKEN_TYPE_def = new_specification ["MLSEXP_TOKEN_TYPE"] (prove
 (`?(MLSEXP_TOKEN_TYPE':mlsexp_token->semanticPrimitives_v->bool).
  (!(x_1_x3_1_:mlstring) (v:semanticPrimitives_v). MLSEXP_TOKEN_TYPE' (SYMBOL
  x_1_x3_1_) v <=> (?(v3_1:semanticPrimitives_v). v = semanticPrimitives_Conv
  (SOME (TypeStamp (implode "Symbol") 18)) [v3_1] /\ STRING_TYPE x_1_x3_1_
  v3_1)) /\ (!(v:semanticPrimitives_v). MLSEXP_TOKEN_TYPE' CLOSE v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Close") 18)) [])
  /\ (!(v:semanticPrimitives_v). MLSEXP_TOKEN_TYPE' OPEN v <=> v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Open") 18)) [])`,
  CHEAT_TAC));;

let lex_aux_imp_post_def = new_definition
  `lex_aux_imp_post depth s acc fs is fd =
     (match mlsexp_lex_aux depth s acc with INL (msg,rest) ->
          POSTe (\exn'. SEP_EXISTS (\k.
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (Fail_exn msg exn')))
      | INR (toks,rest) ->
          POSTv (\tokvs. SEP_EXISTS (\k.
            STDIO (forwardFD fs fd k) *
            INSTREAM_STR fd is rest (forwardFD fs fd k) *
            cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))))`;;

(* HOL4 SexpProgScript.sml:440: ML code, not ported *)

(* Analogous to read_string_aux_imp_base_tac *)
(* HOL4 SexpProgScript.sml:443-446: a proof *)

(* Sexp_lex_aux_imp_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let sexp_lex_aux_imp_v_def = new_specification ["Sexp_lex_aux_imp_v"] (prove
 (`?(Sexp_lex_aux_imp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let lex_aux_imp_spec = prove
 (`!depth s acc depthv accv p is fs fd.
     NUM depth depthv /\ LIST_TYPE MLSEXP_TOKEN_TYPE acc accv ==>
     app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
       list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
       Sexp_lex_aux_imp_v [depthv; is; accv]
       (STDIO fs * INSTREAM_STR fd is s fs)
       (lex_aux_imp_post depth s acc fs is fd)`,
  CHEAT_TAC);;

(* Sexp_lex_imp_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let sexp_lex_imp_v_def = new_specification ["Sexp_lex_imp_v"] (prove
 (`?(Sexp_lex_imp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

let lex_imp_spec = prove
 (`app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
  list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
  Sexp_lex_imp_v [is]
     (STDIO fs * INSTREAM_STR fd is s fs)
     (match lex s with INL (msg,rest) ->
        POSTe (\exn'. SEP_EXISTS (\k.
          INSTREAM_STR fd is rest (forwardFD fs fd k) *
          cond (Fail_exn msg exn')))
      | INR (toks,rest) ->
        POSTv (\tokvs. SEP_EXISTS (\k.
          STDIO (forwardFD fs fd k) *
          INSTREAM_STR fd is rest (forwardFD fs fd k) *
          cond (LIST_TYPE MLSEXP_TOKEN_TYPE toks tokvs))))`,
  CHEAT_TAC);;

(* Sexp_inputSexp_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let Sexp_inputSexp_v_def = new_specification ["Sexp_inputSexp_v"] (prove
 (`?(Sexp_inputSexp_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* SEXP_TYPE, which the next block uses, is made by ML code of the source;
   this is what HOL4 knows of it *)
let SEXP_TYPE_def = new_specification ["SEXP_TYPE"] (prove
 (`?(SEXP_TYPE':mlsexp_sexp->semanticPrimitives_v->bool).
  (!(x_2_x2_1_:mlsexp_sexp list) (v:semanticPrimitives_v). SEXP_TYPE' (Expr
  x_2_x2_1_) v <=> (?(v2_1:semanticPrimitives_v). v = semanticPrimitives_Conv
  (SOME (TypeStamp (implode "Expr") 16)) [v2_1] /\ LIST_TYPE SEXP_TYPE'
  x_2_x2_1_ v2_1)) /\ (!(x_1_x1_1_:mlstring) (v:semanticPrimitives_v).
  SEXP_TYPE' (Atom x_1_x1_1_) v <=> (?(v1_1:semanticPrimitives_v). v =
  semanticPrimitives_Conv (SOME (TypeStamp (implode "Atom") 16)) [v1_1]
  /\ STRING_TYPE x_1_x1_1_ v1_1))`,
  CHEAT_TAC));;

let inputSexp_spec = prove
 (`app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
  list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
  Sexp_inputSexp_v [is]
     (STDIO fs * INSTREAM_STR fd is s fs)
     (match mlsexp_parse s with INL (msg,rest) ->
        POSTe (\exn'. SEP_EXISTS (\k.
          INSTREAM_STR fd is rest (forwardFD fs fd k) *
          cond (Fail_exn msg exn')))
      | INR (se,rest) ->
        POSTv (\sev. SEP_EXISTS (\k.
          STDIO (forwardFD fs fd k) *
          INSTREAM_STR fd is rest (forwardFD fs fd k) *
          cond (SEXP_TYPE se sev))))`,
  CHEAT_TAC);;

(* flatten_v, which another file uses, is made by ML code of the source; its
   value is a program that the port leaves out *)
let flatten_v_def = new_specification ["flatten_v"] (prove
 (`?(flatten_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* remove_all_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let remove_all_v_def = new_specification ["remove_all_v"] (prove
 (`?(remove_all_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* smart_remove_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let smart_remove_v_def = new_specification ["smart_remove_v"] (prove
 (`?(smart_remove_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* annotate_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let annotate_v_def = new_specification ["annotate_v"] (prove
 (`?(annotate_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* newlines_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let newlines_v_def = new_specification ["newlines_v"] (prove
 (`?(newlines_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* v2pretty_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let v2pretty_v_def = new_specification ["v2pretty_v"] (prove
 (`?(v2pretty_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* str_tree_to_strs_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let str_tree_to_strs_v_def = new_specification ["str_tree_to_strs_v"] (prove
 (`?(str_tree_to_strs_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* str_every_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let str_every_v_def = new_specification ["str_every_v"] (prove
 (`?(str_every_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* is_safe_char_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let is_safe_char_v_def = new_specification ["is_safe_char_v"] (prove
 (`?(is_safe_char_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* make_str_safe_v, which another file uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
let make_str_safe_v_def = new_specification ["make_str_safe_v"] (prove
 (`?(make_str_safe_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* sexp2tree_v, which another file uses, is made by ML code of the source;
   its value is a program that the port leaves out *)
let sexp2tree_v_def = new_specification ["sexp2tree_v"] (prove
 (`?(sexp2tree_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* sexp_to_pretty_string_v, which another file uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
let sexp_to_pretty_string_v_def = new_specification
  ["sexp_to_pretty_string_v"] (prove
 (`?(sexp_to_pretty_string_v':semanticPrimitives_v). T`,
  CHEAT_TAC));;

(* and the names it reads as variables are constants again *)
let _ = do_list unhide_constant
  ["exn"];;

(* and the interface *)
let _ = unhide_overloads ();;
