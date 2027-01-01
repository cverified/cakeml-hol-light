(* ======================================================== *)
(*  compute_eval: ported from HOL4's
    candle/prover/compute/compute_evalScript.sml
    A definition theory, with 23 definitions and 10 theorems.
    Needed by 7 files of the port.  *)
(* ======================================================== *)

(*
   Interpreter function for the Candle compute primitive.
 *)

needs "basis/pure/mlstring.ml";;
needs "candle/prover/compute/compute_syntax.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/monadic/holKernelProof.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "candle/standard/syntax/holSyntaxExtra.ml";;
needs "candle/syntax-lib/holSyntaxLib.ml";;
needs "lib/errorMonad.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "compute_eval"
  ["compute_syntax"; "holKernel"; "holKernelProof"; "holSyntax";
   "holSyntaxExtra"; "holSyntaxLib"; "ml_monadBase"];;

(* -------------------------------------------------------------------------
 * st_ex_monad setup
 * ------------------------------------------------------------------------- *)

(* HOL4 compute_evalScript.sml:18-25: ML code, not ported *)

(* HOL4 compute_evalScript.sml:31: the overload return, which the port
   expands *)
(* HOL4 compute_evalScript.sml:32: the overload failwith, which the port
   expands *)
(* HOL4 compute_evalScript.sml:33: the overload handle, which the port
   expands *)
(* HOL4 compute_evalScript.sml:34: the overload error, which the port
   expands *)
(* HOL4 compute_evalScript.sml:35: the overload timeout, which the port
   expands *)

(* -------------------------------------------------------------------------
 * Destructuring
 * ------------------------------------------------------------------------- *)

let dest_num_def,dest_num_ind = define_guess
  `compute_eval_dest_num tm =
     match tm with
       holSyntax_Const n t -> if tm = (holSyntax_Const (implode "_0")
         (holSyntax_Tyapp (implode "num") [])) then SOME 0 else NONE
     | holSyntax_Comb (holSyntax_Const nm t) r ->
         (match compute_eval_dest_num r with NONE -> NONE
         | SOME n -> if holSyntax_Const nm t = (holSyntax_Const (implode
           "BIT0") ((\s t. holSyntax_Tyapp (implode "fun") [s; t])
           (holSyntax_Tyapp (implode "num") []) (holSyntax_Tyapp (implode
           "num") []))) then SOME (2 * n)
                     else if holSyntax_Const nm t = (holSyntax_Const
                       (implode "BIT1") ((\s t. holSyntax_Tyapp (implode "fun")
                       [s; t]) (holSyntax_Tyapp (implode "num") [])
                       (holSyntax_Tyapp (implode "num") []))) then SOME (2 * n
                       + 1)
                     else NONE)
     | _ -> NONE`;;

let dest_numeral_def,dest_numeral_ind = define_guess
  `dest_numeral tm =
     match tm with
       holSyntax_Comb (holSyntax_Const n t) r ->
         if holSyntax_Const n t = (holSyntax_Const (implode "NUMERAL") ((\s
           t. holSyntax_Tyapp (implode "fun") [s; t]) (holSyntax_Tyapp (implode
           "num") []) (holSyntax_Tyapp (implode "num") []))) then
           match compute_eval_dest_num r with NONE -> raise_Failure (implode
             "dest_numeral")
           | SOME n -> st_ex_return n
         else raise_Failure (implode "dest_numeral")
     | _ -> raise_Failure (implode "dest_numeral")`;;

let dest_numeral_opt_def = new_definition
  `dest_numeral_opt tm =
     match tm with
       holSyntax_Comb (holSyntax_Const n t) r ->
         if holSyntax_Const n t = (holSyntax_Const (implode "NUMERAL") ((\s
           t. holSyntax_Tyapp (implode "fun") [s; t]) (holSyntax_Tyapp (implode
           "num") []) (holSyntax_Tyapp (implode "num") []))) then
           match compute_eval_dest_num r with NONE -> NONE
           | SOME n -> SOME n
         else NONE
     | _ -> NONE`;;

let dest_binary_def,dest_binary_ind = define_guess
  `dest_binary tm' tm =
     match tm with
       holSyntax_Comb (holSyntax_Comb (holSyntax_Const n t) l) r ->
         if tm' = holSyntax_Const n t then st_ex_return (l,r)
         else raise_Failure (implode "dest_binary")
     | _ -> raise_Failure (implode "dest_binary")`;;

let list_dest_comb_def,list_dest_comb_ind = define_guess
  `list_dest_comb sofar tm =
   match tm with
     holSyntax_Comb f x -> list_dest_comb (CONS x sofar) f
   | tm -> CONS tm sofar`;;

let list_dest_comb_not_nil = prove
 (`!sofar tm. ~(list_dest_comb sofar tm = [])`,
  CHEAT_TAC);;
add_simp list_dest_comb_not_nil;;

let list_dest_comb_folds_back = prove
 (`!sofar tm h t.
     list_dest_comb sofar tm = CONS h t ==>
       (?xs. t = APPEND xs sofar /\
            FOLDL holSyntax_Comb h xs = tm)`,
  CHEAT_TAC);;

let term_size_alt_def,term_size_alt_ind = define_guess
  `term_size_alt x1 =
   match x1 with
     holSyntax_Comb s t -> term_size_alt s + term_size_alt t
   | holSyntax_Abs s t -> term_size_alt s + term_size_alt t
   | _ -> 1`;;

let list_term_size_alt_def,list_term_size_alt_ind = define_guess
  `(list_term_size_alt [] = 0) /\
   (list_term_size_alt (CONS x xs) = term_size_alt x + list_term_size_alt
    xs)`;;

(* [local] *)
let list_dest_comb_term_size = prove
 (`!sofar tm res.
     list_dest_comb sofar tm = res ==>
       list_term_size_alt res = list_term_size_alt sofar + term_size_alt
         tm`,
  CHEAT_TAC);;

(* [local] *)
let list_term_size_MEM = prove
 (`MEM x xs ==> term_size_alt x <= list_term_size_alt xs`,
  CHEAT_TAC);;

let mapOption_def,mapOption_ind = define_guess
  `(mapOption f [] = SOME []) /\
   (mapOption f (CONS x xs) =
      match f x with NONE -> NONE
      | SOME y ->
          (match mapOption f xs with NONE -> NONE
          | SOME ys -> SOME (CONS y ys)))`;;

(* [defncong] *)
let mapOption_CONG = prove
 (`!xs ys f g.
     xs = ys /\
     (!x. MEM x xs ==> f x = g x) ==>
       mapOption f xs = mapOption g ys`,
  CHEAT_TAC);;

let mapOption_LENGTH = prove
 (`!xs ys. mapOption f xs = SOME ys ==> LENGTH xs = LENGTH ys`,
  CHEAT_TAC);;

(* HOL4 compute_evalScript.sml:167-252: this definition as HOL4 prints it *)
let dest_cexp_def = new_definition
  `dest_cexp (tm:holSyntax_term) = (match list_dest_comb [] tm with [] ->
  NONE | (CONS v4 args) -> (match v4 with holSyntax_Var n1 ty -> (match args
  with [] -> (if ty = holSyntax_Tyapp (implode "cval") [] then SOME
  (compute_syntax_Var n1) else NONE) | (CONS v44 v45) -> NONE) |
  holSyntax_Const n' ty' -> (if holSyntax_Const n' ty' = holSyntax_Const
  (implode "LET") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "cval") []]; holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode
  "cval") []; holSyntax_Tyapp (implode "cval") []]]) then (match args with
  [] -> NONE | (CONS v2 v310) -> (match v2 with holSyntax_Var v121 v131 ->
  NONE | holSyntax_Const v14 v15 -> NONE | holSyntax_Comb v16 v17 -> NONE |
  holSyntax_Abs v18 y -> (match v18 with holSyntax_Var s ty -> (match v310
  with [] -> NONE | (CONS x v39) -> (match v39 with [] -> (if ty =
  holSyntax_Tyapp (implode "cval") [] then (match dest_cexp x with NONE ->
  NONE | SOME p -> (match dest_cexp y with NONE -> NONE | SOME q -> SOME
  (compute_syntax_Let s p q))) else NONE) | (CONS v42 v43) -> NONE)) |
  holSyntax_Const v30 v31 -> NONE | holSyntax_Comb v32 v33 -> NONE |
  holSyntax_Abs v34 v35 -> NONE))) else (let vs = MAP (\(a:holSyntax_term).
  dest_cexp a) args in (match vs with [] -> (match mapOption I [] with NONE
  -> NONE | SOME cvs -> (if ty' = app_type (LENGTH cvs) then SOME
  (compute_syntax_App n' cvs) else NONE)) | (CONS arg v3) -> (match v3 with
  [] -> (if holSyntax_Const n' ty' = holSyntax_Const (implode "Cexp_num")
  (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "num") [];
  holSyntax_Tyapp (implode "cval") []]) then (match dest_numeral_opt (HD
  args) with NONE -> NONE | SOME n -> SOME (compute_syntax_Num n)) else (if
  ty' = holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval")
  []; holSyntax_Tyapp (implode "cval") []] then (match arg with NONE -> NONE
  | SOME cv -> (if holSyntax_Const n' ty' = holSyntax_Const (implode
  "Cexp_fst") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode
  "cval") []; holSyntax_Tyapp (implode "cval") []]) then SOME
  (compute_syntax_Uop Fst cv) else (if holSyntax_Const n' ty' =
  holSyntax_Const (implode "Cexp_snd") (holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval")
  []]) then SOME (compute_syntax_Uop Snd cv) else (if holSyntax_Const n' ty'
  = holSyntax_Const (implode "Cexp_ispair") (holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval")
  []]) then SOME (compute_syntax_Uop Ispair cv) else SOME
  (compute_syntax_App n' [cv]))))) else NONE)) | (CONS v6 v7) -> (match v6
  with NONE -> (match mapOption I (CONS arg (CONS NONE v7)) with NONE ->
  NONE | SOME cvs -> (if ty' = app_type (LENGTH cvs) then SOME
  (compute_syntax_App n' cvs) else NONE)) | SOME q -> (match v7 with [] ->
  (match arg with NONE -> (match mapOption I [NONE; SOME q] with NONE ->
  NONE | SOME cvs -> (if ty' = app_type (LENGTH cvs) then SOME
  (compute_syntax_App n' cvs) else NONE)) | SOME p -> (if holSyntax_Const n'
  ty' = holSyntax_Const (implode "Cexp_pair") (holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "cval") []]]) then SOME (compute_syntax_Pair p q) else (if holSyntax_Const
  n' ty' = holSyntax_Const (implode "Cexp_add") (holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "cval") []]]) then SOME (compute_syntax_Binop compute_syntax_Add p q) else
  (if holSyntax_Const n' ty' = holSyntax_Const (implode "Cexp_sub")
  (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "cval") []]]) then SOME (compute_syntax_Binop
  compute_syntax_Sub p q) else (if holSyntax_Const n' ty' = holSyntax_Const
  (implode "Cexp_mul") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "cval") []]]) then SOME
  (compute_syntax_Binop compute_syntax_Mul p q) else (if holSyntax_Const n'
  ty' = holSyntax_Const (implode "Cexp_div") (holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "fun") [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode
  "cval") []]]) then SOME (compute_syntax_Binop compute_syntax_Div p q) else
  (if holSyntax_Const n' ty' = holSyntax_Const (implode "Cexp_mod")
  (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "cval") []]]) then SOME (compute_syntax_Binop
  compute_syntax_Mod p q) else (if holSyntax_Const n' ty' = holSyntax_Const
  (implode "Cexp_less") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "cval") []]]) then SOME
  (compute_syntax_Binop compute_syntax_Less p q) else (if holSyntax_Const n'
  ty' = holSyntax_Const (implode "Cexp_eq") (holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval")
  []]]) then SOME (compute_syntax_Binop compute_syntax_Eq p q) else (if ty'
  = holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp (implode "cval") [];
  holSyntax_Tyapp (implode "cval") []]] then SOME (compute_syntax_App n' [p;
  q]) else NONE)))))))))) | (CONS v12 v13) -> (match v12 with NONE -> (match
  mapOption I (CONS arg (CONS (SOME q) (CONS NONE v13))) with NONE -> NONE |
  SOME cvs -> (if ty' = app_type (LENGTH cvs) then SOME (compute_syntax_App
  n' cvs) else NONE)) | SOME r -> (match v13 with [] -> (match arg with NONE
  -> (match mapOption I [NONE; SOME q; SOME r] with NONE -> NONE | SOME cvs
  -> (if ty' = app_type (LENGTH cvs) then SOME (compute_syntax_App n' cvs)
  else NONE)) | SOME p' -> (if holSyntax_Const n' ty' = holSyntax_Const
  (implode "Cexp_if") (holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "fun") [holSyntax_Tyapp
  (implode "cval") []; holSyntax_Tyapp (implode "cval") []]]]) then SOME
  (compute_syntax_If p' q r) else (if ty' = holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "fun")
  [holSyntax_Tyapp (implode "cval") []; holSyntax_Tyapp (implode "cval")
  []]]] then SOME (compute_syntax_App n' [p'; q; r]) else NONE))) | (CONS
  v20 v21) -> (match mapOption I (CONS arg (CONS (SOME q) (CONS (SOME r)
  (CONS v20 v21)))) with NONE -> NONE | SOME cvs -> (if ty' = app_type
  (LENGTH cvs) then SOME (compute_syntax_App n' cvs) else NONE)))))))))) |
  holSyntax_Comb v29 v36 -> NONE | holSyntax_Abs v37 v38 -> NONE))`;;

(* TODO use term_size and list_size as measure instead *)

(* HOL4 compute_evalScript.sml:256-261: this definition as HOL4 prints it *)
let compute_eval_do_arith_def = new_definition
  `compute_eval_do_arith opn x2 x3 =
     match (opn,x2,x3) with
       ((opn:num->num->num),compute_syntax_Num (m:num),compute_syntax_Num
         (n:num)) -> st_ex_return (compute_syntax_Num (opn m n))
     | (opn,compute_syntax_Num m,compute_syntax_Pair (v92:compute_exp)
       (v93:compute_exp)) -> st_ex_return (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_Var (v95:mlstring)) ->
       st_ex_return (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_App (v96:mlstring)
       (v97:compute_exp list)) -> st_ex_return (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_If (v98:compute_exp)
       (v99:compute_exp) (v100:compute_exp)) -> st_ex_return
       (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_Let (v101:mlstring)
       (v102:compute_exp) (v103:compute_exp)) -> st_ex_return
       (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_Uop (v104:uop)
       (v105:compute_exp)) -> st_ex_return (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Num m,compute_syntax_Binop
       (v106:compute_syntax_binop) (v107:compute_exp) (v108:compute_exp)) ->
       st_ex_return (compute_syntax_Num (opn m 0))
     | (opn,compute_syntax_Pair (v7:compute_exp)
       (v8:compute_exp),compute_syntax_Num n) -> st_ex_return
       (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_Var (v10:mlstring),compute_syntax_Num n) ->
       st_ex_return (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_App (v11:mlstring) (v12:compute_exp
       list),compute_syntax_Num n) -> st_ex_return (compute_syntax_Num (opn 0
       n))
     | (opn,compute_syntax_If (v13:compute_exp) (v14:compute_exp)
       (v15:compute_exp),compute_syntax_Num n) -> st_ex_return
       (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_Let (v16:mlstring) (v17:compute_exp)
       (v18:compute_exp),compute_syntax_Num n) -> st_ex_return
       (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_Uop (v19:uop)
       (v20:compute_exp),compute_syntax_Num n) -> st_ex_return
       (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_Binop (v21:compute_syntax_binop)
       (v22:compute_exp) (v23:compute_exp),compute_syntax_Num n) ->
       st_ex_return (compute_syntax_Num (opn 0 n))
     | (opn,compute_syntax_Pair (v24:compute_exp)
       (v25:compute_exp),compute_syntax_Pair (v58:compute_exp)
       (v59:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_Var (v61:mlstring))
       -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_App (v62:mlstring)
       (v63:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_If (v64:compute_exp)
       (v65:compute_exp) (v66:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_Let (v67:mlstring)
       (v68:compute_exp) (v69:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_Uop (v70:uop)
       (v71:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Pair v24 v25,compute_syntax_Binop
       (v72:compute_syntax_binop) (v73:compute_exp) (v74:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Var (v27:mlstring),compute_syntax_Pair
       (v143:compute_exp) (v144:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_Var (v146:mlstring)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_App (v147:mlstring)
       (v148:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_If (v149:compute_exp)
       (v150:compute_exp) (v151:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_Let (v152:mlstring)
       (v153:compute_exp) (v154:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_Uop (v155:uop)
       (v156:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Var v27,compute_syntax_Binop
       (v157:compute_syntax_binop) (v158:compute_exp) (v159:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_App (v28:mlstring) (v29:compute_exp
       list),compute_syntax_Pair (v177:compute_exp) (v178:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_Var (v180:mlstring))
       -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_App (v181:mlstring)
       (v182:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_If (v183:compute_exp)
       (v184:compute_exp) (v185:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_Let (v186:mlstring)
       (v187:compute_exp) (v188:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_Uop (v189:uop)
       (v190:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_App v28 v29,compute_syntax_Binop
       (v191:compute_syntax_binop) (v192:compute_exp) (v193:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If (v30:compute_exp) (v31:compute_exp)
       (v32:compute_exp),compute_syntax_Pair (v211:compute_exp)
       (v212:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_Var
       (v214:mlstring)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_App (v215:mlstring)
       (v216:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_If
       (v217:compute_exp) (v218:compute_exp) (v219:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_Let (v220:mlstring)
       (v221:compute_exp) (v222:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_Uop (v223:uop)
       (v224:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If v30 v31 v32,compute_syntax_Binop
       (v225:compute_syntax_binop) (v226:compute_exp) (v227:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let (v33:mlstring) (v34:compute_exp)
       (v35:compute_exp),compute_syntax_Pair (v245:compute_exp)
       (v246:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_Var
       (v248:mlstring)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_App
       (v249:mlstring) (v250:compute_exp list)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_If
       (v251:compute_exp) (v252:compute_exp) (v253:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_Let
       (v254:mlstring) (v255:compute_exp) (v256:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_Uop (v257:uop)
       (v258:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let v33 v34 v35,compute_syntax_Binop
       (v259:compute_syntax_binop) (v260:compute_exp) (v261:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop (v36:uop)
       (v37:compute_exp),compute_syntax_Pair (v279:compute_exp)
       (v280:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_Var (v282:mlstring))
       -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_App (v283:mlstring)
       (v284:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_If (v285:compute_exp)
       (v286:compute_exp) (v287:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_Let (v288:mlstring)
       (v289:compute_exp) (v290:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_Uop (v291:uop)
       (v292:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop v36 v37,compute_syntax_Binop
       (v293:compute_syntax_binop) (v294:compute_exp) (v295:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop (v38:compute_syntax_binop)
       (v39:compute_exp) (v40:compute_exp),compute_syntax_Pair
       (v313:compute_exp) (v314:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_Var
       (v316:mlstring)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_App
       (v317:mlstring) (v318:compute_exp list)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_If
       (v319:compute_exp) (v320:compute_exp) (v321:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_Let
       (v322:mlstring) (v323:compute_exp) (v324:compute_exp)) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_Uop (v325:uop)
       (v326:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop v38 v39 v40,compute_syntax_Binop
       (v327:compute_syntax_binop) (v328:compute_exp) (v329:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)`;;

(* HOL4 compute_evalScript.sml:263-266: this definition as HOL4 prints it *)
let do_reln_def = new_definition
  `do_reln opn x2' v1 =
     match (opn,x2',v1) with
       ((opn:num->num->bool),compute_syntax_Num (m:num),compute_syntax_Num
         (n:num)) -> st_ex_return (compute_syntax_Num (if opn m n then SUC 0
         else 0))
     | (opn,compute_syntax_Pair (v5:compute_exp)
       (v6:compute_exp),(v1:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Num (v7:num),compute_syntax_Pair
       (v39:compute_exp) (v40:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Num v7,compute_syntax_Var (v42:mlstring)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Num v7,compute_syntax_App (v43:mlstring)
       (v44:compute_exp list)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Num v7,compute_syntax_If (v45:compute_exp)
       (v46:compute_exp) (v47:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Num v7,compute_syntax_Let (v48:mlstring)
       (v49:compute_exp) (v50:compute_exp)) -> st_ex_return (compute_syntax_Num
       0)
     | (opn,compute_syntax_Num v7,compute_syntax_Uop (v51:uop)
       (v52:compute_exp)) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Num v7,compute_syntax_Binop
       (v53:compute_syntax_binop) (v54:compute_exp) (v55:compute_exp)) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Var (v8:mlstring),v1) -> st_ex_return
       (compute_syntax_Num 0)
     | (opn,compute_syntax_App (v9:mlstring) (v10:compute_exp list),v1) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_If (v11:compute_exp) (v12:compute_exp)
       (v13:compute_exp),v1) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Let (v14:mlstring) (v15:compute_exp)
       (v16:compute_exp),v1) -> st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Uop (v17:uop) (v18:compute_exp),v1) ->
       st_ex_return (compute_syntax_Num 0)
     | (opn,compute_syntax_Binop (v19:compute_syntax_binop)
       (v20:compute_exp) (v21:compute_exp),v1) -> st_ex_return
       (compute_syntax_Num 0)`;;

(* HOL4 compute_evalScript.sml:268-270: this definition as HOL4 prints it *)
let compute_eval_do_eq_def = new_definition
  `compute_eval_do_eq (p:'c) (q:'c) = st_ex_return (compute_syntax_Num (if p
  = q then SUC 0 else 0))`;;

let do_binop_def = define_cases
  `(do_binop compute_syntax_Add p q = compute_eval_do_arith (+) p q) /\
   (do_binop compute_syntax_Sub p q = compute_eval_do_arith (-) p q) /\
   (do_binop compute_syntax_Mul p q = compute_eval_do_arith (*) p q) /\
   (do_binop compute_syntax_Div p q = compute_eval_do_arith SAFEDIV p q) /\
   (do_binop compute_syntax_Mod p q = compute_eval_do_arith SAFEMOD p q) /\
   (do_binop compute_syntax_Less p q = do_reln (<) p q) /\
   (do_binop compute_syntax_Eq p q = compute_eval_do_eq p q)`;;

(* HOL4 compute_evalScript.sml:282-285: this definition as HOL4 prints it *)
let do_fst_def = define_cases
  `(do_fst (compute_syntax_Pair (p:compute_exp) (q:compute_exp)) =
    st_ex_return p) /\
   (do_fst (compute_syntax_Num (v2:num)) = st_ex_return (compute_syntax_Num
    0)) /\
   (do_fst (compute_syntax_Var (v3:mlstring)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_fst (compute_syntax_App (v4:mlstring) (v5:compute_exp list)) =
    st_ex_return (compute_syntax_Num 0)) /\
   (do_fst (compute_syntax_If (v6:compute_exp) (v7:compute_exp)
    (v8:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_fst (compute_syntax_Let (v9:mlstring) (v10:compute_exp)
    (v11:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_fst (compute_syntax_Uop (v12:uop) (v13:compute_exp)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_fst (compute_syntax_Binop (v14:compute_syntax_binop)
    (v15:compute_exp) (v16:compute_exp)) = st_ex_return
    (compute_syntax_Num 0))`;;

(* HOL4 compute_evalScript.sml:287-290: this definition as HOL4 prints it *)
let do_snd_def = define_cases
  `(do_snd (compute_syntax_Pair (p:compute_exp) (q:compute_exp)) =
    st_ex_return q) /\
   (do_snd (compute_syntax_Num (v2:num)) = st_ex_return (compute_syntax_Num
    0)) /\
   (do_snd (compute_syntax_Var (v3:mlstring)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_snd (compute_syntax_App (v4:mlstring) (v5:compute_exp list)) =
    st_ex_return (compute_syntax_Num 0)) /\
   (do_snd (compute_syntax_If (v6:compute_exp) (v7:compute_exp)
    (v8:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_snd (compute_syntax_Let (v9:mlstring) (v10:compute_exp)
    (v11:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_snd (compute_syntax_Uop (v12:uop) (v13:compute_exp)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_snd (compute_syntax_Binop (v14:compute_syntax_binop)
    (v15:compute_exp) (v16:compute_exp)) = st_ex_return
    (compute_syntax_Num 0))`;;

(* HOL4 compute_evalScript.sml:292-295: this definition as HOL4 prints it *)
let do_ispair_def = define_cases
  `(do_ispair (compute_syntax_Pair (p:compute_exp) (q:compute_exp)) =
    st_ex_return (compute_syntax_Num 1)) /\
   (do_ispair (compute_syntax_Num (v2:num)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_Var (v3:mlstring)) = st_ex_return
    (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_App (v4:mlstring) (v5:compute_exp list)) =
    st_ex_return (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_If (v6:compute_exp) (v7:compute_exp)
    (v8:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_Let (v9:mlstring) (v10:compute_exp)
    (v11:compute_exp)) = st_ex_return (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_Uop (v12:uop) (v13:compute_exp)) =
    st_ex_return (compute_syntax_Num 0)) /\
   (do_ispair (compute_syntax_Binop (v14:compute_syntax_binop)
    (v15:compute_exp) (v16:compute_exp)) = st_ex_return
    (compute_syntax_Num 0))`;;

let do_uop_def = define_cases
  `(do_uop Fst p = do_fst p) /\
   (do_uop Snd p = do_snd p) /\
   (do_uop Ispair p = do_ispair p)`;;

let compute_eval_map_def,compute_eval_map_ind = define_guess
  `(compute_eval_map f [] = st_ex_return []) /\
   (compute_eval_map f (CONS x xs) =
      st_ex_bind (f x) (\y. st_ex_bind (compute_eval_map f xs) (\ys.
         st_ex_return (CONS y ys))))`;;

(* [defncong] *)
let map_CONG = prove
 (`!xs ys f g.
     xs = ys /\
     (!x. MEM x xs ==> f x = g x) ==>
       compute_eval_map f xs = compute_eval_map g ys`,
  CHEAT_TAC);;

let map_LENGTH = prove
 (`!xs f ys s s'.
     compute_eval_map f xs s = (M_success ys,s') ==>
       LENGTH xs = LENGTH ys`,
  CHEAT_TAC);;

let map_thm = prove
 (`!xs f ys s s'.
     compute_eval_map f xs s = (M_success ys,s') ==>
       LENGTH xs = LENGTH ys /\
       (!n. n < LENGTH xs ==> (?r r'. f (EL n xs) r = (M_success (EL n
         ys),r')))`,
  CHEAT_TAC);;

(* -------------------------------------------------------------------------
 * Interpreter for compute values
 * ------------------------------------------------------------------------- *)

let check_def = new_definition
  `compute_eval_check P = if P then st_ex_return one else (raise_Failure
  (implode "error"))`;;

let compute_eval_option_def = new_definition
  `compute_eval_option f x = match f x with SOME r -> st_ex_return r | _ ->
  (raise_Failure (implode "error"))`;;

(* HOL4 compute_evalScript.sml:366-381: this definition as HOL4 prints it *)
make_size "compute_exp";;
let subst_def = define_cases
  `(compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Var (n:mlstring)) = (match ALOOKUP env n with NONE ->
    compute_syntax_Var n | SOME cv -> cv)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Num (n1:num)) = compute_syntax_Num n1) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Pair (p:compute_exp) (q:compute_exp)) =
    compute_syntax_Pair (compute_eval_subst env p) (compute_eval_subst env
    q)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Uop (uop:uop) p) = compute_syntax_Uop uop
    (compute_eval_subst env p)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Binop (bop:compute_syntax_binop) p q) =
    compute_syntax_Binop bop (compute_eval_subst env p) (compute_eval_subst
    env q)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_App (f:mlstring) (cs:compute_exp list)) =
    compute_syntax_App f (MAP (\(a:compute_exp). compute_eval_subst env a)
    cs)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list) (compute_syntax_If
    p q (r:compute_exp)) = compute_syntax_If (compute_eval_subst env p)
    (compute_eval_subst env q) (compute_eval_subst env r)) /\
   (compute_eval_subst (env:(mlstring#compute_exp) list)
    (compute_syntax_Let (s:mlstring) (x:compute_exp) (y:compute_exp)) =
    compute_syntax_Let s (compute_eval_subst env x) (compute_eval_subst
    (FILTER (\((n:mlstring),(x:compute_exp)). ~(n = s)) env) y))`;;

let subst_empty = prove
 (`compute_eval_subst [] x = x`,
  CHEAT_TAC);;
add_simp subst_empty;;

(* HOL4 compute_evalScript.sml:394-447: this definition as HOL4 prints it *)
let compute_eval_def = define_cases
  `(compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Var (s:mlstring)) = raise_Failure (implode "error")) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Num (n:num)) = st_ex_return (compute_syntax_Num n)) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Pair (p:compute_exp) (q:compute_exp)) = st_ex_bind
    (compute_eval ck ceqs p) (\(x:compute_exp). st_ex_bind (compute_eval ck
    ceqs q) (\(y:compute_exp). st_ex_return (compute_syntax_Pair x y)))) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Uop (uop:uop) p) = st_ex_bind (compute_eval ck ceqs p)
    (\(x:compute_exp). do_uop uop x)) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Binop (bop:compute_syntax_binop) p q) = st_ex_bind
    (compute_eval ck ceqs p) (\(x:compute_exp). st_ex_bind (compute_eval ck
    ceqs q) (\(y:compute_exp). do_binop bop x y))) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_App (f:mlstring) (cs:compute_exp list)) = (if ck = 0
    then raise_Failure (implode "timeout") else st_ex_bind
    (compute_eval_option (ALOOKUP ceqs) f) (\((args:mlstring
    list),(exp:compute_exp)). st_ex_ignore_bind (compute_eval_check (LENGTH
    args = LENGTH cs)) (st_ex_bind (compute_eval_list ck ceqs cs)
    (\(cs':compute_exp list). compute_eval (ck - 1) ceqs
    (compute_eval_subst (ZIP args cs') exp)))))) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_If p q (r:compute_exp)) = st_ex_bind (compute_eval ck
    ceqs p) (\(x:compute_exp). (match x with compute_syntax_Pair v17 v18 ->
    compute_eval ck ceqs r | compute_syntax_Num v19 -> num_CASE v19
    (compute_eval ck ceqs r) (\(v36:num). compute_eval ck ceqs q) |
    compute_syntax_Var v20 -> raise_Failure (implode "error") |
    compute_syntax_App v21 v22 -> raise_Failure (implode "error") |
    compute_syntax_If v23 v24 v25 -> raise_Failure (implode "error") |
    compute_syntax_Let v26 v27 v28 -> raise_Failure (implode "error") |
    compute_syntax_Uop v29 v30 -> raise_Failure (implode "error") |
    compute_syntax_Binop v31 v32 v33 -> raise_Failure (implode "error")))) /\
   (compute_eval (ck:num) (ceqs:(mlstring#mlstring list#compute_exp) list)
    (compute_syntax_Let s p q) = (if ck = 0 then raise_Failure (implode
    "timeout") else st_ex_bind (compute_eval ck ceqs p) (\(x:compute_exp).
    compute_eval (ck - 1) ceqs (compute_eval_subst [(s,x)] q)))) /\
   (compute_eval_list (ck:num) (ceqs:(mlstring#mlstring list#compute_exp)
    list) [] = st_ex_return []) /\
   (compute_eval_list (ck:num) (ceqs:(mlstring#mlstring list#compute_exp)
    list) (CONS (c:compute_exp) cs) = st_ex_bind (compute_eval ck ceqs c)
    (\(x:compute_exp). st_ex_bind (compute_eval_list ck ceqs cs)
    (\(xs:compute_exp list). st_ex_return (CONS x xs))))`;;

(* Let and App cases are modified below to get a more useful ind theorem *)
(* the termination relation that HOL4 gives is
     inv_image ((<) LEX (<))
                     (\x. match x with INL (ck,_,cv) -> (ck,compute_exp_size
                       cv)
                                  | INR (ck,_,cv) -> (ck,list_size
                                    compute_exp_size cv))
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
let compute_eval_ind_def,compute_eval_ind_ind = define_guess
  `(compute_eval_ind ck ceqs (compute_syntax_Var s) = (raise_Failure
    (implode "error"))) /\
   (compute_eval_ind ck ceqs (compute_syntax_Num n) = st_ex_return
    (((holSyntax_Tyapp (implode "num") []) n:compute_exp))) /\
   (compute_eval_ind ck ceqs (compute_syntax_Pair p q) =
      st_ex_bind (compute_eval_ind ck ceqs p) (\x. st_ex_bind
          (compute_eval_ind ck ceqs q) (\y.
        st_ex_return (compute_syntax_Pair x y)))) /\
   (compute_eval_ind ck ceqs (compute_syntax_Uop uop p) =
      st_ex_bind (compute_eval_ind ck ceqs p) (\x.
         do_uop uop x)) /\
   (compute_eval_ind ck ceqs (compute_syntax_Binop bop p q) =
      st_ex_bind (compute_eval_ind ck ceqs p) (\x. st_ex_bind
          (compute_eval_ind ck ceqs q) (\y.
        do_binop bop x y))) /\
   (compute_eval_ind ck ceqs (compute_syntax_App f cs) =
      (if ck = 0 then (raise_Failure (implode "timeout")) else st_ex_bind
          (compute_eval_option (ALOOKUP ceqs) f) (\(args,exp).
          st_ex_ignore_bind (compute_eval_check (LENGTH args = LENGTH cs))
              (st_ex_bind (compute_eval_ind_list ck ceqs cs) (\cs.
          compute_eval_ind (ck - 1) ceqs exp))))) /\
   (compute_eval_ind ck ceqs (compute_syntax_If p q r) =
      st_ex_bind (compute_eval_ind ck ceqs p) (\x.
        match x with (holSyntax_Tyapp (implode "num") []) 0 ->
            compute_eval_ind ck ceqs r
        | (holSyntax_Tyapp (implode "num") []) _ -> compute_eval_ind ck
            ceqs q
        | compute_syntax_Pair _ _ -> compute_eval_ind ck ceqs r
        | _ -> (raise_Failure (implode "error")))) /\
   (compute_eval_ind ck ceqs (compute_syntax_Let s p q) =
      (if ck = 0 then (raise_Failure (implode "timeout")) else st_ex_bind
          (compute_eval_ind ck ceqs p) (\x.
          compute_eval_ind (ck - 1) ceqs q))) /\
   (compute_eval_ind_list ck ceqs [] = st_ex_return []) /\
   (compute_eval_ind_list ck ceqs (CONS c cs) =
      st_ex_bind (compute_eval_ind ck ceqs c) (\x. st_ex_bind
          (compute_eval_ind_list ck ceqs cs) (\xs.
        st_ex_return (CONS x xs))))`;;

(* HOL4 compute_evalScript.sml:505: ML code, not ported *)

(* and the interface *)
let _ = unhide_overloads ();;
