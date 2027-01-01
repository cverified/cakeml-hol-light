(* ======================================================== *)
(*  compute_pmatch: ported from HOL4's
    candle/prover/compute/compute_pmatchScript.sml
    A definition theory, with no definitions and 6 theorems.  Needed
    by candle_kernelProg.ml.  *)
(* ======================================================== *)

(*
  Pmatch definitions for functions in computeScript.sml.
 *)

needs "basis/pure/mlstring.ml";;
needs "candle/prover/compute/compute.ml";;
needs "candle/prover/compute/compute_eval.ml";;
needs "candle/prover/compute/compute_syntax.ml";;
needs "candle/standard/monadic/holKernel.ml";;
needs "candle/standard/syntax/holSyntax.ml";;
needs "translator/monadic/monad_base/ml_monadBase.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "compute_pmatch"
  ["compute"; "compute_eval"; "compute_syntax"];;

(* this file reads the name of a record field as a variable and
   needs the accessors of that field as well, so only these
   pairs come out of the interface *)
let _ = hide_overloads
  ["return","errorLogMonad_return";
   "return","errorMonad_return"];;

let dest_num_PMATCH = prove
 (`!tm.
     compute_eval_dest_num tm =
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
                         (implode "BIT1") ((\s t. holSyntax_Tyapp (implode
                         "fun") [s; t]) (holSyntax_Tyapp (implode "num") [])
                         (holSyntax_Tyapp (implode "num") []))) then SOME (2 *
                         n + 1)
                       else NONE)
       | _ -> NONE`,
  CHEAT_TAC);;

let dest_numeral_PMATCH = prove
 (`!tm.
     dest_numeral tm =
       match tm with
         holSyntax_Comb (holSyntax_Const n t) r ->
           if holSyntax_Const n t = (holSyntax_Const (implode "NUMERAL")
             ((\s t. holSyntax_Tyapp (implode "fun") [s; t]) (holSyntax_Tyapp
             (implode "num") []) (holSyntax_Tyapp (implode "num") []))) then
             match compute_eval_dest_num r with NONE -> raise_Failure
               (implode "dest_numeral")
             | SOME n -> st_ex_return n
           else raise_Failure (implode "dest_numeral")
       | _ -> raise_Failure (implode "dest_numeral")`,
  CHEAT_TAC);;

let dest_binary_PMATCH = prove
 (`!tm' tm.
     dest_binary tm' tm =
       match tm with
         holSyntax_Comb (holSyntax_Comb (holSyntax_Const n t) l) r ->
           if tm' = holSyntax_Const n t then st_ex_return (l,r)
           else raise_Failure (implode "dest_binary")
       | _ -> raise_Failure (implode "dest_binary")`,
  CHEAT_TAC);;

let dest_numeral_opt_PMATCH = prove
 (`!tm.
     dest_numeral_opt tm =
       match tm with
         holSyntax_Comb (holSyntax_Const n t) r ->
           if holSyntax_Const n t = (holSyntax_Const (implode "NUMERAL")
             ((\s t. holSyntax_Tyapp (implode "fun") [s; t]) (holSyntax_Tyapp
             (implode "num") []) (holSyntax_Tyapp (implode "num") []))) then
             match compute_eval_dest_num r with NONE -> NONE
             | SOME n -> SOME n
           else NONE
       | _ -> NONE`,
  CHEAT_TAC);;

let do_arith_PMATCH = prove
 (`!t1 t2.
     compute_eval_do_arith op t1 t2 =
       match t1 with compute_syntax_Num n ->
         (match t2 with compute_syntax_Num m -> st_ex_return
           (compute_syntax_Num (op n m))
          | _ -> st_ex_return (compute_syntax_Num (op n 0)))
       | _ ->
         (match t2 with compute_syntax_Num m -> st_ex_return
           (compute_syntax_Num (op 0 m))
          | _ -> st_ex_return (compute_syntax_Num 0))`,
  CHEAT_TAC);;

let do_reln_PMATCH = prove
 (`!t1 t2.
     do_reln op t1 t2 =
       match t1 with compute_syntax_Num n ->
         (match t2 with compute_syntax_Num m -> st_ex_return
           (compute_syntax_Num (if op n m then SUC 0 else 0))
          | _ -> st_ex_return (compute_syntax_Num 0))
       | _ -> st_ex_return (compute_syntax_Num 0)`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
