(* ======================================================== *)
(*  errorMonad: ported from HOL4's
    src/monad/more_monads/errorMonadScript.sml
    A HOL4 library theory, of which the port has the definitions
    that CakeML needs.  Needed by compiler.ml, errorLogMonad.ml and
    panStatic.ml.  *)
(* ======================================================== *)

(* this file needs nothing of the port *)

(* of no theory of the port: what it registers is in the scope of every file *)
let _ = cake_library ();;

let errorMonad_error_INDUCT,errorMonad_error_RECURSION = define_datatype
  "errorMonad_error =
     errorMonad_return ('a)
   | errorMonad_error ('e)";;

let bind_def = define_cases
  `(errorMonad_bind (errorMonad_return v) f = f v) /\
   (errorMonad_bind (errorMonad_error e) f = errorMonad_error e)`;;
add_simp bind_def;;
