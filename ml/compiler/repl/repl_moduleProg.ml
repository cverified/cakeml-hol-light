(* ======================================================== *)
(*  repl_moduleProg: ported from HOL4's
    compiler/repl/repl_moduleProgScript.sml
    A definition theory, with 2 definitions and 9 theorems.  Needed
    by replProof.ml, repl_init.ml, repl_init_envProg.ml,
    repl_init_types.ml and source_to_flatProof.ml.  *)
(* ======================================================== *)

(*
  This file defines two modules:
  - Repl, for the configurable part of the REPL,
  - Interrupt, for the INT signal polling mechanism, which raises the
    Interrupt exception.

  Note that this file does not contain the code for the main loop of the REPL
  (which is at the end of bootstrap translation).

  This Repl module defines some references:
   - Repl.isEOF : bool ref
      -- true means that all user input has been read (e.g. if we have
         reached the end of stdin)
   - Repl.nextString : string ref
      -- contains the next user input (if isEOF is false)
   - Repl.readNextString : (unit -> unit) ref
      -- the function that the Repl uses to read user input; it is this
         function that assigns new values to Repl.isEOF and Repl.nextString
   - Repl.exn : exn
      -- the most recent exception to propagate to the top

  At runtine, users are allowed (encouraged?) to change these references.

  The Interrupt module contains:
  - Interrupt.check : unit -> unit
    -- This function checks whether an INT signal has been trapped by the
       runtime, and raises the Interrupt exception (defined outside of this
       module) if that has happened. Users are responsible of calling
       Interrupt.poll at the start of functions that might loop forever, or
       the interrupt will not be detected.
  - Interrupt.poll : unit -> unit
    -- Same as above, but here the checks are performed with a
       frequency controlled by another reference:
  - Interrupt.freq : int ref
    -- Default value is 1000, meaning that the FFI call occurs after 1000 steps.
       All values below 1 are treated as 1.

*)

needs "basis/CharProg.ml";;
needs "basis/DoubleProg.ml";;
needs "basis/IntProg.ml";;
needs "basis/MapProg.ml";;
needs "basis/PrettyPrinterProg.ml";;
needs "basis/SetProg.ml";;
needs "basis/TextIOProg.ml";;
needs "basis/TextIOProof.ml";;
needs "basis/pure/mllist.ml";;
needs "basis/pure/mlstring.ml";;
needs "candle/prover/candle_kernelProg.ml";;
needs "candle/standard/ml_kernel/ml_hol_kernel_funsProg.ml";;
needs "characteristic/cfApp.ml";;
needs "characteristic/cfHeapsBase.ml";;
needs "lib/set_sep.ml";;
needs "semantics/ast.ml";;
needs "semantics/ffi/ffi.ml";;
needs "semantics/semanticPrimitives.ml";;
needs "translator/ml_translator.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "repl_moduleProg"
  ["candle_kernelProg"; "cf"; "ml_prog"; "ml_translator"];;

(* HOL4 repl_moduleProgScript.sml:45: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:47-63: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:65-67: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:69: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:71: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:73-88: the ML values that the definitions
   below antiquote *)

(* count_init_val, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "count_init_val" `:semanticPrimitives_v`;;

(* count_loc, which the next block uses, is made by ML code of the source;
   no theorem of HOL4 is its definition *)
cake_declare "count_loc" `:semanticPrimitives_v`;;

(* HOL4 repl_moduleProgScript.sml:90: HOL4 computes this statement *)
let count_eval_thm = prove
 (`INT (&1000) count_init_val /\ count_loc = semanticPrimitives_Loc T (LENGTH
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND exp_for_dec_enc_refs padlen_dec_refs) maxsmall_dec_refs)
  pp_fun_refs) some_chars_vector_refs) MapProg_ratio_refs)
  MapProg_delta_refs) empty_refs) SetProg_ratio_refs) SetProg_delta_refs)
  empty_1_refs) [semanticPrimitives_W8array [n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0]])
  flt_max_refs) maxulp_refs) twicemaxulp_refs) posinf64_refs) neginf64_refs)
  posmin64_refs) poszero64_refs) [semanticPrimitives_W8array [n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0]]) stdout_refs) stderr_refs) raw_stdin_refs)
  init_type_constants_refs) [semanticPrimitives_Refv init_type_constants_v])
  init_term_constants_refs) [semanticPrimitives_Refv init_term_constants_v])
  init_axioms_refs) [semanticPrimitives_Refv init_axioms_v])
  init_context_refs) [semanticPrimitives_Refv init_context_v]) bool_ty_refs)
  aty_refs) bty_refs) compute_thms_refs) compute_default_clock_refs)
  cv_t_refs) cv_f_refs) [semanticPrimitives_W8array [n2w 0]]))`,
  CHEAT_TAC);;

(* HOL4 repl_moduleProgScript.sml:92: ML code, not ported *)

(* freq_init_val, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "freq_init_val" `:semanticPrimitives_v`;;

(* freq_loc, which the next block uses, is made by ML code of the source; no
   theorem of HOL4 is its definition *)
cake_declare "freq_loc" `:semanticPrimitives_v`;;

(* HOL4 repl_moduleProgScript.sml:94: HOL4 computes this statement *)
let freq_eval_thm = prove
 (`INT (&1000) freq_init_val /\ freq_loc = semanticPrimitives_Loc T (LENGTH
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND (APPEND
  (APPEND (APPEND (APPEND exp_for_dec_enc_refs padlen_dec_refs)
  maxsmall_dec_refs) pp_fun_refs) some_chars_vector_refs) MapProg_ratio_refs)
  MapProg_delta_refs) empty_refs) SetProg_ratio_refs) SetProg_delta_refs)
  empty_1_refs) [semanticPrimitives_W8array [n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0]])
  flt_max_refs) maxulp_refs) twicemaxulp_refs) posinf64_refs) neginf64_refs)
  posmin64_refs) poszero64_refs) [semanticPrimitives_W8array [n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0;
  n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w 0; n2w
  0; n2w 0; n2w 0]]) stdout_refs) stderr_refs) raw_stdin_refs)
  init_type_constants_refs) [semanticPrimitives_Refv init_type_constants_v])
  init_term_constants_refs) [semanticPrimitives_Refv init_term_constants_v])
  init_axioms_refs) [semanticPrimitives_Refv init_axioms_v])
  init_context_refs) [semanticPrimitives_Refv init_context_v]) bool_ty_refs)
  aty_refs) bty_refs) compute_thms_refs) compute_default_clock_refs)
  cv_t_refs) cv_f_refs) [semanticPrimitives_W8array [n2w 0]])
  [semanticPrimitives_Refv count_init_val]))`,
  CHEAT_TAC);;

(* HOL4 repl_moduleProgScript.sml:96: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:98-106: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:108: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:110-118: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:120: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:122: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:124-125: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:127: ML code, not ported *)

(* declares: val exn = ref Bind; *)
(* HOL4 repl_moduleProgScript.sml:130-146: the ML values that the
   definitions below antiquote *)

(* exn, which the next block uses, is made by ML code of the source; this is
   its definition *)
let exn_def = new_definition
  `exn = semanticPrimitives_Loc T 9`;;

(* HOL4 repl_moduleProgScript.sml:148: HOL4 computes this statement *)
(* exn_def[allow_rebind] *)
let repl_moduleProg_exn_def = prove
 (`exn = semanticPrimitives_Loc T 9`,
  CHEAT_TAC);;
(* isEOF_init_val, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "isEOF_init_val" `:semanticPrimitives_v`;;

(* isEOF_loc, which the next block uses, is made by ML code of the source;
   no theorem of HOL4 is its definition *)
cake_declare "isEOF_loc" `:semanticPrimitives_v`;;

(* HOL4 repl_moduleProgScript.sml:149: HOL4 computes this statement *)
(* [allow_rebind] *)
let isEOF_def = prove
 (`BOOL F isEOF_init_val /\ isEOF_loc = semanticPrimitives_Loc T 10`,
  CHEAT_TAC);;
(* nextString_init_val, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "nextString_init_val" `:semanticPrimitives_v`;;

(* nextString_loc, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "nextString_loc" `:semanticPrimitives_v`;;

(* HOL4 repl_moduleProgScript.sml:150: HOL4 computes this statement *)
(* [allow_rebind] *)
let nextString_def = prove
 (`STRING_TYPE (implode []) nextString_init_val /\ nextString_loc =
  semanticPrimitives_Loc T 11`,
  CHEAT_TAC);;
(* errorMessage_init_val, which the next block uses, is made by ML code of
   the source; no theorem of HOL4 is its definition *)
cake_declare "errorMessage_init_val" `:semanticPrimitives_v`;;

(* errorMessage_loc, which the next block uses, is made by ML code of the
   source; no theorem of HOL4 is its definition *)
cake_declare "errorMessage_loc" `:semanticPrimitives_v`;;

(* HOL4 repl_moduleProgScript.sml:151: HOL4 computes this statement *)
(* [allow_rebind] *)
let errorMessage_def = prove
 (`STRING_TYPE (implode []) errorMessage_init_val /\ errorMessage_loc =
  semanticPrimitives_Loc T 12`,
  CHEAT_TAC);;

(* HOL4 repl_moduleProgScript.sml:153: ML code, not ported *)

let char_cons_def = new_definition
  `char_cons (x:char) l = CONS x (l:char list)`;;

(* HOL4 repl_moduleProgScript.sml:159-160: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:162: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:164-170: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:172: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:174-183: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:185: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:187-189: ML code, not ported *)

(* HOL4 repl_moduleProgScript.sml:191-192: ML code, not ported *)

(* --- *)

(* HOL4 repl_moduleProgScript.sml:196: ML code, not ported *)

(* repl_prog: the declarations that the ML code of the source has collected;
   the value is a program that the port leaves out *)
cake_declare "repl_prog" `:dec list`;;

(* repl_moduleProg_env_24, which the next block uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "repl_moduleProg_env_24" `:semanticPrimitives_v sem_env`;;

(* repl_moduleProg_st_7, which the next block uses, is made by ML code of
   the source; its value is a program that the port leaves out *)
cake_declare "repl_moduleProg_st_7"
  `:'a ffi_state->'a semanticPrimitives_state`;;

(* HOL4 repl_moduleProgScript.sml:202-204: HOL4 computes this statement *)
(* HOL4 repl_moduleProgScript.sml:202-204: a theorem whose statement the
   port cannot state yet: Decls_repl_prog *)

(* verification of Repl.charsFrom *)

(* [local] *)
let foldl_char_cons = prove
 (`!xs ys. mllist_foldl char_cons ys xs = APPEND (REVERSE xs) ys`,
  CHEAT_TAC);;

(* Repl_charsFrom_v, which the next block uses, is made by ML code of the
   source; its value is a program that the port leaves out *)
cake_declare "Repl_charsFrom_v" `:semanticPrimitives_v`;;

let charsFrom_spec = prove
 (`file_content fs fname = SOME content /\ CARD (set_of_list (MAP FST
  (IO_fs_infds fs))) < MIN (IO_fs_maxFD fs) (256 EXP 8) /\
   FILENAME fname fnamev ==>
   app (p:('ffi->(mlstring,ffi)fmap)#(mlstring list#(mlstring->word8
     list->word8 list->ffi->(ffi cfHeapsBase_ffi_result) option)) list)
     Repl_charsFrom_v [fnamev]
     (STDIO fs)
     (POSTv (\retv. STDIO fs * cond (LIST_TYPE CHAR content retv)))`,
  CHEAT_TAC);;

(* and the interface *)
let _ = unhide_overloads ();;
