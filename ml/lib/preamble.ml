(* ================================================================== *)
(*  The preamble of the CakeML port: the HOL Light libraries it uses  *)
(*  and                                                               *)
(*  the HOL4 compatibility layer.                                     *)
(* ================================================================== *)

let cakeml_dir = "/home/freek/claude/hol-light/cakeml/ml";;

load_path := cakeml_dir :: (!load_path);;

needs "Library/words.ml";;
(* HOL4's FUNPOW f n x is this ITER n f x *)
needs "Library/iter.ml";;

(* The two files of tactics/ are about HOL Light and know nothing of
   CakeML: case analysis and induction on a term of any inductive
   type, and a simp set with the tactics that use it.  HOL4 has both
   and the port leans on them, so they come before everything else --
   the library layer below uses them as the theories do. *)

needs (cakeml_dir ^ "/../tactics/induct.ml");;
needs (cakeml_dir ^ "/../tactics/simpset.ml");;

(* and their Help files, so that `help "SIMPS_TAC";;` finds
   them as it finds HOL Light's own *)

help_path := (cakeml_dir ^ "/../tactics/Help") :: (!help_path);;

(* every _ of a quotation is a variable of its own from here on,
   as HOL4 reads it; it comes before the library layer because the
   layer writes wildcards itself *)

needs "lib/wildcard.ml";;

needs "lib/fastdef.ml";;
needs "lib/hol4.ml";;
needs "lib/define.ml";;
needs "lib/induction.ml";;
needs "lib/definition.ml";;
needs "lib/theorem.ml";;
needs "lib/derive.ml";;
needs "lib/records.ml";;
needs "lib/words4.ml";;
needs "lib/finite_map.ml";;
needs "lib/llist.ml";;
needs "lib/cv.ml";;
needs "lib/path.ml";;
needs "lib/relation.ml";;
needs "lib/bag.ml";;
needs "lib/string4.ml";;

(* as much of the Silver instruction set as the seven files of the
   port that use it need: its source is a file L3 generated, which
   a source level port cannot follow, so the theory is outside the
   port and this is written by hand (PENDING.md) *)
needs "lib/ag32.ml";;

(* the tactics and the lemmas of phase three go last, and define
   nothing: tools/bin/reload loads them again into a session that is
   already running, where a change in the files above costs the
   session (8 minutes for the needs closure of a file, 94 for the
   whole port).  The tactics come first: a lemma of the next file
   may be proved with one of them, and nothing of the tactics uses
   a lemma *)

needs "lib/tactics.ml";;
needs "lib/lemmas.ml";;

(* and then the name TL goes to HOL4's total tail of a list
   (ml/lib/hol4.ml, `hol4_TL`), so that every statement of a source
   below means that one.  The library above keeps HOL Light's,
   whose proofs take it apart with the clause of a cons. *)

override_interface("TL",`hol4_TL:(A)list->(A)list`);;

(* the port has polymorphic definitions all over the place, as the
   CakeML sources do, so the warning about that is turned off *)
type_invention_warning := false;;

(* Loading a file of the port would print every definition, which is
   slow and unreadable; this prints a theorem as |- ... instead.  Set
   print_thm_full to see them again. *)

let print_thm_full = ref false;;

let print_thm_brief fmt th =
  if !print_thm_full then pp_print_thm fmt th
  else Format.pp_print_string fmt "|- ...";;

#install_printer print_thm_brief;;
