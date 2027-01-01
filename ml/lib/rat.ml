(* ======================================================== *)
(*  rat: ported from HOL4's
    src/rational/ratScript.sml
    A HOL4 library theory, of which the port has the definitions
    that CakeML needs.  Needed by RatProg.ml, cv_type.ml and
    mlrat.ml.  *)
(* ======================================================== *)

(* this file needs nothing of the port *)

(* of no theory of the port: what it registers is in the scope of every file *)
let _ = cake_library ();;
(* HOL4 ancestors outside the port: arithmetic pred_set integer intExtension
   frac gcd divides primeFactor *)

(* HOL4's fractions (fracScript.sml): an integer and a positive one *)
let frac_tybij = new_type_definition "frac" ("abs_frac","rep_frac") (prove
 (`?f:int#int. &0 < SND f`,
  EXISTS_TAC `(&0:int,&1:int)` THEN REWRITE_TAC[SND] THEN INT_ARITH_TAC));;

let frac_nmr_def = new_definition
  `frac_nmr f = FST (rep_frac f)`;;
let frac_dnm_def = new_definition
  `frac_dnm f = SND (rep_frac f)`;;
let frac_sgn_def = new_definition
  `frac_sgn f1 = int_sgn (frac_nmr f1)`;;
let frac_ainv_def = new_definition
  `frac_ainv f1 = abs_frac (--(frac_nmr f1),frac_dnm f1)`;;
let frac_minv_def = new_definition
  `frac_minv f1 = abs_frac (frac_sgn f1 * frac_dnm f1,abs (frac_nmr f1))`;;
let frac_add_def = new_definition
  `frac_add f1 f2 =
     abs_frac (frac_nmr f1 * frac_dnm f2 + frac_nmr f2 * frac_dnm f1,
               frac_dnm f1 * frac_dnm f2)`;;
let frac_sub_def = new_definition
  `frac_sub f1 f2 = frac_add f1 (frac_ainv f2)`;;
let frac_mul_def = new_definition
  `frac_mul f1 f2 = abs_frac (frac_nmr f1 * frac_nmr f2,
                              frac_dnm f1 * frac_dnm f2)`;;
let frac_div_def = new_definition
  `frac_div f1 f2 = frac_mul f1 (frac_minv f2)`;;

(* the rationals are the classes of the fractions that are equal *)
let rat_equiv_def = new_definition
  `rat_equiv f1 f2 <=>
     frac_nmr f1 * frac_dnm f2 = frac_nmr f2 * frac_dnm f1`;;
let rat_tybij = define_quotient_type "rat" ("rat_of_class","class_of_rat")
  `rat_equiv`;;
let abs_rat_def = new_definition
  `abs_rat f = rat_of_class (rat_equiv f)`;;
let rep_rat_def = new_definition
  `rep_rat r = @f. class_of_rat r f`;;

let rat_sgn_def = new_definition
  `rat_sgn r = frac_sgn (rep_rat r)`;;
let rat_ainv_def = new_definition
  `rat_ainv r1 = abs_rat (frac_ainv (rep_rat r1))`;;
let rat_add_def = new_definition
  `rat_add r1 r2 = abs_rat (frac_add (rep_rat r1) (rep_rat r2))`;;
let rat_sub_def = new_definition
  `rat_sub r1 r2 = abs_rat (frac_sub (rep_rat r1) (rep_rat r2))`;;
let rat_mul_def = new_definition
  `rat_mul r1 r2 = abs_rat (frac_mul (rep_rat r1) (rep_rat r2))`;;
let rat_div_def = new_definition
  `rat_div r1 r2 = abs_rat (frac_div (rep_rat r1) (rep_rat r2))`;;
let rat_les_def = new_definition
  `rat_les r1 r2 <=> rat_sgn (rat_sub r2 r1) = &1`;;
let rat_leq_def = new_definition
  `rat_leq r1 r2 <=> rat_les r1 r2 \/ r1 = r2`;;

(* (HOL4 adds 1 to the one before it, n times) *)
let rat_of_num_def = new_definition
  `rat_of_num n = abs_rat (abs_frac (&n,&1))`;;

(* the operations go at the back of the resolution order, so that
   the + of two numbers is still the one of numbers *)
let _ = do_list (fun (t,c) -> hol4_overload_last t c)
  ["+","rat_add"; "-","rat_sub"; "*","rat_mul"; "/","rat_div";
   "--","rat_ainv"; "<","rat_les"; "<=","rat_leq"];;
let rat_minv_def = new_definition
  `rat_minv r1 = abs_rat (frac_minv (rep_rat r1))`;;
hol4_numeral_form "rat_of_num";;

let rat_of_int_def = new_definition
  `(rat_of_int i:rat) = if i < (&0) then --(&(num_of_int (--i))) else
  &(num_of_int i)`;;

(* the numerator and the denominator of a rational, which HOL4 makes
   with a new_specification of this theorem *)
let RATND_THM = new_specification ["RATN"; "RATD"] (prove
 (`?(n:rat->int) (d:rat->num). !r.
     r = rat_div (rat_of_int (n r)) (rat_of_num (d r)) /\ 0 < d r /\
     (n r = &0 ==> d r = 1) /\
     (!n' d'. r = rat_div (rat_of_int n') (rat_of_num d') /\ 0 < d'
              ==> abs (n r) <= abs n')`,
  CHEAT_TAC));;

let div_gcd_def = new_definition
  `rat_div_gcd a b =
     let d = gcd(num_of_int a,b) in
       if d = 0 \/ d = 1 then (a,b) else (a / &d,b DIV d)`;;

let rat_expn_def,rat_expn_ind = define_guess
  `(rat_expn (r:rat) 0 = (&1:rat)) /\
   (rat_expn (r:rat) (SUC n) = ((r * rat_expn r n):rat))`;;

(* HOL4 ratScript.sml:3592: the overload expn, which the port expands *)

let rat_exp_def = new_definition
  `rat_exp r (i:int) = if (&0) <= i then rat_expn r (num_of_int i) else
  rat_minv (rat_expn r (num_of_int i))`;;

(* HOL4 ratScript.sml:3872: the overload exp, which the port expands *)
