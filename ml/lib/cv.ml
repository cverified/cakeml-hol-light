(* ======================================================== *)
(*  cv: written by hand from HOL4's
    src/num/theories/cvScript.sml
    A HOL4 library theory, of which the port has the type, its
    operations and their clauses.  Needed by cv_type.ml.  *)
(* ======================================================== *)

(* HOL4 cuts the type of these binary trees out of num->num, because
   it comes before its datatypes; here it is a datatype.  The type of
   compute_exec.ml that HOL4 calls cv as well is compute_exec_cv. *)

let cv_INDUCT,cv_RECURSION = define_type
  "cv = cv_Num num | cv_Pair cv cv";;

let c2b_def = new_definition
  `c2b x <=> ?k. x = cv_Num (SUC k)`;;

let cv_if_def0 = new_definition
  `cv_if p (q:cv) (r:cv) = if c2b p then q else r`;;

let cv_size_def = new_recursive_definition cv_RECURSION
  `(cv_size (cv_Num n) = n) /\
   (cv_size (cv_Pair c d) = 1 + (cv_size c + cv_size d))`;;

let cv_fst_def = new_recursive_definition cv_RECURSION
  `(cv_fst (cv_Pair p q) = p) /\
   (cv_fst (cv_Num m) = cv_Num 0)`;;

let cv_snd_def = new_recursive_definition cv_RECURSION
  `(cv_snd (cv_Pair p q) = q) /\
   (cv_snd (cv_Num m) = cv_Num 0)`;;

let cv_ispair_def = new_recursive_definition cv_RECURSION
  `(cv_ispair (cv_Pair p q) = cv_Num (SUC 0)) /\
   (cv_ispair (cv_Num m) = cv_Num 0)`;;

let b2c_def = new_definition
  `b2c b = if b then cv_Num (SUC 0) else cv_Num 0`;;

let cvnumval_def = new_recursive_definition cv_RECURSION
  `(cvnumval (cv_Num n) = n) /\
   (cvnumval (cv_Pair c d) = 0)`;;

let cvnum_map2_def = new_definition
  `cvnum_map2 f c d = cv_Num (f (cvnumval c) (cvnumval d))`;;

let cv_lt_def0 = new_definition
  `cv_lt c d =
     if cv_ispair c = cv_Num 0 /\ cv_ispair d = cv_Num 0
     then b2c (cvnumval c < cvnumval d) else cv_Num 0`;;

let cv_add_def0 = new_definition
  `cv_add = cvnum_map2 (+)`;;

let cv_sub_def0 = new_definition
  `cv_sub = cvnum_map2 (-)`;;

let cv_mul_def0 = new_definition
  `cv_mul = cvnum_map2 ( * )`;;

let cv_div_def0 = new_definition
  `cv_div = cvnum_map2 (DIV)`;;

let cv_mod_def0 = new_definition
  `cv_mod = cvnum_map2 (MOD)`;;

let cv_eq_def0 = new_definition
  `cv_eq (c:cv) d = b2c (c = d)`;;

let c2n_def = new_recursive_definition cv_RECURSION
  `(c2n (cv_Num n) = n) /\
   (c2n (cv_Pair c d) = 0)`;;
