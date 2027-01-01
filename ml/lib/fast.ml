(* ================================================================== *)
(* An abstract: the files are loaded for their side effects only.     *)
(*                                                                    *)
(* Loading the port takes about two hours, and most of that is spent  *)
(* proving things that have been proved before.  A session that only  *)
(* needs the constants, the definitions and the theorems to be there  *)
(* -- to develop the next proof against, or to read a statement --    *)
(* loads it with this file in front of it instead: every definition   *)
(* makes its constant and assumes its equations, every induction      *)
(* theorem is its statement assumed, and every proof is skipped.      *)
(*                                                                    *)
(* What makes this safe to rely on is that the statements are the     *)
(* same terms either way.  An abstract does not have a second copy    *)
(* of what a file says: the induction theorem is computed from the    *)
(* clauses (ml/lib/induction.ml), and a real load computes it the     *)
(* same way and then proves it.  So an abstract cannot drift from     *)
(* the port, only from the question whether the port is true.         *)
(*                                                                    *)
(* NOTHING IS PROVED IN THIS MODE, and length (axioms ()) says        *)
(* nothing about the port while it is on.                             *)
(* ================================================================== *)

let cake_abstract = true;;

(* the constant of a function that is being defined, made if the
   port has not got it yet *)

let fast_constant v =
  let n,ty = dest_var v in
  try let gty = get_const_type n in
      mk_const(n,type_match gty ty [])
  with Failure _ -> (new_constant(n,ty); mk_mconst(n,ty));;

(* the definition is noted as a real load notes it, so that a
   tactic that asks for one by the name of its constant finds
   the assumed equations.  What a real load also notes is what
   a destructor does to the size of its argument, which only a
   termination proof uses and an abstract proves nothing *)

(* a variable of the right hand side of a clause that its left hand
   side does not have is a name that the port means as a constant and
   that no constant has (or a \\_. that HOL Light reads as a name),
   and the clause says nothing then *)

let cake_def_frees fs cl =
  try let l,r = dest_eq (snd (strip_forall cl)) in
      let bad = subtract (frees r) (frees l @ fs) in
      if bad <> [] then
        print_string ("FREE IN DEFINITION " ^
          fst (dest_var (repeat rator l)) ^ ": " ^
          String.concat " " (map (fst o dest_var) bad) ^ "\n")
  with Failure _ -> ();;

let fast_definition tm =
  let fs = definition_heads tm in
  do_list (cake_def_frees fs) (conjuncts(snd(strip_forall tm)));
  let sub = map (fun v -> fast_constant v,v) fs in
  (* every clause is closed over its own variables, which is what
     a real load gives (close_clause, ml/lib/define.ml): a source
     that states a theorem as the value of an ML expression
     specializes the equations of a definition, and an assumed
     form without the quantifiers fails in dest_forall *)
  let cls = map (close_clause fs) (conjuncts(snd(strip_forall tm))) in
  let th = mk_thm([],subst (filter (fun (c,v) -> c <> v) sub)
                           (list_mk_conj cls)) in
  cake_note_def th; th;;

let fast_clauses cls = fast_definition (definition_of_clauses cls);;

let fast_one tm = fast_clauses [tm];;

(* ------------------------------------------------------------------ *)
(* The datatypes.                                                     *)
(*                                                                    *)
(* define_datatype proves the induction and the recursion theorem of  *)
(* a datatype, which is 18% of an abstract's processor time over the  *)
(* 249 datatypes of the port and is a proof like any other.  So an    *)
(* abstract makes the type and the constructors through the kernel    *)
(* and assumes those two, exactly as it assumes the equations of a    *)
(* definition.                                                        *)
(*                                                                    *)
(* The two statements are not read off the specification: HOL Light   *)
(* states and proves them together, and a datatype that recurses      *)
(* through a list (CakeML's expressions do) gets a statement about    *)
(* the list as well, which is where a hand written generator would    *)
(* go wrong.  They are recorded from a real construction instead      *)
(* (tools/harvest_datatypes.ml writes ml/lib/datatypes.txt), so what  *)
(* an abstract assumes is the term a run proves, by construction.     *)
(* A datatype the table does not have is built for real.              *)
(* ------------------------------------------------------------------ *)

let cake_dt_table = Hashtbl.create 500;;

(* the key is the specification with its whitespace taken out, so
   that how the port breaks the lines of one is no part of it *)

let cake_dt_key s =
  implode (filter (fun c -> c <> " " && c <> "\n" && c <> "\t")
                  (explode s));;

(* ml/lib/datatypes.txt has one datatype to a line, in five fields
   that a tab separates: the key, the types with their arity, the
   constructors with their type, and the two statements.  A term
   is written with its line breaks taken out, which the parser of
   HOL Light does not mind *)

let cake_dt_split c s =
  let out = ref [] and cur = ref [] in
  do_list (fun ch ->
             if ch = c then (out := implode (rev !cur) :: !out;
                             cur := [])
             else cur := ch :: !cur)
          (explode s);
  rev (implode (rev !cur) :: !out);;

let cake_dt_pairs sep s =
  if s = "" then [] else
  map (fun e -> let p = cake_dt_split ":" e in hd p, hd (tl p))
      (cake_dt_split sep s);;

(* the fields after the fifth are the two stores: a count and then
   that many pairs of a type name and a statement *)

let rec cake_dt_store n l =
  if n <= 0 then [], l else
  let rest, l' = cake_dt_store (n - 1) (tl (tl l)) in
  (hd l, hd (tl l)) :: rest, l';;

let cake_dt_triples s =
  if s = "" then [] else
  map (fun e -> let p = cake_dt_split ":" e in
                hd p, (int_of_string (el 1 p), int_of_string (el 2 p)))
      (cake_dt_split "," s);;

let cake_dt_line l =
  let f = cake_dt_split "\t" l in
  if length f < 6 then () else
  let dis, r = cake_dt_store (int_of_string (el 5 f))
                             (snd (chop_list 6 f)) in
  let inj, _ = cake_dt_store (int_of_string (hd r)) (tl r) in
  Hashtbl.replace cake_dt_table (hd f)
    (cake_dt_triples (el 1 f), cake_dt_pairs ";" (el 2 f),
     el 3 f, el 4 f, dis, inj);;

let cake_dt_read file =
  let ic = open_in file in
  (try while true do cake_dt_line (input_line ic) done
   with End_of_file -> ());
  close_in ic;;

(* the type and the constructors are made through the kernel, so
   that everything after the datatype sees what it would see *)

let cake_dt_make (tys, cons, ind, rc, dis, inj) =
  do_list (fun (n, (a, _)) ->
             if not (can get_type_arity n) then new_type (n, a)) tys;
  do_list (fun (c, ty) ->
             if not (can get_const_type c) then
               new_constant (c, parse_type ty)) cons;
  let ith = mk_thm ([], parse_term ind) in
  let rth = mk_thm ([], parse_term rc) in
  register_rec_thm rth;
  (* and the three stores that define_type_raw fills, which a
     statement of the port may read by the name of the type:
     ternaryComparisons proves ordering_distinct with
     `distinctness "ordering"`, and OCaml evaluates that even
     where the proof it is part of is thrown away.  Without them
     an abstract reported ten statements as unread that a run
     reads.  The statements are assumed, as everything else here
     is: extend_rectype_net would prove them, which is the one
     thing an abstract must not do *)
  do_list (fun (n, (_, k)) ->
             inductive_type_store :=
               (n, (k, ith, rth)) :: !inductive_type_store) tys;
  let note store (n, st) =
    let th = mk_thm ([], parse_term st) in
    store := (n, th) :: !store;
    basic_rectype_net :=
      itlist (net_of_thm true) (mk_rewrites false th [])
             !basic_rectype_net in
  do_list (note distinctness_store) dis;
  do_list (note injectivity_store) inj;
  ith, rth;;

let real_define_datatype = define_datatype;;

(* a datatype that the table does not have is built for real, and
   what that made is written down in this file, for
   tools/bin/absfast to add to the table: the next abstract has it *)

let cake_dt_new = ref "";;

(* the types that a family defines, and their arity, read off the
   constructors that the specification names *)

let cake_dt_types spec =
  map (fun (ty, alts) ->
         let nm = dest_vartype ty in
         let cty = get_const_type (fst (hd alts)) in
         let res = itlist (fun _ t -> snd (dest_fun_ty t))
                          (snd (hd alts)) cty in
         nm, (length (snd (dest_type res)), length alts))
      (parse_datatype_spec spec);;

let cake_dt_cons spec =
  itlist (fun (_, alts) l ->
            map (fun (c, _) -> c, get_const_type c) alts @ l)
         (parse_datatype_spec spec) [];;

let cake_dt_record spec (ith, rth) =
  let f = open_out_gen [Open_append; Open_creat] 0o644
                       (!cake_dt_new) in
  let p s = output_string f (s ^ "\n") in
  (* a constant of the port may be printed under a name that the
     file overloads with it, and that name would be read back as
     whichever constant the interface resolves it to.  What is
     recorded has to be the constant itself *)
  let old_rev = !reverse_interface_mapping in
  reverse_interface_mapping := false;
  p "SPEC"; p spec; p "ENDSPEC";
  do_list (fun (n, (a, k)) ->
             p (Printf.sprintf "TYPE %s %d %d" n a k))
          (cake_dt_types spec);
  do_list (fun (c, ty) ->
             p ("CON " ^ c); p (string_of_type ty))
          (cake_dt_cons spec);
  p "INDUCT"; p (string_of_term (concl ith)); p "ENDTHM";
  p "RECURSION"; p (string_of_term (concl rth)); p "ENDTHM";
  (* what define_type_raw leaves in HOL Light's own stores: the
     distinctness and the injectivity of the constructors, which a
     statement of the port asks for by the name of the type.  An
     abstract states them and proves neither, so their statements
     are recorded here like the other two *)
  (* the statement is made before the header is written: a type
     of one constructor has no distinctness theorem, and a type
     whose constructors take no arguments has no injectivity, so
     the lookup raises and a header already on the file would
     leave a record that no reader can take apart *)
  do_list (fun (n, _) ->
             (try let st = string_of_term (concl (distinctness n)) in
                  p ("DISTINCT " ^ n); p st; p "ENDTHM"
              with Failure _ -> ());
             (try let st = string_of_term (concl (injectivity n)) in
                  p ("INJECT " ^ n); p st; p "ENDTHM"
              with Failure _ -> ()))
          (cake_dt_types spec);
  p "END";
  reverse_interface_mapping := old_rev;
  close_out f;;

let fast_datatype spec =
  let key = cake_dt_key spec in
  if Hashtbl.mem cake_dt_table key
  then cake_dt_make (Hashtbl.find cake_dt_table key) else
  let r = real_define_datatype spec in
  (if !cake_dt_new <> "" then
     try cake_dt_record spec r with Failure _ -> ()); r;;

(* the accessors and the updates of a record: the equation itself is
   what new_recursive_definition gives back *)

let fast_recursive_definition (ax:thm) tm =
  let v = fst (strip_comb (lhand tm)) in
  mk_thm ([], subst [fast_constant v,v] tm);;

(* the statement is read off the clauses, and a real load reads it
   the same way; where it cannot be read off, a real load binds
   nothing either (ISSUES.md) *)

let fast_induction th =
  try mk_thm([],induction_statement (concl th))
  with Failure _ -> TRUTH;;

let fast_pair cls =
  let th = fast_clauses cls in th,fast_induction th;;

let fast_pair_one tm = fast_pair [tm];;

(* what the ways are before this file takes their names: an
   abstract is turned back into a session that proves by
   loading ml/lib/real.ml, which gives them back.  The
   template has the hand written files of ml/lib in it, so
   they are all here already *)

let real_new_definition = new_definition;;
let real_define_cases = define_cases;;
let real_define_general = define_general;;
let real_define_general_cheat = define_general_cheat;;
let real_define_shaped = define_shaped;;
let real_assume_definition = assume_definition;;
let real_define_rec = define_rec;;
let real_define_wf = define_wf;;
let real_define_wf_cheat = define_wf_cheat;;
let real_define_wf_tac = define_wf_tac;;
let real_define_guess = define_guess;;
let real_define_guess_cheat = define_guess_cheat;;
let real_define_shaped_rec = define_shaped_rec;;
let real_define_shaped_rec_cheat = define_shaped_rec_cheat;;
let real_define_shaped_rec_tac = define_shaped_rec_tac;;
let real_define_shaped_wf = define_shaped_wf;;
let real_define_shaped_wf_cheat = define_shaped_wf_cheat;;
let real_define_shaped_wf_tac = define_shaped_wf_tac;;
let real_assume_definition_rec = assume_definition_rec;;
let real_define_cases_clauses = define_cases_clauses;;
let real_define_general_clauses = define_general_clauses;;
let real_define_general_cheat_clauses = define_general_cheat_clauses;;
let real_define_shaped_clauses = define_shaped_clauses;;
let real_assume_definition_clauses = assume_definition_clauses;;
let real_define_rec_clauses = define_rec_clauses;;
let real_define_wf_clauses = define_wf_clauses;;
let real_define_wf_cheat_clauses = define_wf_cheat_clauses;;
let real_define_wf_tac_clauses = define_wf_tac_clauses;;
let real_define_guess_clauses = define_guess_clauses;;
let real_define_guess_cheat_clauses = define_guess_cheat_clauses;;
let real_define_shaped_rec_clauses = define_shaped_rec_clauses;;
let real_define_shaped_rec_cheat_clauses = define_shaped_rec_cheat_clauses;;
let real_define_shaped_rec_tac_clauses = define_shaped_rec_tac_clauses;;
let real_define_shaped_wf_clauses = define_shaped_wf_clauses;;
let real_define_shaped_wf_cheat_clauses = define_shaped_wf_cheat_clauses;;
let real_define_shaped_wf_tac_clauses = define_shaped_wf_tac_clauses;;
let real_assume_definition_rec_clauses = assume_definition_rec_clauses;;
let real_prove = prove;;

(* the ways of making a definition, and the proofs: the
   ones that give a pair give the induction theorem too *)

let new_definition tm = fast_definition tm;;

let define_datatype spec = fast_datatype spec;;

let define_record name fields =
  define_record_by fast_datatype fast_recursive_definition name fields;;

let define_cases tm = fast_one tm;;
let define_cases_clauses cls = fast_clauses cls;;

let define_general tm = fast_one tm;;
let define_general_clauses cls = fast_clauses cls;;

let define_general_cheat tm = fast_one tm;;
let define_general_cheat_clauses cls = fast_clauses cls;;

let define_shaped shape tm = fast_one tm;;
let define_shaped_clauses shape cls = fast_clauses cls;;

let assume_definition why tm = fast_one tm;;
let assume_definition_clauses why cls = fast_clauses cls;;

let define_rec tm = fast_pair_one tm;;
let define_rec_clauses cls = fast_pair cls;;

let define_wf rel tm = fast_pair_one tm;;
let define_wf_clauses rel cls = fast_pair cls;;

let define_wf_cheat rel tm = fast_pair_one tm;;
let define_wf_cheat_clauses rel cls = fast_pair cls;;

let define_wf_tac rel tac tm = fast_pair_one tm;;
let define_wf_tac_clauses rel tac cls = fast_pair cls;;

let define_guess tm = fast_pair_one tm;;
let define_guess_clauses cls = fast_pair cls;;

let define_guess_cheat tm = fast_pair_one tm;;
let define_guess_cheat_clauses cls = fast_pair cls;;

let define_shaped_rec shape tm = fast_pair_one tm;;
let define_shaped_rec_clauses shape cls = fast_pair cls;;

let define_shaped_rec_cheat shape tm = fast_pair_one tm;;
let define_shaped_rec_cheat_clauses shape cls = fast_pair cls;;

let define_shaped_rec_tac shape tac tm = fast_pair_one tm;;
let define_shaped_rec_tac_clauses shape tac cls = fast_pair cls;;

let define_shaped_wf shape rel tm = fast_pair_one tm;;
let define_shaped_wf_clauses shape rel cls = fast_pair cls;;

let define_shaped_wf_cheat shape rel tm = fast_pair_one tm;;
let define_shaped_wf_cheat_clauses shape rel cls = fast_pair cls;;

let define_shaped_wf_tac shape rel tac tm = fast_pair_one tm;;
let define_shaped_wf_tac_clauses shape rel tac cls = fast_pair cls;;

let assume_definition_rec why tm = fast_pair_one tm;;
let assume_definition_rec_clauses why cls = fast_pair cls;;

let prove (tm,tac) = mk_thm([],tm);;

(* the datatypes a real construction recorded; without the file
   every datatype is built for real, which is what an abstract did
   before this *)

let _ =
  try cake_dt_read
        "/home/freek/claude/hol-light/cakeml/ml/lib/datatypes.txt"
  with Sys_error _ -> ();;

print_string
  ("\n*** ABSTRACT: nothing below this line is proved ***\n" ^
   "*** " ^ string_of_int (Hashtbl.length cake_dt_table) ^
   " datatypes are assumed and not built ***\n\n");;
