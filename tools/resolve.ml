(* ==================================================================== *)
(*  The resolution round.                                               *)
(*                                                                      *)
(*  HOL4 resolves an overloaded name by the type that makes the term    *)
(*  typecheck, and HOL Light does the same against its interface --     *)
(*  which the port already builds, one scope per file (cake_theory).    *)
(*  So the port does not have to guess: with CAKE_RESOLVE=1 it writes   *)
(*  the name as the source writes it, the typechecker resolves it, and  *)
(*  this file writes down what the typechecker took.                    *)
(*                                                                      *)
(*  Every term of the port goes through parse_term (the quotation       *)
(*  expands to a call of it, which is compiled in the environment of    *)
(*  the phrase, so a binding made here is the one the files after it    *)
(*  use).  cake_at says which block of which theory is being read, and  *)
(*  the constants of each term that could have come from an overloaded  *)
(*  name are logged under it.  tools/mkresolved.py turns the log into   *)
(*  tools/resolved.txt.                                                 *)
(* ==================================================================== *)

(* The port writes every constant under a name of its own
   (bvl_Var, clos_Var), and nothing of a datatype or a definition
   goes into the interface under the name the HOL4 source writes:
   a file names the constant it means and there is nothing to
   resolve while it loads.  A resolution round is the one place
   that wants the other arrangement, so the files of a round
   register each constant under its HOL4 name as they define it,
   which is what HOL4 does, and cake_theory cuts the interface
   down to the scope of each file as before.

   A block that the port could not write leaves its constant
   undefined, so a registration of it is let go. *)

let cake_ovl_tab = Hashtbl.create 20000;;

let cake_ovl l =
  do_list (fun (n,c) ->
    Hashtbl.replace cake_ovl_tab (n,c) ();
    try hol4_overload n c with _ -> ()) l;;

let cake_res_dir =
  try Sys.getenv "CAKE_RESDIR" with Not_found ->
  "/home/freek/claude/hol-light/cakeml/tmp/res/";;

(* the constants that are worth logging: the ones that some theory
   of the port reaches under a name that another theory of its
   scope has as well.  Everything else says nothing about a
   resolution, and the port has 60,000 constants *)

(* the overloads of the hand written library layer that the port
   itself does not register: ml/lib has four of them and a round
   needs every name that a ported theory claims as well, or a
   bare Num has only cfFFIType's to resolve to and never
   integer's.  They are of no theory, as the library layer's are,
   so they are in the scope of every file. *)

let cake_base_added = ref ([]:(string*(string*hol_type))list);;

let cake_base_ovl () =
  let was = !the_interface in
  try
    let ch = open_in (cake_res_dir ^ "baseovl.txt") in
    (try while true do
           let l = input_line ch in
           (try
              let i = String.index l '\t' in
              let n = String.sub l 0 i in
              let c = String.sub l (i + 1) (String.length l - i - 1) in
              (try hol4_overload n c with _ -> ())
            with Not_found -> ())
         done
     with End_of_file -> ());
    close_in ch;
    cake_base_added := subtract (!the_interface) was
  with Sys_error _ -> ();;

let cake_res_want = Hashtbl.create 20000;;

let cake_res_read_wanted () =
  try
    let ch = open_in (cake_res_dir ^ "consts.txt") in
    (try while true do
           Hashtbl.replace cake_res_want (input_line ch) ()
         done
     with End_of_file -> ());
    close_in ch
  with Sys_error _ -> ();;

cake_res_read_wanted ();;

(* a round goes on in several sessions, and each has its own log *)

let cake_res_part = ref "";;

let cake_res_ch = ref None;;

let cake_res_out () =
  match !cake_res_ch with
    Some ch -> ch
  | None -> let ch = open_out (cake_res_dir ^ "resolve" ^
                                 !cake_res_part ^ ".txt") in
            cake_res_ch := Some ch; ch;;

let cake_res_now = ref ("","");;
let cake_res_seen = Hashtbl.create 1000;;

let cake_at thy nm =
  cake_res_now := (thy,nm);
  Hashtbl.reset cake_res_seen;
  (match !cake_res_ch with Some ch -> flush ch | None -> ());;

let cake_res_note tm =
  let thy,nm = !cake_res_now in
  if nm = "" then () else
  let cs = setify (map (fst o dest_const) (find_terms is_const tm)) in
  do_list
    (fun c ->
       if Hashtbl.mem cake_res_want c && not (Hashtbl.mem cake_res_seen c)
       then (Hashtbl.replace cake_res_seen c ();
             output_string (cake_res_out ())
               (thy ^ "\t" ^ nm ^ "\t" ^ c ^ "\n")))
    cs;;

(* -------------------------------------------------------------------- *)
(*  Which occurrence of the name.  The port writes a name that has to   *)
(*  be resolved as Var__<key>, where the key says which token of which  *)
(*  text of the source it is.  Such a name is given the overloads of    *)
(*  Var for the time of the parse, so that each occurrence is resolved  *)
(*  on its own, and the preterm before and after the typechecking,      *)
(*  which have the same shape, say what each of them became.            *)
(* -------------------------------------------------------------------- *)

let cake_tag s =
  let n = String.length s in
  let rec go i =
    if i < 1 then None
    else if s.[i] = '_' && s.[i+1] = '_' && n - i - 2 >= 10 &&
            s.[i+10] = '_'
    then Some (String.sub s 0 i, String.sub s (i+2) (n-i-2))
    else go (i - 1) in
  go (n - 12);;

let rec cake_preterm_pairs p q l =
  match p,q with
    Typing (t,_),_ -> cake_preterm_pairs t q l
  | _,Typing (t,_) -> cake_preterm_pairs p t l
  | Varp (s,_),(Constp (c,_) | Varp (c,_)) when cake_tag s <> None ->
      (s,c) :: l
  | Combp (f,x),Combp (g,y) ->
      cake_preterm_pairs f g (cake_preterm_pairs x y l)
  | Absp (v,b),Absp (w,c) ->
      cake_preterm_pairs v w (cake_preterm_pairs b c l)
  | _ -> l;;

(* what the typechecker says of a preterm with the tags in it: the
   interface has the pairs of each tag, but for the ones in out *)

(* what a symbol (++, &) or a record field of a block can be, which
   the round says before the block *)

let cake_cands = ref ([]:(string * string list) list);;

let cake_sym n =
  flat (map (fun c ->
         try [c,get_const_type c] with Failure _ ->
         map snd (filter (fun (m,_) -> m = c) (!the_interface)))
         (assoc n (!cake_cands)));;

let cake_is_sym n = can (assoc n) (!cake_cands);;

(* the constant that the port takes an occurrence for without a
   round is the first candidate for it; where a term cannot be read
   at all it is the only one, so that the constants of the block are
   made and the file goes on, and nothing is logged *)

let cake_prefs = ref ([]:(string*string)list);;

let cake_only = ref false;;
let cake_only_used = ref false;;

(* what the round registers is for the tags alone.  A name that has
   no tag is what it is in the port: the tok of a let (tok,l) = ...
   is a variable, and with the overload of a constant tok in the
   interface HOL Light would read that constant in the pattern *)

let cake_untagged ifc =
  filter (fun ((n,(c,_)) as p) ->
    not (n <> "" && (isalpha (String.sub n 0 1)) &&
         (Hashtbl.mem cake_ovl_tab (n,c) || mem p !cake_base_added)))
    ifc;;

let cake_with_tags tags out f =
  let ifc = !the_interface and skel = !the_overload_skeletons in
  let fin () = the_interface := ifc; the_overload_skeletons := skel in
  let one t =
    let n = match cake_tag t with Some (n,_) -> n | None -> t in
    let ps = if cake_is_sym n then cake_sym n else
             map snd (filter (fun (m,_) -> m = n) ifc) in
    let ps =
      try let c = assoc t (!cake_prefs) in
          let a,b = partition (fun (_,(d,_)) -> d = c)
                              (map (fun p -> t,p) ps) in
          map snd (if a <> [] && !cake_only then a else a @ b)
      with Failure _ -> ps in
    let ps = if ps <> [] then ps else
             (try [n,get_const_type n] with Failure _ -> []) in
    map (fun p -> t,p) (filter (fun (c,_) -> not (mem (n,c) out)) ps),
    (if cake_is_sym n then
       [t,if n = "cat" then `:A->A->A` else `:A->B`] else
     try [t,assoc n skel] with Failure _ -> []) in
  let l = map one tags in
  the_interface := flat (map fst l) @ cake_untagged ifc;
  the_overload_skeletons := flat (map snd l) @ skel;
  try let r = f () in fin (); r with e -> (fin (); raise e);;

let cake_res_occ s c flag =
  let thy,nm = !cake_res_now in
  match cake_tag s with
    Some (n,key) ->
      output_string (cake_res_out ())
        (String.concat "\t" ["OCC";thy;nm;n;key;c;flag] ^ "\n")
  | None -> ();;

let cake_res_parse_term = parse_term;;

(* a file of ml/lib is not asked about, and has to be read without
   the overloads that the round adds to the ones of the library *)

let cake_lib_parse_term s =
  let ifc = !the_interface in
  the_interface := cake_untagged ifc;
  try let tm = cake_res_parse_term s in the_interface := ifc; tm
  with e -> (the_interface := ifc; raise e);;

let parse_term s =
  if fst !cake_res_now = "*lib*" then cake_lib_parse_term s else
  let before = !cake_wild_counter in
  let toks = (flat o map cake_wild_tokens o lex o explode) s in
  let tags = setify (mapfilter
    (function Ident t when cake_tag t <> None -> t
     | _ -> failwith "") toks) in
  let base s = match cake_tag s with Some (n,_) -> n | None -> s in
  cake_only_used := false;
  let names = map (fun t -> Ident (base t)) tags @
              flat (map (map (fun c -> Ident c) o snd) (!cake_cands)) in
  (* which names of a pattern are variables is something that the
     parser decides, so it needs the tags as well *)
  let read () =
    cake_with_tokens (names @ toks) (fun () ->
      cake_with_tags tags [] (fun () ->
        let ptm,l = cake_parse_preterm toks in
        if l <> [] then failwith "Unparsed input following term" else
        let ptm' = cake_retypecheck [] ptm in
        ptm,ptm',!cake_forced)) in
  let ptm,ptm',forced =
    try read () with Failure m ->
      cake_only := true;
      (try let r = read () in cake_only := false;
           print_string ("ONLY " ^ fst !cake_res_now ^ " " ^
                         snd !cake_res_now ^ "\n");
           cake_only_used := true; r
       with _ -> (cake_only := false; failwith m)) in
  let tm = cake_term_of_preterm ptm' in
  (try if !cake_only_used then failwith "" else
     do_list (fun (s,c) ->
       cake_res_occ s c (if mem s forced then "ok" else "loose"))
       (setify (cake_preterm_pairs ptm ptm' []))
   with _ -> ());
  (try cake_res_note tm with _ -> ());
  if !cake_wild_counter = before then tm else cake_name_wildcards tm;;

cake_base_ovl ();;

print_string "*** the resolution round is logging constants ***\n";;
