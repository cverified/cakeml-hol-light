(* tools/tyvars.ml: what an abstract load reads without an error and
   means nothing: a type that no constructor has (HOL Light reads
   an unknown type as a type variable) and a statement with a free
   variable.  Load it into the session of a load that is done; every
   theorem that the load assumed is an axiom there *)

let odd_tyvar ty =
  let s = dest_vartype ty in
  not (s.[0] = '\'' || s.[0] = '?' ||
       String.length s = 1 && 'A' <= s.[0] && s.[0] <= 'Z');;

let () =
  do_list (fun (c,ty) ->
    match filter odd_tyvar (tyvars ty) with
      [] -> ()
    | l -> print_string ("TYPE VARIABLE IN CONSTANT " ^ c ^ ": " ^
             String.concat " " (map dest_vartype l) ^ "\n"))
   (constants());;

let odd_types = Hashtbl.create 100;;

let () =
  do_list (fun th ->
    let tm = concl th in
    do_list (fun v ->
      let s = dest_vartype v in
      if not (Hashtbl.mem odd_types s) then
        (Hashtbl.add odd_types s ();
         print_string ("TYPE VARIABLE " ^ s ^ " FIRST IN " ^
           (let t = string_of_term tm in
            String.sub t 0 (min 200 (String.length t))) ^ "\n")))
     (filter odd_tyvar (type_vars_in_term tm)))
   (rev (axioms()));;
