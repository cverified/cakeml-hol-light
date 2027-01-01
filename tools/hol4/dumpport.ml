(* tools/hol4/dumpport.ml: the constants of every theorem that a session
   has under a name, for tools/hol4/compare.py.  Load it into the
   session of an abstract load that is done:

     name TAB constant:count constant:count ... TAB free variables *)

let port_consts tm =
  let t = Hashtbl.create 20 in
  let rec go tm =
    match tm with
      Const(c,_) -> Hashtbl.replace t c
        (1 + (try Hashtbl.find t c with Not_found -> 0))
    | Comb(f,x) -> go f; go x
    | Abs(_,b) -> go b
    | _ -> () in
  go tm;
  Hashtbl.fold (fun c n l -> (c ^ ":" ^ string_of_int n)::l) t [];;

let () =
  update_database();
  let oc = open_out
    "/home/freek/claude/hol-light/cakeml/tmp/port-consts.txt" in
  do_list (fun (n,th) ->
      let tm = concl th in
      output_string oc (n ^ "\t" ^ String.concat " " (port_consts tm) ^
        "\t" ^ String.concat " " (map (fst o dest_var) (frees tm)) ^ "\n"))
    (!theorems);
  close_out oc;;
