(* tools/hol4/same.ml: is a theorem of the port the one that HOL4 has?
   A port with CAKE_SAME=1 (tools/dryport.py) has, after every block,
   what HOL4 prints for its theorems in the words of the port, and this
   compares the two terms.  They are the same when they differ in the
   names of their variables and type variables at most, and in the
   quantifiers on the outside of a conjunct.  A difference is reported
   with the two subterms at the first spot where there is one:

     HOL4SAME yes name
     HOL4SAME DIFF name | port | HOL4
     HOL4SAME NOREAD name | message                                   *)

exception Cake_differ of term * term;;

let hol4_eqterm =
  let rec strip tm =
    match tm with
      Comb(Const("!",_),Abs(_,b)) -> strip b
    | _ -> tm in
  let rec conjs tm =
    match strip tm with
      Comb(Comb(Const("/\\",_),a),b) -> conjs a @ conjs b
    | t -> [t] in
  fun a b ->
    let tv1 = Hashtbl.create 10 and tv2 = Hashtbl.create 10 in
    let bij t1 t2 x y =
      match (try Some(Hashtbl.find t1 x) with Not_found -> None),
            (try Some(Hashtbl.find t2 y) with Not_found -> None) with
        None,None -> Hashtbl.add t1 x y; Hashtbl.add t2 y x; true
      | Some y',Some x' -> y' = y && x' = x
      | _ -> false in
    let rec ty a b =
      match a,b with
        Tyvar x,Tyvar y -> bij tv1 tv2 x y
      | Tyapp(c,l),Tyapp(d,m) -> c = d && length l = length m &&
                                 forall2 ty l m
      | _ -> false in
    let one a b =
      let v1 = Hashtbl.create 10 and v2 = Hashtbl.create 10 in
      let rec var env a b =
        match env with
          [] -> let Var(x,t) = a and Var(y,u) = b in
                ty t u && bij v1 v2 a b
        | (x,y)::r -> if x = a then y = b else
                      if y = b then false else var r a b in
      (* MEM is how the port writes membership of the set of a list *)
      let mem tm =
        match tm with
          Comb(Comb(Const("IN",_),x),Comb(Const("set_of_list",_),l)) ->
            list_mk_comb(mk_const("MEM",[type_of x,aty]),[x;l])
        | _ -> tm in
      let rec go env a b =
        let a = mem a and b = mem b in
        match a,b with
          Var _,Var _ -> if not (var env a b) then raise(Cake_differ(a,b))
        | Const(c,t),Const(d,u) ->
            if not (c = d && ty t u) then raise(Cake_differ(a,b))
        | Comb(f,x),Comb(g,y) ->
            let hf = fst(strip_comb f) and hg = fst(strip_comb g) in
            (match hf,hg with
               Const(c,_),Const(d,_) when c <> d ->
                 raise(Cake_differ(a,b))
             | _ -> go env f g; go env x y)
        | Abs(x,s),Abs(y,t) ->
            if not (ty (type_of x) (type_of y)) then
              raise(Cake_differ(a,b));
            go ((x,y)::env) s t
        | _ -> raise(Cake_differ(a,b)) in
      go [] (strip a) (strip b) in
    let l = conjs a and m = conjs b in
    if length l = length m then do_list2 one l m else one a b;;

let hol4_same nm th mk =
  let say s = print_string ("HOL4SAME " ^ s ^ "\n") in
  let show tm =
    let s = String.map (fun c -> if c = '\n' then ' ' else c)
              (try string_of_term tm with _ -> "?") in
    (if String.length s > 300 then String.sub s 0 300 ^ "..." else s)
    ^ " : " ^ (try string_of_type (type_of tm) with _ -> "?") in
  match (try Some(mk ()) with
           Failure e -> say ("NOREAD " ^ nm ^ " | " ^ e); None
         | _ -> say ("NOREAD " ^ nm ^ " | exception"); None) with
    None -> ()
  | Some tm ->
      (try hol4_eqterm (concl th) tm; say ("yes " ^ nm) with
         Cake_differ(a,b) ->
           say ("DIFF " ^ nm ^ " | " ^ show a ^ " | " ^ show b)
       | _ -> say ("DIFF " ^ nm ^ " | ? | ?"));;
