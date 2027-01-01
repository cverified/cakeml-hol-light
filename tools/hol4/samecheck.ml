(* tools/hol4/samecheck.ml: compare the terms that tools/hol4/same.ml
   kept.  Two statements are the same when they differ in

     - the names of variables and type variables, and the quantifiers on
       the outside of a conjunct
     - beta and eta, o, UNCURRY against a lambda over a pair, MEM
       against the set of a list, CHR against a character
     - a record written out against the updates of ARB
     - how a case split is written: HOL4 has every constructor where
       the source has a wildcard, and a clause of a definition for
       each.  The two sides are split on the same constructors until
       none is left to split on

   and the report says so for each:

     HOL4SAME yes name
     HOL4SAME DIFF name | port | HOL4          the first spot
     HOL4SAME TYPES name | port | HOL4         the same but for a type
                          variable on one side at a type of the other  *)

exception Cake_differ of term * term;;
exception Cake_fuel;;

(* does a pattern match, and what has to be known before one can say *)
type same_step = Same_yes of (term * term) list | Same_no | Same_done
               | Same_con of term * term | Same_prop of term;;

(* expand every let, and a lambda over a pair at what is no pair: the
   second try, as it may blow a term up *)
let same_lets = ref false;;

(* a type variable is like any type: the last try *)
let same_loose = ref false;;

let hol4_eqterm =
  (* ---- normal form ---- *)
  let rec strip tm =
    match tm with
      Comb(Const("!",_),Abs(_,b)) -> strip b
    | _ -> tm in
  let rec conjs tm =
    match strip tm with
      Comb(Comb(Const("/\\",_),a),b) -> conjs a @ conjs b
    | t -> [t] in
  let uncurry_tm f ty =
    (* f : a -> b -> c   gives  UNCURRY f *)
    match type_of f with
      Tyapp("fun",[a;Tyapp("fun",[b;c])]) ->
        mk_comb(mk_var("UNCURRY",
          mk_fun_ty (type_of f) (mk_fun_ty (mk_type("prod",[a;b])) c)),f)
    | _ -> failwith "uncurry_tm" in
  let rec tuple_abs p b =
    if is_var p then mk_abs(p,b) else
    let l,r = dest_pair p in
    uncurry_tm (tuple_abs l (tuple_abs r b)) () in
  (* updates of different fields of a record, in one order *)
  let upd f =
    match f with
      Comb(Const(u,_),_) ->
        let n = String.length u in
        if n > 5 && String.sub u (n - 5) 5 = "_fupd" then u else ""
    | _ -> "" in
  let rec nf tm =
    match tm with
      Var("hol4_C",ty) ->
        (match ty with
           Tyapp("fun",[Tyapp("fun",[a;Tyapp("fun",[b;c])]);_]) ->
             mk_const("C",[a,aty;b,bty;c,mk_vartype "C"])
         | _ -> tm)
    | Var _ -> tm
    | Const("UNCURRY",ty) -> mk_var("UNCURRY",ty)
    | Const _ -> tm
    | Abs(x,b) ->
        let b' = nf b in
        (match b' with
           Comb(f,y) when y = x && not (vfree_in x f) -> f
         | _ -> mk_abs(x,b'))
    | Comb(Const("GABS",_),_) when is_gabs tm ->
        (match (try Some(dest_gabs tm) with Failure _ -> None) with
           Some(p,b) when (try ignore(tuple_abs p b); true
                           with Failure _ -> false) ->
             nf (tuple_abs p b)
         | _ -> let f,x = dest_comb tm in mk_comb(f,nf x))
    | Comb(f,x) ->
        let f' = nf f and x' = nf x in
        red f' x'
  and red f x =
    match f,x with
      Abs(v,b),_ -> nf (vsubst [x,v] b)
    | Comb(Comb(Const("o",_),g),h),_ -> red g (red h x)
    | Comb(Comb(Const("C",_),g),y),_ -> red (red g x) y
    | Comb(Var("UNCURRY",_),g),Comb(Comb(Const(",",_),a),b) ->
        red (red g a) b
    | Comb(Var("UNCURRY",_),g),_ when !same_lets ->
        let a,b = match type_of x with
            Tyapp("prod",[a;b]) -> a,b | _ -> failwith "UNCURRY" in
        red (red g (red (mk_const("FST",[a,aty;b,bty])) x))
            (red (mk_const("SND",[a,aty;b,bty])) x)
    | Const("FST",_),Comb(Comb(Const(",",_),a),_) -> a
    | Const("SND",_),Comb(Comb(Const(",",_),_),b) -> b
    | Comb(Const(",",_),Comb(Const("FST",_),p)),Comb(Const("SND",_),q)
        when p = q -> p
    | Const("LET_END",_),_ -> x
    | Comb(Const("LET",_),g),_ when !same_lets -> red g x
    | Comb(Const("K",_),a),_ -> a
    | Const("I",_),_ -> x
    | Comb(Comb(Const("C",_),g),a),_ -> red (red g x) a
    | Comb((Const("literal_case",_) | Var("literal_case",_)),g),_ ->
        red g x
    | Comb(Const("pair_CASE",_),p),_ ->
        red (uncurry_tm x ()) p
    | Const("SINGL",_),_ -> mk_list([x],type_of x)
    | Const("HD",_),Comb(Comb(Const("CONS",_),a),_) -> a
    | Comb(Const("APPEND",_),Const("NIL",_)),_ -> x
    | Comb((Const("APPEND",_) as c),Comb(Comb(cn,a),l)),_
        when is_const cn && fst(dest_const cn) = "CONS" ->
        mk_comb(mk_comb(cn,a),red (red c l) x)
    | Comb(Const("MAP",_),g),_ when is_list x ->
        let l = dest_list x in
        mk_list(map (red g) l,snd(dest_fun_ty(type_of g)))
    | Comb(Const("IN",_),y),Comb(Const("set_of_list",_),l) ->
        list_mk_comb(mk_const("MEM",[type_of y,aty]),[y;l])
    | Comb(Const("IS_PREFIX",_),l),_ ->
        list_mk_comb(mk_const("isPREFIX",[hd(snd(dest_type(type_of l))),aty]),
                     [x;l])
    | Comb(Comb(Const("FOLDR",_),g),e),_ ->
        (match type_of g with
           Tyapp("fun",[a;Tyapp("fun",[b;_])]) ->
             red (red (red (mk_const("ITLIST",[a,aty;b,bty])) g) x) e
         | _ -> failwith "FOLDR")
    | Const("int_of_num",_),Comb(Comb(Const("EXP",_),m),n) ->
        mk_comb(mk_comb(`int_pow`,mk_comb(f,m)),n)
    | Const("real_of_num",_),Comb(Comb(Const("EXP",_),m),n) ->
        mk_comb(mk_comb(`real_pow`,mk_comb(f,m)),n)
    | Const("INFINITE",_),_ ->
        mk_neg(mk_comb(mk_const("FINITE",
                 [hd(snd(dest_type(type_of x))),aty]),x))
    | Const("CHR",_),_ when is_numeral x ->
        (try let n = dest_small_numeral x in
             let bit i = if (n / i) mod 2 = 1 then `T` else `F` in
             list_mk_comb(`ASCII`,map bit [128;64;32;16;8;4;2;1])
         with Failure _ -> mk_comb(f,x))
    | _ ->
        let u = upd f in
        (match x with
           Comb(g,y) when u <> "" && upd g <> "" && upd g < u ->
             mk_comb(g,red f y)
         | _ -> mk_comb(f,x)) in
  (* ---- constructors ---- *)
  let conof = Hashtbl.create 100 in
  let constructors ty =
    match ty with
      Tyapp("bool",[]) -> ["T";"F"]
    | Tyapp("prod",_) -> [","]
    | Tyapp("num",_) -> ["_0";"SUC"]
    | Tyapp(n,_) ->
        (try Hashtbl.find conof n with Not_found ->
          let l =
            try let _,ind,_ = assoc n !inductive_type_store in
                let ant = fst(dest_imp(snd(strip_forall(concl ind)))) in
                mapfilter (fun c ->
                    let _,b = strip_forall c in
                    let b = try snd(dest_imp b) with Failure _ -> b in
                    let t = rand b in
                    if fst(dest_type(type_of t)) = n
                    then fst(dest_const(fst(strip_comb t)))
                    else fail ()) (conjuncts ant)
            with Failure _ -> [] in
          Hashtbl.add conof n l; l)
    | _ -> [] in
  let head tm =
    (* the constructor of a term and its arguments *)
    if is_numeral tm then
      (let n = dest_numeral tm in
       if n =/ num_0 then Some("_0",[],tm) else None)
    else
      let h,args = strip_comb tm in
      match h with
        Const(c,_) when mem c (constructors (type_of tm)) -> Some(c,args,h)
      | _ -> None in
  let literal tm =
    is_numeral tm ||
    (match tm with
       Comb(Const(("int_of_num"|"real_of_num"|"n2w"|"word"),_),n) ->
         is_numeral n
     | Comb(Const("implode",_),_) -> frees tm = []
     | _ -> type_of tm = `:char` && frees tm = []) in
  (* a constructor at the type arguments of its datatype *)
  let con_at k tyl =
    let gt = get_const_type k in
    let rec res t = match t with
        Tyapp("fun",[_;b]) -> res b | _ -> t in
    mk_const(k,map2 (fun a b -> b,a) (snd(dest_type(res gt))) tyl) in
  let is_case tm =
    let h,args = strip_comb tm in
    match h with
      Const(c,_) when args <> [] ->
        let n = String.length c in
        n > 5 && String.sub c (n - 5) 5 = "_CASE" &&
        (let cs = constructors (type_of (hd args)) in
         cs <> [] && length args = length cs + 1)
    | _ -> false in
  (* ---- what a side needs to go on ---- *)
  let fuel = ref 0 in
  let burn () = decr fuel; if !fuel < 0 then raise Cake_fuel in
  (* st: (term, constructors it is not), and propositions decided *)
  let rec clauses c =
    match c with
      Comb(Comb(Const("_SEQPATTERN",_),p),q) -> clauses p @ clauses q
    | Abs(x,Abs(y,b)) ->
        let vs,b = strip_exists b in
        (match strip_comb b with
           Const("_UNGUARDED_PATTERN",_),[p;r] ->
             [vs,lhand p,None,lhand r]
         | Const("_GUARDED_PATTERN",_),[p;g;r] ->
             [vs,lhand p,Some g,lhand r]
         | _ -> failwith "clauses")
    | _ -> failwith "clauses" in
  let rec matchp (st,pr) vs e p =
        if is_var p && mem p vs then Same_yes [e,p] else
    if is_var p then (if e = p then Same_yes [] else Same_prop(mk_eq(e,p))) else
    match head p with
      Some(c,ps,h) ->
        (match head e with
           Some(d,es,_) ->
             if c <> d then Same_no else
             itlist2 (fun e p r ->
               match r with
                 Same_no -> Same_no
               | _ -> (match matchp (st,pr) vs e p,r with
                         Same_no,_ -> Same_no
                       | Same_yes a,Same_yes b -> Same_yes (a @ b)
                       | Same_yes _,r -> r
                       | s,_ -> s)) es ps (Same_yes [])
         | None ->
             if literal e && is_numeral e then
               (if c = "SUC" then
                  matchp (st,pr) vs
                    (mk_numeral(dest_numeral e -/ num_1)) (hd ps)
                else Same_no)
             else if exists (fun (t,l) -> aconv t e && mem c l) st
             then Same_no else Same_con(e,h))
    | None ->
        if aconv e p then Same_yes [] else
        if literal e && literal p then Same_no else
        (match e with
           Comb(Const("SUC",_),m) when is_numeral p ->
             matchp (st,pr) vs m (mk_numeral(dest_numeral p -/ num_1))
         | _ ->
         if is_numeral p &&
            exists (fun (t,l) -> aconv t e && mem "SUC" l) st then Same_no else
         decide pr (mk_eq(e,p)))
  and decide pr q =
    match (try Some(snd(find (fun (t,_) -> aconv t q) pr))
           with Failure _ -> None) with
      Some true -> Same_yes []
    | Some false -> Same_no
    | None -> Same_prop q in
  (* one side as far as it goes: the term, and what it is stuck on *)
  let rec whnf (st,pr) tm =
    burn ();
    match tm with
      Comb(Comb(Const("_MATCH",_),e),cs) ->
        let e,s = whnf (st,pr) e in
        if s <> Same_done then tm,s else
        let rec go l =
          match l with
            [] -> mk_const("ARB",[type_of tm,aty]),Same_done
          | (vs,p,g,r)::l ->
              (match matchp (st,pr) vs e p with
                 Same_no -> go l
               | Same_yes sub ->
                   (match g with
                      None -> whnf (st,pr) (nf (vsubst sub r))
                    | Some g ->
                        let g = nf (vsubst sub g) in
                        (match whnfb (st,pr) g with
                           Same_yes _ -> whnf (st,pr) (nf (vsubst sub r))
                         | Same_no -> go l
                         | s -> tm,s))
               | (Same_con _ | Same_prop _) as s -> tm,s) in
        go (clauses cs)
    | Comb(Const("_FUNCTION",_),cs) ->
        let x = genvar(fst(dest_fun_ty(type_of tm))) in
        mk_abs(x,mk_comb(mk_comb(mk_const("_MATCH",
          [type_of x,aty; snd(dest_fun_ty(type_of tm)),bty]),x),cs)),Same_done
    | Comb(Comb(Comb(Const("COND",_),c),a),b) ->
        (match whnfb (st,pr) c with
           Same_yes _ -> whnf (st,pr) a
         | Same_no -> whnf (st,pr) b
         | s -> tm,s)
    | Comb(_,_) when is_case tm ->
        let _,args = strip_comb tm in
        let e,s = whnf (st,pr) (hd args) in
        if s <> Same_done then tm,s else
        let cons = constructors (type_of e) in
        let rec app f l = match l with [] -> f | a::l -> app (red f a) l in
        (match head e with
           Some(c,es,_) ->
             whnf (st,pr) (app (el (index c cons) (tl args)) es)
         | None ->
             if is_numeral e then
               whnf (st,pr) (red (el 2 args)
                 (mk_numeral(dest_numeral e -/ num_1)))
             else
             let seen = try snd(find (fun (t,_) -> aconv t e) st)
                        with Failure _ -> [] in
             let c = find (fun c -> not (mem c seen)) cons in
             if c = "_0" then tm,Same_con(e,`0`) else
             let tyl = snd(dest_type(type_of e)) in
             tm,Same_con(e,con_at c tyl))
    | Comb(f,x) ->
        let f',s = whnf (st,pr) f in
        if s <> Same_done then tm,s else
        (match f' with
           Abs(_,_) -> whnf (st,pr) (nf (mk_comb(f',x)))
         | _ when f' == f -> tm,Same_done
         | _ -> mk_comb(f',x),Same_done)
    | _ -> tm,Same_done
  and boolean (st,pr) a b =
    (* two truth values *)
    if aconv a b then Same_yes [] else
    match whnfb (st,pr) a with
      Same_yes _ -> whnfb (st,pr) b
    | Same_no -> (match whnfb (st,pr) b with
                    Same_yes _ -> Same_no | Same_no -> Same_yes [] | s -> s)
    | s -> s
  and whnfb (st,pr) c =
    if c = `T` then Same_yes [] else if c = `F` then Same_no else
    match c with
      Comb(Comb(Const("=",_),a),b) when type_of a <> bool_ty ->
        if aconv a b then Same_yes [] else
        if literal a && literal b then Same_no else
        (match head a,head b with
           Some(p,_,_),Some(q,_,_) when p <> q -> Same_no
         | Some(_,(_::_ as l),_),Some(_,m,_)
             when not (literal a && literal b) ->
             (* argument by argument *)
             let rec go l m =
               match l,m with
                 a::l,b::m ->
                   (match (if type_of a = bool_ty
                           then boolean (st,pr) a b
                           else whnfb (st,pr) (mk_eq(a,b))) with
                      Same_yes _ -> go l m | s -> s)
               | _ -> Same_yes [] in
             go l m
         | _,Some(_,[],_) when not (literal b) || is_numeral b ->
             (match matchp (st,pr) [] a b with
                Same_prop _ -> decide pr c | r -> r)
         | _ -> decide pr c)
    | Comb(Const("~",_),a) ->
        (match whnfb (st,pr) a with
           Same_yes _ -> Same_no | Same_no -> Same_yes [] | s -> s)
    | _ ->
      (match decide pr c with
         Same_prop _ ->
           let c',s = whnf (st,pr) c in
           if s <> Same_done then s else
           if c' = c then Same_prop c else whnfb (st,pr) c'
       | r -> r) in
  fun a b ->
    let tv1 = Hashtbl.create 10 and tv2 = Hashtbl.create 10 in
    let v1 = Hashtbl.create 10 and v2 = Hashtbl.create 10 in
    let bij t1 t2 x y =
      match (try Some(Hashtbl.find t1 x) with Not_found -> None),
            (try Some(Hashtbl.find t2 y) with Not_found -> None) with
        None,None -> Hashtbl.add t1 x y; Hashtbl.add t2 y x; true
      | Some y',Some x' -> y' = y && x' = x
      | _ -> false in
    let rec ty a b =
      match a,b with
        (Tyvar _,_ | _,Tyvar _) when !same_loose -> true
      | Tyvar _,Tyvar _ -> bij tv1 tv2 a b
      | Tyapp(c,l),Tyapp(d,m) -> c = d && length l = length m &&
                                 forall2 ty l m
      | _ -> false in
    let sync b =
      (* what is known of HOL4's names so far, in its term *)
      let b = inst (Hashtbl.fold (fun y x l -> (x,y)::l) tv2 []) b in
      let l = Hashtbl.fold (fun y x l ->
        let y' = inst (Hashtbl.fold (fun y x l -> (x,y)::l) tv2 []) y in
        if type_of y' = type_of x then (x,y')::l else l) v2 [] in
      vsubst l b in
    let rec same st a b =
      burn ();
      if aconv a b then () else
      let a',s = whnf st a and b',t = whnf st b in
      if s = Same_done && t = Same_done then struc st a' b' else
      (* the same split on both sides, compared piece by piece *)
      let ok =
        match a',b' with
          Comb(Comb(Comb(Const("COND",_),c),x),y),
          Comb(Comb(Comb(Const("COND",_),d),u),v) ->
            (let save = map Hashtbl.copy [tv1;tv2] in
             let save2 = map Hashtbl.copy [v1;v2] in
             try same st c d; same st x u; same st y v; true
             with Cake_differ _ ->
               (let put t c = Hashtbl.reset t;
                              Hashtbl.iter (Hashtbl.add t) c in
                put tv1 (hd save); put tv2 (hd(tl save));
                put v1 (hd save2); put v2 (hd(tl save2)); false))
        | _ -> false in
      if ok then () else
      (* what is split on says which variables are the same *)
      (match a',b' with
         Comb(Comb(Const("_MATCH",_),x),_),Comb(Comb(Const("_MATCH",_),y),_)
         ->
           let save = map Hashtbl.copy [tv1;tv2] in
           let save2 = map Hashtbl.copy [v1;v2] in
           (try struc st x y with Cake_differ _ | Failure _ ->
              let put t c = Hashtbl.reset t;
                            Hashtbl.iter (Hashtbl.add t) c in
              put tv1 (hd save); put tv2 (hd(tl save));
              put v1 (hd save2); put v2 (hd(tl save2)))
       | _ -> ());
      let b' = sync b' in
      let _,t = if t = Same_done then b',t else whnf st b' in
      split st a' b' (if s = Same_done then t else s)
    and split (st,pr) a b s =
      match s with
        Same_con(e,h) ->
          let c = if is_numeral h then "_0" else fst(dest_const h) in
          let both = filter (fun (t,_) -> not (aconv t e)) st in
          let try_con h =
            let rec ap t = if type_of t = type_of e then t else
              ap (mk_comb(t,genvar(fst(dest_fun_ty(type_of t))))) in
            let ce = ap h in
            let r t = nf (subst [ce,e] t) in
            same (both,map (fun (p,v) -> r p,v) pr) (r a) (r b) in
          try_con h;
          let ex = c :: (try snd(find (fun (t,_) -> aconv t e) st)
                         with Failure _ -> []) in
          (match subtract (constructors (type_of e)) ex with
             [] -> ()
           | [d] when d <> "_0" ->
               (* the only one that is left is what it is *)
               try_con (con_at d (snd(dest_type(type_of e))))
           | _ -> same ((e,ex)::both,pr) a b)
      | Same_prop p ->
          same (st,(p,true)::pr) a b;
          same (st,(p,false)::pr) a b
      | _ -> raise(Cake_differ(a,b))
    and struc st a b =
      match a,b with
        Var _,Var _ ->
          if a = b && not (Hashtbl.mem v1 a) && not (Hashtbl.mem v2 b) &&
             fst(dest_var a) = fst(dest_var b) &&
             (fst(dest_var a)).[0] = '_' then ()
          else if not (ty (type_of a) (type_of b) && bij v1 v2 a b)
          then raise(Cake_differ(a,b))
      | Const(c,t),Const(d,u) ->
          if not (c = d && ty t u) then raise(Cake_differ(a,b))
      | Abs(x,s),Abs(y,t) ->
          if not (ty (type_of x) (type_of y)) then
            raise(Cake_differ(a,b));
          let g = genvar(type_of x) and g' = genvar(type_of y) in
          ignore(bij v1 v2 g g');
          same st (vsubst [g,x] s) (vsubst [g',y] t)
      | Abs(x,_),_ when is_fun (type_of b) ->
          if not (ty (type_of a) (type_of b)) then
            raise(Cake_differ(a,b));
          struc st a (mk_abs(let y = genvar(fst(dest_fun_ty(type_of b)))
                             in y,mk_comb(b,y)))
      | _,Abs(x,_) when is_fun (type_of a) ->
          if not (ty (type_of a) (type_of b)) then
            raise(Cake_differ(a,b));
          struc st (mk_abs(let y = genvar(fst(dest_fun_ty(type_of a)))
                           in y,mk_comb(a,y))) b
      | Comb(f,x),Comb(g,y) ->
          let hf,l = strip_comb a and hg,m = strip_comb b in
          if length l <> length m then
            (match record a b with
               Some(l,m) -> List.iter2 (same st) l m
             | None -> raise(Cake_differ(a,b)))
          else
            (match hf,hg with
               Const(c,_),Const(d,_) when c <> d || has_upd c ->
                 (match record a b with
                    Some(l,m) -> List.iter2 (same st) l m
                  | None -> raise(Cake_differ(a,b)))
             | _ -> struc st hf hg; List.iter2 (same st) l m)
      | _ -> (match record a b with
                Some(l,m) -> List.iter2 (same st) l m
              | None -> raise(Cake_differ(a,b)))
    and has_upd c =
      let n = String.length c in
      n > 5 && String.sub c (n - 5) 5 = "_fupd"
    and is_fun t = match t with Tyapp("fun",_) -> true | _ -> false
    and record a b =
      (* two values of a record type, field by field: written out, an
         update of another one, or any other term *)
      match type_of a with
        Tyapp(n,_) when can (assoc n) !the_records &&
                        ty (type_of a) (type_of b) ->
          let flds = map fst (assoc n !the_records) in
          let mk tm = match strip_comb tm with
              Const(c,_),l when c = "mk_" ^ n && length l = length flds ->
                Some l
            | _ -> None in
          let upd_of tm = match tm with
              Comb(Comb(Const(u,_),f),r) ->
                (try Some(find (fun g -> u = n ^ "_" ^ g ^ "_fupd") flds,
                          f,r)
                 with Failure _ -> None)
            | _ -> None in
          let rec get tm g =
            match mk tm with
              Some l -> assoc g (zip flds l)
            | None ->
                (match upd_of tm with
                   Some(h,f,r) ->
                     if h = g then red f (get r g) else get r g
                 | None ->
                     let c = n ^ "_" ^ g in
                     let gt = get_const_type c in
                     let i = type_match (fst(dest_fun_ty gt))
                               (type_of tm) [] in
                     mk_comb(mk_const(c,i),tm)) in
          if mk a = None && upd_of a = None &&
             mk b = None && upd_of b = None then None else
          Some(map (get a) flds,map (get b) flds)
      | _ -> None in
    let clear () = do_list Hashtbl.reset [tv1;tv2];
                   do_list Hashtbl.reset [v1;v2] in
    let pair a b = clear (); fuel := 50000; same ([],[]) a b in
    let a = nf a and b = nf b in
    let l = conjs a and m = conjs b in
    (* the clauses of a definition: HOL4's clause against the one of
       the port that has it as an instance *)
    let eqn t = match t with
        Comb(Comb(Const("=",_),l),r) ->
          (match strip_comb l with
             Const(c,_),args when args <> [] && c <> "=" -> l,r,c
           | _ -> failwith "eqn")
      | _ -> failwith "eqn" in
    let rec insts l m =
      (* every clause of m is an instance of one of l *)
      let left = ref 2000 in
      let rec one (u,r,c) =
        decr left; if !left < 0 then raise Cake_fuel;
        (* a variable of u where a clause of l has a constructor *)
        let rec spot p e =
          match p,e with
            _,Var _ -> (match head p with
                          Some(_,_,h) -> [e,h]
                        | None -> if is_numeral p then [e,`SUC`] else [])
          | _ when is_numeral p || is_numeral e -> []
          | _ ->
            (match head p,head e with
               Some(c,ps,_),Some(d,es,_) when c = d ->
                 itlist2 (fun p e l -> spot p e @ l) ps es []
             | _ -> []) in
        let deeper () =
          let cand = itlist (fun s l -> l @
            (try let u',_,c' = eqn s in
                 let a = snd(strip_comb u') and b = snd(strip_comb u) in
                 if c <> c' || length a <> length b then [] else
                 itlist2 (fun p e l -> spot p e @ l) a b []
             with Failure _ -> [])) l [] in
          match cand with
            [] -> raise(Cake_differ(u,mk_var("no clause",bool_ty)))
          | (v,_)::_ ->
              let tyl = snd(dest_type(type_of v)) in
              do_list (fun k ->
                let h = if k = "_0" then `0` else con_at k tyl in
                let rec app t = if type_of t = type_of v then t else
                  app (mk_comb(t,genvar(fst(dest_fun_ty(type_of t))))) in
                let t = app h in
                one (vsubst [t,v] u,nf (vsubst [t,v] r),c))
                (match constructors (type_of v) with
                   [] -> raise(Cake_differ(u,mk_var("no clause",bool_ty)))
                 | ks -> ks) in
        let rec try_ cs =
          match cs with
            [] -> deeper ()
          | s::cs ->
              let u',r',c' = eqn s in
              if c <> c' then try_ cs else
              let n = length(snd(strip_comb u))
              and n' = length(snd(strip_comb u')) in
              (* fewer arguments on one side *)
              let ext u r k =
                let rec go u r k = if k <= 0 then u,r else
                  let y = genvar(fst(dest_fun_ty(type_of u))) in
                  go (mk_comb(u,y)) (nf(mk_comb(r,y))) (k - 1) in
                go u r k in
              let u,r = ext u r (n' - n) and u',r' = ext u' r' (n - n') in
              (* the variables apart *)
              let fv = frees (mk_eq(u',r')) in
              let sub = map (fun v -> genvar(type_of v),v) fv in
              let u' = vsubst sub u' and r' = vsubst sub r' in
              match (try Some(term_match [] u' u) with Failure _ -> None)
              with None -> try_ cs
              | Some i ->
                  clear (); fuel := 20000;
                  let r' = nf (instantiate i r') in
                  do_list (fun v -> ignore(bij v1 v2 v v)) (frees u);
                  do_list (fun v -> ignore(bij tv1 tv2 v v))
                          (type_vars_in_term u);
                  same ([],[]) r' r in
        try_ l in
      do_list (fun t -> one (eqn t)) m in
    try if length l = length m then List.iter2 pair l m else pair a b
    with (Cake_differ _ | Cake_fuel) as e ->
      (match (try Some(map eqn l,map eqn m) with Failure _ -> None) with
         None -> raise e
       | Some _ ->
           (try insts l m with
              (Cake_differ _ | Failure _ | Cake_fuel) as e ->
             (try insts m l with (Cake_differ _ | Failure _ | Cake_fuel) ->
                raise e)));;

(* HOL4's term with the type variables of the port's, where both are an
   equation about one constant: a split puts pieces of the one side into
   the other, which needs the types to be the same and not only alike *)
let hol4_sametypes a b =
  let hd tm = fst(strip_comb(lhand(snd(strip_forall
                (hd(conjuncts(snd(strip_forall tm)))))))) in
  try let c = hd b in
      let n = fst(dest_const c) in
      let d = find_term (fun t -> is_const t && fst(dest_const t) = n) a in
      let tys = type_vars_in_term b in
      let b' = inst (map (fun v -> mk_vartype("h_" ^ dest_vartype v),v) tys)
                 b in
      inst (type_match (type_of (hd b')) (type_of d) []) b'
  with Failure _ -> b;;

let hol4_eqterm a b =
  same_lets := false;
  try hol4_eqterm a b with (Cake_differ _ | Cake_fuel | Failure _) as e ->
  same_lets := true;
  try hol4_eqterm a b; same_lets := false
  with (Cake_differ _ | Cake_fuel | Failure _) ->
    same_lets := false; raise e;;

let hol4_eqterm a b =
  try hol4_eqterm a b with (Cake_differ _ | Cake_fuel | Failure _) as e ->
  let b' = hol4_sametypes a b in
  if b' = b then raise e else
  try hol4_eqterm a b'
  with (Cake_differ _ | Cake_fuel | Failure _) -> raise e;;

let hol4_check (nm,a,b) =
  let say s = print_string ("HOL4SAME " ^ s ^ "\n") in
  let show tm =
    let s = String.map (fun c -> if c = '\n' then ' ' else c)
              (try string_of_term tm with _ -> "?") in
    (if String.length s > 300 then String.sub s 0 300 ^ "..." else s)
    ^ " : " ^ (try string_of_type (type_of tm) with _ -> "?") in
  let loose () =
    same_loose := true;
    let r = (try hol4_eqterm a b; true with
               (Cake_differ _ | Cake_fuel | Failure _ | Invalid_argument _)
                 -> false
             | e -> same_loose := false; raise e) in
    same_loose := false; r in
  (try hol4_eqterm a b; say ("yes " ^ nm) with
     (Cake_differ _ | Failure _) as e when loose () ->
       (match e with
          Cake_differ(a,b) ->
            say ("TYPES " ^ nm ^ " | " ^ show a ^ " | " ^ show b)
        | _ -> say ("TYPES " ^ nm ^ " | | "))
   | Cake_differ(a,b) ->
       say ("DIFF " ^ nm ^ " | " ^ show a ^ " | " ^ show b)
   | Cake_fuel -> say ("DIFF " ^ nm ^ " | fuel | ")
   | Failure s -> say ("DIFF " ^ nm ^ " | failure " ^ s ^ " | ")
   | Invalid_argument s -> say ("DIFF " ^ nm ^ " | invalid " ^ s ^ " | "));;

(* all of them or the ones that a file names, and none of them for longer
   than some seconds.  (Loading this file again makes another Cake_slow,
   so the handler is set here and not once.) *)
exception Cake_slow;;
let hol4_check_if secs p =
  Sys.set_signal Sys.sigalrm
    (Sys.Signal_handle (fun _ -> raise Cake_slow));
  let n = ref 0 in
  do_list (fun ((nm,_,_) as q) ->
      if p nm then
       (incr n;
        (try ignore(Unix.alarm secs); hol4_check q; ignore(Unix.alarm 0)
         with Cake_slow ->
           print_string ("\nHOL4SAME DIFF " ^ nm ^ " | slow | \n"))))
    (rev !hol4_pairs);
  print_string ("HOL4CHECKED " ^ string_of_int !n ^ "\n");;

let hol4_check_all () = hol4_check_if 3 (fun _ -> true);;

let hol4_check_file secs f =
  let t = Hashtbl.create 1000 in
  let ic = open_in f in
  (try while true do Hashtbl.replace t (input_line ic) () done
   with End_of_file -> close_in ic);
  hol4_check_if secs (Hashtbl.mem t);;

(* a statement of the port that is the one of HOL4 but for being about more
   types: the variables that say so when they get the type they have in HOL4
   (tools/hol4/types.py), each of them only if it is needed:

     HOL4TYPE theory.name var type ... (tabs)                           *)
let hol4_types_of (nm,a,b) =
  let vb = variables b in
  let rec go a used n =
    if n > 8 then failwith "hol4_types_of" else
    match (try Some(tryfind (fun v ->
             let w = find (fun w -> fst(dest_var w) = fst(dest_var v)) vb in
             let i = type_match (type_of v) (type_of w) [] in
             if forall (fun (t,_) -> is_vartype t) i then fail ()
             else (let s = string_of_type (type_of w) in
                   fst(dest_var v) ^ "\t" ^ s),inst i a) (variables a))
           with Failure _ -> None) with
      None -> hol4_eqterm a b; rev used
    | Some(v,a') -> go a' (v::used) (n + 1) in
  go a [] 0;;

let hol4_types_file f =
  let t = Hashtbl.create 1000 in
  let ic = open_in f in
  (try while true do Hashtbl.replace t (input_line ic) () done
   with End_of_file -> close_in ic);
  Sys.set_signal Sys.sigalrm
    (Sys.Signal_handle (fun _ -> raise Cake_slow));
  do_list (fun ((nm,_,_) as q) ->
      if Hashtbl.mem t nm then
        (try ignore(Unix.alarm 2);
             let l = hol4_types_of q in
             ignore(Unix.alarm 0);
             if l <> [] then
               print_string ("\nHOL4TYPE\t" ^ nm ^ "\t" ^
                             String.concat "\t" l ^ "\n")
         with Cake_slow -> ()
            | _ -> ignore(Unix.alarm 0)))
    (rev !hol4_pairs);;

(* the free variables of what HOL4 prints: tools/hol4/free.py says which
   of them are no variables in HOL4, but constants that the port has not *)
let hol4_frees () =
  do_list (fun (nm,_,b) ->
      match frees b with
        [] -> ()
      | l -> print_string ("HOL4FREE " ^ nm ^ " " ^
               String.concat " " (map (fst o dest_var) l) ^ "\n"))
    (rev !hol4_pairs);;
