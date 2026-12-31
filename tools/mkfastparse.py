#!/usr/bin/env python3
"""HOL Light's own term parser and typechecker, faster

     tools/mkfastparse.py tmp/fastparse.ml

   writes a file that an abstract and a resolution round load over
   HOL Light.  It is the text of preterm.ml and parser.ml with three
   things changed, none of which changes what a term is read as:

   - whether a name is a constant, and its type, comes out of a hash
     table and not out of a scan of the list of every constant;
   - a constant of a term is an instance of a kept one, for the same
     reason;
   - the overloads are resolved by propagation before anything is
     guessed: where the types leave one candidate it is taken, until
     nothing changes, and what is left is searched in the order in
     which HOL Light searches everything.  HOL Light only searches,
     and that is exponential in a big term.
"""
import re, subprocess, sys, os

OPAM = os.path.expanduser('~/.opam/hol-light/lib/hol_light/')

HEAD = r'''
let cake_ct = Hashtbl.create 100000;;
let cake_ct_seen = ref ([]:(string*hol_type)list);;

let cake_const_type s =
  let l = constants () in
  if l != !cake_ct_seen then
   (let rec add k =
      if k != !cake_ct_seen then
        match k with
          (s,ty)::r -> Hashtbl.replace cake_ct s ty; add r
        | [] -> () in
    add l; cake_ct_seen := l);
  try Hashtbl.find cake_ct s with Not_found -> failwith "find";;

let cake_ct_term = Hashtbl.create 100000;;

let cake_mconst (c,ty) =
  try let uty = cake_const_type c in
      let gen = try Hashtbl.find cake_ct_term c with Not_found ->
                let g = mk_const(c,[]) in
                Hashtbl.replace cake_ct_term c g; g in
      let con = if uty = ty then gen else inst (type_match uty ty []) gen in
      if type_of con = ty then con else fail()
  with Failure _ ->
    failwith "mk_const: generic type cannot be instantiated";;

(* the overloaded names whose constant the types leave no choice in *)

let cake_forced = ref ([]:string list);;

'''

RESOLVE = r'''let resolve_interface ptm _ env =
    let rec coll ptm acc =
      match ptm with
        Combp(f,x) -> coll f (coll x acc)
      | Absp(v,bod) -> coll v (coll bod acc)
      | Constp(s,ty) ->
          let maps = filter (fun (s',_) -> s' = s) (!the_interface) in
          if maps = [] then acc else
          (s,ty,map (fun (_,(_,ty')) -> ty') maps)::acc
      | _ -> acc in
    let add env ty t = unify None env (pretype_instance t) ty in
    let rec prop sure env l =
      let env = ref env and changed = ref false in
      let l' = itlist (fun (s,ty,ts) k -> (s,ty,ts)::k) l [] in
      let rec go l =
        match l with
          [] -> []
        | (s,ty,ts)::r ->
            match filter (fun t -> can (add (!env) ty) t) ts with
              [] -> failwith "resolve_interface"
            | [t] -> env := add (!env) ty t; changed := true;
                     if sure then cake_forced := s :: !cake_forced;
                     go r
            | v -> let h = (s,ty,v) in h :: go r in
      let l'' = go l' in
      if !changed && l'' <> [] then prop sure (!env) l''
      else !env,l'' in
    let rec search sure env l =
      match prop sure env l with
        env,[] -> env
      | env,(s,ty,ts)::r ->
          tryfind (fun t -> search false (add env ty t) r) ts in
    cake_forced := [];
    search true env (coll ptm [])
  in
'''

TAIL = r'''
(* the overloads of the names that a term does not have are in no
   one's way when they are not there *)

let cake_with_tokens toks f =
  let ifc = !the_interface in
  let h = Hashtbl.create 100 in
  do_list (function Ident s -> Hashtbl.replace h s ()
                  | Resword s -> Hashtbl.replace h s ()) toks;
  (* the constants that the parser itself writes *)
  do_list (fun s -> Hashtbl.replace h s ())
    ["GABS";"GEQ";"LET";"LET_END";"COND";"SETSPEC";"GSPEC";"INSERT";
     "EMPTY";"CONS";"NIL";"NUMERAL";"BIT0";"BIT1";"ASCII"];
  let word s = s <> "" && (isalpha (String.sub s 0 1)) in
  the_interface := filter (fun (s,_) -> not (word s) || Hashtbl.mem h s) ifc;
  try let r = f () in the_interface := ifc; r
  with e -> (the_interface := ifc; raise e);;

let parse_term s =
  let before = !cake_wild_counter in
  let toks = (flat o map cake_wild_tokens o lex o explode) s in
  let tm = cake_with_tokens toks (fun () ->
    let ptm,l = cake_parse_preterm toks in
    if l <> [] then failwith "Unparsed input following term" else
    (cake_term_of_preterm o (cake_retypecheck [])) ptm) in
  if !cake_wild_counter = before then tm else cake_name_wildcards tm;;
'''


def main():
  p = open(OPAM + 'preterm.ml').read()
  q = open(OPAM + 'parser.ml').read()
  a = p.index('let type_of_pretype,term_of_preterm,retypecheck =')
  e = 'type_of_pretype,term_of_preterm,retypecheck;;'
  p = p[a:p.index(e, a) + len(e)]
  p = p.replace('let type_of_pretype,term_of_preterm,retypecheck =',
                'let _,cake_term_of_preterm,cake_retypecheck =', 1)
  i = p.index('let rec resolve_interface ptm cont env =')
  j = p.index('  (* ---', i)
  p = p[:i] + RESOLVE + '\n' + p[j:]
  a = q.index('let parse_preterm =')
  q = q[a:q.index('\nlet parse_type s =', a)]
  q = q[:q.rindex(';;') + 2].replace('let parse_preterm =',
                                     'let cake_parse_preterm =', 1)
  t = (p + '\n\n' + q).replace('get_const_type', 'cake_const_type')
  t = re.sub(r'\bmk_mconst\b', 'cake_mconst', t)
  open(sys.argv[1], 'w').write(HEAD + t + '\n' + TAIL)
  return 0


if __name__ == '__main__': sys.exit(main())
