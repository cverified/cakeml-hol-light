(* tools/hol4/same.ml: is a theorem of the port the one that HOL4 has?
   A port with CAKE_SAME=1 (tools/dryport.py) has, after every block,
   what HOL4 prints for its theorems in the words of the port.  This
   keeps the two terms of each, and tools/hol4/samecheck.ml, which is
   loaded after the port, compares them.                              *)

let hol4_pairs = ref ([]:(string * term * term) list);;

let hol4_same nm th mk =
  match (try Some(mk ()) with
           Failure e -> print_string
             ("HOL4SAME NOREAD " ^ nm ^ " | " ^ e ^ "\n"); None
         | _ -> print_string
             ("HOL4SAME NOREAD " ^ nm ^ " | exception\n"); None) with
    None -> ()
  | Some tm -> hol4_pairs := (nm,concl th,tm) :: !hol4_pairs;;
