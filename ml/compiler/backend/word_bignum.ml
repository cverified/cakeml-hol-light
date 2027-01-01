(* ======================================================== *)
(*  word_bignum: ported from HOL4's
    compiler/backend/word_bignumScript.sml
    A definition theory, with 17 definitions, 2 datatypes and 2
    theorems.  Needed by 13 files of the port.  *)
(* ======================================================== *)

(*
  The bignum library used by the CakeML compiler. Note that the
  implementation is automatically generated from a shallow embedding
  that is part of the HOL distribution in mc_multiwordTheory.
*)

needs "compiler/backend/backend_common.ml";;
needs "compiler/backend/bvi_tailrec.ml";;
needs "compiler/backend/stackLang.ml";;
needs "compiler/backend/wordLang.ml";;
needs "compiler/encoders/asm/asm.ml";;
needs "lib/balanced_map.ml";;
needs "lib/errorMonad.ml";;
needs "lib/mc_multiword.ml";;
needs "lib/multiword.ml";;
needs "lib/peg.ml";;
needs "lib/regexp_compiler.ml";;
needs "lib/sptree.ml";;
needs "lib/term.ml";;
needs "semantics/ast.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "word_bignum"
  ["ast"; "wordLang"];;

(* syntax of a little language *)

let address_INDUCT,address_RECURSION = define_datatype
  "address =
     word_bignum_In1
   | word_bignum_In2
   | word_bignum_Out";;

let mini_INDUCT,mini_RECURSION = define_datatype
  "mini =
     word_bignum_Skip
   | word_bignum_Assign num ('a word_exp)
   | word_bignum_Delete (num list)
   | word_bignum_Seq mini mini
   | word_bignum_Load num num address
   | word_bignum_Store num num
   | word_bignum_If cmp num ('a asm_reg_imm) mini mini
   | word_bignum_Swap
   | word_bignum_Add num num num ('a asm_reg_imm) ('a asm_reg_imm)
   | word_bignum_Sub num num num ('a asm_reg_imm) ('a asm_reg_imm)
   | word_bignum_Mul num num num num
   | word_bignum_Div num num num num num
   | word_bignum_Loop bool (num list) mini
   | word_bignum_Continue
   | word_bignum_Rec (num list) (num list)
     // the following is only used by the semantics
   | word_bignum_LoopBody mini";;


(* syntax helper funs *)

(* syntax helper funs *)

(* HOL4 builds a term of the deep embedding in a quotation, where
   its typechecker makes the type of the word of every piece the
   same one; the port builds the pieces one by one, so it gives
   each the type variable of the others *)

let at_A tm =
  inst (map (fun v -> `:A`,v) (type_vars_in_term tm)) tm;;

let skip_tm = `word_bignum_Skip:(A)mini`;;
let swap_tm = `word_bignum_Swap:(A)mini`;;
let continue_tm = `word_bignum_Continue:(A)mini`;;

let mk_Delete n = at_A (list_mk_icomb "word_bignum_Delete" [n]);;
let mk_Assign (n,x) =
  at_A (list_mk_icomb "word_bignum_Assign" [n; x]);;
let mk_Rec (xs,ys) =
  at_A (list_mk_icomb "word_bignum_Rec" [xs; ys]);;
let mk_Seq (p1,p2) =
  at_A (list_mk_icomb "word_bignum_Seq" [p1; p2]);;
let mk_Store (n,i) =
  at_A (list_mk_icomb "word_bignum_Store" [n; i]);;
let mk_Loop (b,ns,p) =
  at_A (list_mk_icomb "word_bignum_Loop" [b; ns; p]);;
let mk_Load (n,i,a) =
  at_A (list_mk_icomb "word_bignum_Load" [n; i; a]);;
let mk_Imm w = at_A (list_mk_icomb "asm_Imm" [w]);;
let mk_Reg n = at_A (list_mk_icomb "asm_Reg" [n]);;

let is_Rec tm =
  try fst(dest_const(fst(strip_comb tm))) = "word_bignum_Rec"
  with Failure _ -> false;;

let mk_If (c,r,ri,p1,p2) =
  at_A (list_mk_icomb "word_bignum_If" [c; r; ri; p1; p2]);;

(* generate deep embeddings *)

let my_dest_let tm =
  let bs,b = dest_let tm in
  if length bs = 1 then hd bs,b else failwith "my_dest_let";;

(* a register is a variable r<n> of the type of a machine word *)

let dest_reg v =
  let n,ty = dest_var v in
  if not (is_type ty && fst(dest_type ty) = "word" &&
          n.[0] = 'r')
  then failwith "dest_reg" else
  mk_small_numeral (int_of_string
    (String.sub n 1 (String.length n - 1)));;

let binops =
  [`word_add (v:(A)word) w`,`asm_Add`;
   `word_sub (v:(A)word) w`,`asm_Sub`;
   `word_and (v:(A)word) w`,`asm_And`;
   `word_xor (v:(A)word) w`,`asm_Xor`;
   `word_or (v:(A)word) w`,`asm_Or`];;

let shifts =
  [`word_lsr (v:(A)word) n`,`Lsr`;
   `word_lsl (v:(A)word) n`,`Lsl`;
   `word_asr (v:(A)word) n`,`Asr`];;

(* HOL4 reads these patterns with match_term, which instantiates
   the type of the words and the variables of the pattern *)

let matches pat tm = can (term_match [] pat) tm;;

(* the same constant, at any type (HOL4's same_const) *)

let same_const x y =
  try fst (dest_const x) = fst (dest_const y)
  with Failure _ -> false;;

(* the little of HOL4's wordsSyntax that the translation uses *)

let is_n2w tm = matches `(n2w n):(A)word` tm;;

let dest_word_1comp tm =
  if matches `word_1comp (w:(A)word)` tm then rand tm
  else failwith "dest_word_1comp";;

let word_ty_of tm = hd (snd (dest_type (type_of tm)));;

(* a word of the size of another one, and the Const of wordLang
   that holds it *)

let mk_word tm n =
  inst [word_ty_of tm,`:A`]
       (mk_comb(`n2w:num->(A)word`,mk_small_numeral n));;

let mk_Const_of n =
  mk_comb(`word_Const:(A)word->(A)word_exp`,
          mk_comb(`n2w:num->(A)word`,n));;

let rec get_exp x =
  (* Var *)
  try let n = dest_reg x in at_A (list_mk_icomb "word_Var" [n])
  with Failure _ ->
  (* Const *)
  try if not (is_n2w x) then failwith "get_exp" else
      at_A (list_mk_icomb "word_Const" [x])
  with Failure _ ->
  (* Op *)
  try let _,name = find (fun (pat,_) -> matches pat x) binops in
      let x1 = get_exp (rand (rator x)) in
      let x2 = get_exp (rand x) in
      at_A (list_mk_icomb "word_Op"
              [name; mk_list([x1; x2],type_of x1)])
  with Failure _ ->
  (* Shift *)
  try let _,name = find (fun (pat,_) -> matches pat x) shifts in
      let x1 = get_exp (rand (rator x)) in
      let x2 = rand x in
      at_A (list_mk_icomb "word_Shift"
              [name; x1; mk_Const_of x2])
  with Failure _ ->
  (* ~ *)
  let r = dest_word_1comp x in
  get_exp (list_mk_icomb "word_xor"
             [r; list_mk_icomb "word_sub"
                   [mk_word r 0; mk_word r 1]]);;

let cmps =
  [`word_lo (v:(A)word) w`,`asm_Lower`;
   `word_lt (v:(A)word) w`,`asm_Less`;
   `(v:(A)word) = w`,`asm_Equal`];;

let dest_reg_imm ri =
  try mk_Reg (dest_reg ri) with Failure _ ->
  if is_n2w ri then mk_Imm ri else failwith "dest_reg_imm";;

let get_guard b =
  (* Op *)
  try let _,name = find (fun (pat,_) -> matches pat b) cmps in
      let x1 = dest_reg (rand (rator b)) in
      let x2 = dest_reg_imm (rand b) in
      (name,x1,x2)
  with Failure _ ->
  (* Test *)
  let l,r = dest_eq b in
  if not (is_n2w r && matches `word_and (v:(A)word) w` l)
  then failwith "get_guard" else
  (`asm_Test`,dest_reg (rand (rator l)),dest_reg_imm (rand l));;

let dest_lupdate_let tm =
  let (v,r),body = my_dest_let tm in
  if not (aconv v (rand r) &&
          matches `LUPDATE a (w2n (r:(A)word)) (zs:(B)list)` r)
  then failwith "dest_lupdate_let" else
  let x = rand (rator (rator r)) in
  let y = rand (rand (rator r)) in
  (x,y,body);;

let dest_el_let tm =
  let (v,r),body = my_dest_let tm in
  if not (matches `EL (w2n (r:(A)word)) (zs:(B)list)` r)
  then failwith "dest_el_let"
  else
  let a = fst (dest_var (rand r)) in
  let a = if a = "xs" then `word_bignum_In1` else
          if a = "ys" then `word_bignum_In2` else
          if a = "zs" then `word_bignum_Out` else failwith "dest_el_let" in
  let y = rand (rand (rator r)) in
  (v,y,a,body);;

let dest_single_add_sub_let pat tm =
  let (v,r),body = my_dest_let tm in
  if not (matches pat r) then failwith "dest_single_add_sub_let" else
  let a1,a2 = dest_pair v in
  let a1 = dest_reg a1 and a2 = dest_reg a2 in
  let args = snd (strip_comb r) in
  let r1 = dest_reg (el 0 args) in
  let r2 = dest_reg_imm (el 1 args) in
  let r3 = dest_reg_imm (el 2 args) in
  (a1,a2,r1,r2,r3,body);;

let dest_single_add_let =
  dest_single_add_sub_let
    `single_add_word (r0:(A)word) r1 ri`;;
let dest_single_sub_let =
  dest_single_add_sub_let
    `single_sub_word (r0:(A)word) r1 ri`;;

let dest_single_mul_let tm =
  let (v,r),body = my_dest_let tm in
  if not (matches `single_mul (r0:(A)word) r2 (n2w 0)` r)
  then failwith "dest_single_mul_let" else
  let a1,a2 = dest_pair v in
  let a1 = dest_reg a1 and a2 = dest_reg a2 in
  let args = snd (strip_comb r) in
  let r1 = dest_reg (el 0 args) in
  let r2 = dest_reg (el 1 args) in
  (a1,a2,r1,r2,body);;

let dest_single_div_let tm =
  let (v,r),body = my_dest_let tm in
  if not (matches `single_div (r2:(A)word) r0 r1` r)
  then failwith "dest_single_div_let" else
  let a1,a2 = dest_pair v in
  let a1 = dest_reg a1 and a2 = dest_reg a2 in
  let args = snd (strip_comb r) in
  let r1 = dest_reg (el 0 args) in
  let r2 = dest_reg (el 1 args) in
  let r3 = dest_reg (el 2 args) in
  (a1,a2,r1,r2,r3,body);;

let get_let tm =
  (* Load *)
  try let r,i,a,rest = dest_el_let tm in
      (mk_Load (dest_reg r,dest_reg i,a),rest)
  with Failure _ ->
  (* Store *)
  try let r,i,rest = dest_lupdate_let tm in
      (mk_Store (dest_reg r,dest_reg i),rest)
  with Failure _ ->
  (* Assign *)
  try let (v,x),rest = my_dest_let tm in
      let n = dest_reg v in
      let e = get_exp x in
      (mk_Assign (n,e),rest)
  with Failure _ ->
  (* Swap *)
  try let (v,x),rest = my_dest_let tm in
      if not (is_pair x) then failwith "get_let" else
      let xs = filter (fun c -> fst(dest_const c) <> ",")
                      (find_terms is_const x) in
      if length xs <> 0 then failwith "get_let" else
      (swap_tm,rest)
  with Failure _ ->
  (* Add *)
  try let a1,a2,r1,r2,r3,rest = dest_single_add_let tm in
      (at_A (list_mk_icomb "word_bignum_Add" [a1;a2;r1;r2;r3]),rest)
  with Failure _ ->
  (* Sub *)
  try let a1,a2,r1,r2,r3,rest = dest_single_sub_let tm in
      (at_A (list_mk_icomb "word_bignum_Sub" [a1;a2;r1;r2;r3]),rest)
  with Failure _ ->
  (* Mul *)
  try let a1,a2,r1,r2,rest = dest_single_mul_let tm in
      (at_A (list_mk_icomb "word_bignum_Mul" [a1;a2;r1;r2]),rest)
  with Failure _ ->
  (* Div *)
  let a1,a2,r1,r2,r3,rest = dest_single_div_let tm in
  (at_A (list_mk_icomb "word_bignum_Div" [a1;a2;r1;r2;r3]),rest);;

let code_defs = ref ([]:thm list);;
let prev_trans = ref ([]:(term * term) list);;

(* the name of a function that the translation needs and that is
   not translated yet.  HOL4 raises UnableToTranslate for it, an
   exception of its own, so that the handlers of the translation
   (which catch a HOL_ERR) let it through; the port raises
   Invalid_argument, which its handlers (which catch a Failure)
   let through in the same way *)

let unable_to_translate str =
  invalid_arg ("UnableToTranslate " ^ str);;

let dest_unable e =
  match e with
    Invalid_argument s when String.length s > 18 &&
                            String.sub s 0 18 = "UnableToTranslate " ->
      String.sub s 18 (String.length s - 18)
  | _ -> raise e;;

let rec dest_tuple tm =
  try let x,y = dest_pair tm in dest_tuple x @ dest_tuple y
  with Failure _ -> [tm];;

let get_full_prog inp tm =
  let immediate_deps = ref ([]:term list) in
  let ret_tm = ref skip_tm in
  let cont_tm = ref continue_tm in
  let ret_vars = ref ([]:term list) in
  let cont_vars = ref ([]:term list) in
  (* helpers *)
  let dest_num_let tm =
    let bs,b = dest_let tm in
    if type_of (snd (hd bs)) = `:num` then b
    else failwith "dest_num_let" in
  let dest_num_if tm =
    let x,(_,z) = dest_cond tm in
    let l,_ = dest_eq x in
    if type_of l = `:num` then z else failwith "dest_num_if" in
  let dest_num_let_or_if tm =
    try dest_num_if tm with Failure _ -> dest_num_let tm in
  let dest_rec_let tm =
    let (_,y),rest = my_dest_let tm in
    let saves,call = dest_pair y in
    (saves,call,rest) in
  (* main function *)
  let rec get_prog tm =
    (* return *)
    if is_var tm || is_pair tm
    then (ret_vars := frees tm; !ret_tm)
    else
    (* let *)
    try let x,rest = get_let tm in mk_Seq (x,get_prog rest)
    with Failure _ ->
    (* previous translation *)
    try let (_,x),rest = my_dest_let tm in
        let f = repeat rator x in
        let _,code = find (fun (x,_) -> same_const x f)
                            (!prev_trans) in
        immediate_deps := code :: (!immediate_deps);
        mk_Seq (code,get_prog rest)
    with Failure _ ->
    (* recursive let *)
    try let saves,call,rest = dest_rec_let tm in
        let saves = map dest_reg (dest_tuple saves) in
        let saves = mk_list (saves,`:num`) in
        let dels = mk_list ([],`:num`) in
        cont_vars := frees call;
        mk_Seq (mk_Rec (saves,dels),get_prog rest)
    with Failure _ ->
    (* If *)
    try let b,(t1,t2) = dest_cond tm in
        let x1,x2,x3 = get_guard b in
        mk_If (x1,x2,x3,get_prog t1,get_prog t2)
    with Failure _ ->
    if is_const (rator tm) && (is_var (rand tm) || is_pair (rand tm))
    then (cont_vars := frees tm; !cont_tm) else
    try get_prog (dest_num_let_or_if tm)
    with Failure _ ->
      try let (_,x),_ = my_dest_let tm in
          unable_to_translate (fst (dest_const (repeat rator x)))
      with Failure e ->
        (print_string "Unable to translate\n\n";
         print_string (string_of_term tm);
         print_string "\n\n"; failwith e) in
  (* compute deps *)
  let init_prog = get_prog tm in
  (* compute what vars are deleted or assigned *)
  let x = list_mk_conj
            (mk_eq (init_prog,init_prog) ::
             map concl (filter (fun th -> exists (same_const
                                        (lhs (concl th)))
                                        (!immediate_deps))
                               (!code_defs))) in
  (* the name of the head of a term, so that the patterns below
     are only matched against a term that can match one of them
     (a run of the translation walks every term that it has made
     so far, which is slow enough as it is) *)
  let head_name tm =
    try fst (dest_const (fst (strip_comb tm))) with Failure _ -> "" in
  let is_delete tm =
    head_name tm = "word_bignum_Delete" &&
    can (term_match [] `(word_bignum_Delete n):(A)mini`) tm in
  let is_assign tm =
    mem (head_name tm)
        ["word_bignum_Assign"; "word_bignum_Load"; "word_bignum_Add";
         "word_bignum_Sub"; "word_bignum_Mul"; "word_bignum_Div"] &&
    exists (fun pat -> can (term_match [] pat) tm)
      [`(word_bignum_Assign n):(A)word_exp->(A)mini`;
       `(word_bignum_Load n):num->address->(A)mini`;
       `(word_bignum_Add n1 n2):num->(A)asm_reg_imm->(A)asm_reg_imm
          ->(A)mini`;
       `(word_bignum_Add n1):num->num->(A)asm_reg_imm
          ->(A)asm_reg_imm->(A)mini`;
       `(word_bignum_Sub n1 n2):num->(A)asm_reg_imm->(A)asm_reg_imm
          ->(A)mini`;
       `(word_bignum_Sub n1):num->num->(A)asm_reg_imm
          ->(A)asm_reg_imm->(A)mini`;
       `(word_bignum_Mul n1 n2):num->num->(A)mini`;
       `(word_bignum_Mul n1):num->num->num->(A)mini`;
       `(word_bignum_Div n1 n2):num->num->num->(A)mini`;
       `(word_bignum_Div n1):num->num->num->num->(A)mini`] in
  let f tm = try dest_reg tm with Failure _ -> tm in
  (* (in the order that HOL4 has them in) *)
  let mk_set l = itlist insert l [] in
  let ds = mk_set
             (map rand (find_terms is_assign x) @
              itlist (fun t l -> dest_list (rand t) @ l)
                     (find_terms is_delete x) [] @
              filter (fun t -> not (is_var t)) (map f (rev (frees inp)))) in
  let add_dels vs tm =
    if vs = [] then tm
    else mk_Seq (mk_Delete (mk_list (vs,type_of (hd vs))),tm) in
  ret_tm := add_dels (subtract ds (map f (!ret_vars))) skip_tm;
  let cont_dels = subtract ds (map f (!cont_vars)) in
  cont_tm := add_dels cont_dels continue_tm;
  (mk_list (cont_dels,`:num`),get_prog tm);;

let rec to_deep def =
  (* produce deep embedding *)
  let f = repeat rator (lhs (concl (SPEC_ALL def))) in
  let tm = rand (concl (SPEC_ALL def)) in
  let inp = rand (rand (rator (concl (SPEC_ALL def)))) in
  let is_rec = can (find_term (aconv f)) tm in
  let rec loop () =
    try get_full_prog inp tm
    with Invalid_argument _ as e ->
      let str = dest_unable e in
      (ignore (to_deep (assoc (str ^ "_def") (!the_tailrec_defs)));
       loop ()) in
  let dels,deep = loop () in
  let rec_flag = if can (find_term is_Rec) deep then `T` else `F` in
  let deep = if is_rec then mk_Loop (rec_flag,dels,deep) else deep in
  (* store deep embedding *)
  let name = (fst (dest_const f)) ^ "_code" in
  (* the constant stands for the term this code has built, which
     is no recursion and no pattern: HOL Light's own *)
  let code_def = new_definition (mk_eq (mk_var (name,type_of deep),
                                        deep)) in
  let code_const = lhs (concl code_def) in
  code_defs := code_def :: (!code_defs);
  prev_trans := (f,code_const) :: (!prev_trans);
  code_def;;

let mc_cmp_code_def = to_deep mc_cmp_def;;
let mc_compare_code_def = to_deep mc_compare_def;;
let mc_idiv_code_def = to_deep mc_idiv_def;;
let mc_iadd_code_def = to_deep mc_iadd_def;;
let mc_imul_code_def = to_deep mc_imul_def;;
let mc_iop_code_def = to_deep mc_iop_def;;

(* an example that produces Rec *)

let mc_fac_init_code_def = to_deep mc_fac_init_def;;
let mc_fac_final_code_def = to_deep mc_fac_final_def;;
let mc_fac_code_def = to_deep mc_fac_def;;
let mc_use_fac_code_def = to_deep mc_use_fac_def;;

(* HOL4 word_bignumScript.sml:403-405: code that the source has in a comment *)

(* HOL4 word_bignumScript.sml:414-415: HOL4 computes this statement *)
let all_code_defs = prove
 (`mc_iop_code = word_bignum_If asm_Lower 3 (asm_Imm (n2w 2))
  (word_bignum_Seq mc_isub_flip_code (word_bignum_Seq (word_bignum_Assign 2
  (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 1 (word_Var 0))
  (word_bignum_Seq mc_iadd_code (word_bignum_Seq (word_bignum_Delete [21; 17;
  15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0])
  word_bignum_Skip))))) (word_bignum_If asm_Equal 3 (asm_Imm (n2w 4))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 0)) (word_bignum_Seq mc_imul_code
  (word_bignum_Seq (word_bignum_Delete [21; 17; 15; 14; 16; 19; 18; 20; 6;
  13; 4; 11; 8; 12; 9; 7; 2; 3; 1; 0]) word_bignum_Skip)))) (word_bignum_Seq
  (word_bignum_Assign 3 (word_Op asm_Sub [word_Var 3; word_Const (n2w 5)]))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 0)) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 1)) (word_bignum_Seq mc_idiv_code
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 11)) (word_bignum_Seq
  (word_bignum_Delete [21; 17; 15; 14; 16; 19; 18; 20; 6; 13; 4; 11; 8; 12;
  9; 7; 2; 3; 1; 0]) word_bignum_Skip))))))) /\ mc_isub_flip_code =
  word_bignum_If asm_Equal 3 (asm_Imm (n2w 0)) word_bignum_Skip
  (word_bignum_Seq (word_bignum_Assign 1 (word_Op asm_Xor [word_Var 1;
  word_Const (n2w 1)])) word_bignum_Skip) /\ mc_imul_code = word_bignum_Seq
  (word_bignum_Assign 10 (word_Const (n2w 0))) (word_bignum_If asm_Equal 1
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [13; 0; 3; 4; 11; 8;
  12; 9; 7; 2; 1]) word_bignum_Skip) (word_bignum_If asm_Equal 2 (asm_Imm
  (n2w 0)) (word_bignum_Seq (word_bignum_Delete [13; 0; 3; 4; 11; 8; 12; 9;
  7; 2; 1]) word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 0
  (word_Const (n2w 0))) (word_bignum_Seq (word_bignum_Assign 10 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Shift Lsr (word_Var 10)
  (word_Const (n2w 1)))) (word_bignum_Seq mc_mul_zero_code (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign
  10 (word_Op asm_And [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 2)) (word_bignum_Seq (word_bignum_Assign
  11 (word_Op asm_And [word_Var 11; word_Const (n2w 1)])) (word_bignum_Seq
  mc_imul1_code (word_bignum_Seq (word_bignum_Assign 7 (word_Var 1))
  (word_bignum_Seq (word_bignum_Assign 7 (word_Shift Lsr (word_Var 7)
  (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign 9 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 9 (word_Shift Lsr (word_Var 9)
  (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign 10 (word_Const
  (n2w 0))) (word_bignum_Seq (word_bignum_Assign 12 (word_Const (n2w 0)))
  (word_bignum_Seq mc_mul_code (word_bignum_Seq (word_bignum_Assign 8
  (word_Const (n2w 0))) (word_bignum_Seq mc_fix_code (word_bignum_Seq
  (word_bignum_Assign 10 (word_Shift Lsl (word_Var 10) (word_Const (n2w 1))))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Var 13])) (word_bignum_Seq (word_bignum_Delete [13; 0; 3; 4; 11; 8;
  12; 9; 7; 2; 1]) word_bignum_Skip))))))))))))))))))))))) /\ mc_mul_code =
  word_bignum_Loop F [1; 0; 2; 3; 4; 11; 8] (word_bignum_If asm_Equal 7
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add
  [word_Var 10; word_Var 9])) (word_bignum_Seq (word_bignum_Delete [1; 0; 2;
  3; 4; 11; 8; 12; 9; 7]) word_bignum_Skip)) (word_bignum_Seq
  (word_bignum_Assign 7 (word_Op asm_Sub [word_Var 7; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Load 8 12 word_bignum_In1) (word_bignum_Seq
  (word_bignum_Assign 12 (word_Op asm_Add [word_Var 12; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 11)) (word_bignum_Seq
  mc_mul_pass_code (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Var 9])) (word_bignum_Seq (word_bignum_Delete [1; 0; 2;
  3; 4; 11; 8]) word_bignum_Continue))))))))) /\ mc_mul_pass_code =
  word_bignum_Loop F [0; 2; 3; 4] (word_bignum_If asm_Equal 9 (asm_Reg 11)
  (word_bignum_Seq (word_bignum_Store 1 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [0; 2; 3; 4; 11; 8])
  word_bignum_Skip))) (word_bignum_Seq (word_bignum_Load 3 10
  word_bignum_Out) (word_bignum_Seq (word_bignum_Load 2 11 word_bignum_In2)
  (word_bignum_Seq (word_bignum_Assign 0 (word_Var 8)) (word_bignum_Seq
  mc_single_mul_add_code (word_bignum_Seq (word_bignum_Store 0 10)
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [0; 2; 3; 4])
  word_bignum_Continue)))))))))) /\ mc_imul1_code = word_bignum_If asm_Equal
  10 (asm_Reg 11) (word_bignum_Seq (word_bignum_Assign 13 (word_Const (n2w
  0))) word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 13 (word_Const
  (n2w 1))) word_bignum_Skip) /\ mc_iadd_code = word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign
  10 (word_Op asm_And [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 2)) (word_bignum_Seq (word_bignum_Assign
  11 (word_Op asm_And [word_Var 11; word_Const (n2w 1)])) (word_bignum_If
  asm_Equal 10 (asm_Reg 11) (word_bignum_Seq (word_bignum_Assign 1
  (word_Shift Lsr (word_Var 1) (word_Const (n2w 1)))) (word_bignum_Seq
  (word_bignum_Assign 2 (word_Shift Lsr (word_Var 2) (word_Const (n2w 1))))
  (word_bignum_Seq mc_iadd1_code (word_bignum_Seq (word_bignum_Assign 8
  (word_Const (n2w 0))) (word_bignum_Seq (word_bignum_Assign 9 (word_Var 8))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 8)) (word_bignum_Seq
  mc_add_code (word_bignum_Seq mc_iadd3_code (word_bignum_Seq
  (word_bignum_Assign 10 (word_Shift Lsl (word_Var 10) (word_Const (n2w 1))))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Var 11])) (word_bignum_Seq (word_bignum_Delete [12; 9; 11; 0; 8; 3; 2;
  1]) word_bignum_Skip))))))))))) (word_bignum_Seq (word_bignum_Assign 12
  (word_Var 10)) (word_bignum_Seq (word_bignum_Assign 10 (word_Var 1))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Shift Lsr (word_Var 10)
  (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign 11 (word_Var
  2)) (word_bignum_Seq (word_bignum_Assign 11 (word_Shift Lsr (word_Var 11)
  (word_Const (n2w 1)))) (word_bignum_Seq mc_compare_code (word_bignum_If
  asm_Equal 10 (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [12; 9;
  11; 0; 8; 3; 2; 1]) word_bignum_Skip) (word_bignum_Seq mc_iadd2_code
  (word_bignum_Seq (word_bignum_Assign 8 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 9 (word_Var 8)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Shift Lsr (word_Var 1) (word_Const (n2w 1)))) (word_bignum_Seq
  (word_bignum_Assign 2 (word_Shift Lsr (word_Var 2) (word_Const (n2w 1))))
  (word_bignum_Seq mc_sub_code (word_bignum_Seq mc_iadd3_code
  (word_bignum_Seq (word_bignum_Assign 10 (word_Shift Lsl (word_Var 10)
  (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign 10 (word_Op
  asm_Add [word_Var 10; word_Var 12])) (word_bignum_Seq (word_bignum_Delete
  [12; 9; 11; 0; 8; 3; 2; 1]) word_bignum_Skip))))))))))))))))))))))
  /\ mc_sub_code = word_bignum_Seq (word_bignum_Assign 2 (word_Op asm_Sub
  [word_Var 2; word_Var 1])) (word_bignum_Seq mc_sub_loop_code
  (word_bignum_Seq mc_fix_code (word_bignum_Seq (word_bignum_Delete [3])
  word_bignum_Skip))) /\ mc_sub_loop_code = word_bignum_Seq
  (word_bignum_Assign 1 (word_Op asm_Add [word_Var 1; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Op asm_Add [word_Var 2;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Assign 3 (word_Const
  (n2w 1))) (word_bignum_Seq (word_bignum_Assign 8 (word_Op asm_Sub [word_Var
  8; word_Const (n2w 0)])) (word_bignum_Seq mc_sub_loop1_code
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 9 (word_Const (n2w 0))) (word_bignum_Seq
  mc_sub_loop2_code (word_bignum_Seq (word_bignum_Delete [3])
  word_bignum_Skip)))))))) /\ mc_sub_loop2_code = word_bignum_Loop F []
  (word_bignum_If asm_Equal 1 (asm_Imm (n2w 1)) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Const (n2w 0))) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 1 (word_Op asm_Sub [word_Var 1;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 8 10
  word_bignum_In1) (word_bignum_Seq (word_bignum_Sub 8 3 8 (asm_Reg 9)
  (asm_Reg 3)) (word_bignum_Seq (word_bignum_Store 8 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  word_bignum_Continue)))))) /\ mc_sub_loop1_code = word_bignum_Loop F []
  (word_bignum_If asm_Equal 1 (asm_Imm (n2w 1)) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Const (n2w 0))) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 1 (word_Op asm_Sub [word_Var 1;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 8 10
  word_bignum_In1) (word_bignum_Seq (word_bignum_Load 9 10 word_bignum_In2)
  (word_bignum_Seq (word_bignum_Sub 8 3 8 (asm_Reg 9) (asm_Reg 3))
  (word_bignum_Seq (word_bignum_Store 8 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  word_bignum_Continue))))))) /\ mc_iadd2_code = word_bignum_Seq
  (word_bignum_Assign 0 (word_Const (n2w 0))) (word_bignum_If asm_Equal 10
  (asm_Imm (n2w 1)) (word_bignum_Seq word_bignum_Swap (word_bignum_Seq
  (word_bignum_Assign 12 (word_Op asm_Xor [word_Var 12; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Delete [8; 10]) word_bignum_Skip))))
  (word_bignum_Seq (word_bignum_Assign 8 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 2)) (word_bignum_Seq (word_bignum_Assign 2
  (word_Var 8)) (word_bignum_Seq (word_bignum_Delete [8; 10])
  word_bignum_Skip))))) /\ mc_iadd3_code = word_bignum_If asm_Equal 0
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [0])
  word_bignum_Skip) (word_bignum_Seq word_bignum_Swap (word_bignum_Seq
  (word_bignum_Delete [0]) word_bignum_Skip)) /\ mc_add_code =
  word_bignum_Seq (word_bignum_Assign 2 (word_Op asm_Sub [word_Var 2;
  word_Var 1])) (word_bignum_Seq mc_add_loop_code (word_bignum_Seq
  (word_bignum_Delete [3]) word_bignum_Skip)) /\ mc_add_loop_code =
  word_bignum_Seq (word_bignum_Assign 1 (word_Op asm_Add [word_Var 1;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Assign 2 (word_Op
  asm_Add [word_Var 2; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 3 (word_Const (n2w 0))) (word_bignum_Seq
  mc_add_loop1_code (word_bignum_Seq (word_bignum_Assign 1 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 9 (word_Const (n2w 0)))
  (word_bignum_Seq mc_add_loop2_code (word_bignum_If asm_Equal 3 (asm_Imm
  (n2w 0)) (word_bignum_Seq (word_bignum_Delete [3]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 8 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Store 8 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [3]) word_bignum_Skip)))))))))))
  /\ mc_add_loop2_code = word_bignum_Loop F [] (word_bignum_If asm_Equal 1
  (asm_Imm (n2w 1)) (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w
  0))) word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 1 (word_Op
  asm_Sub [word_Var 1; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Load 8 10 word_bignum_In1) (word_bignum_Seq (word_bignum_Add 8
  3 8 (asm_Reg 9) (asm_Reg 3)) (word_bignum_Seq (word_bignum_Store 8 10)
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Const (n2w 1)])) word_bignum_Continue)))))) /\ mc_add_loop1_code =
  word_bignum_Loop F [] (word_bignum_If asm_Equal 1 (asm_Imm (n2w 1))
  (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w 0)))
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 1 (word_Op asm_Sub
  [word_Var 1; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 8 10
  word_bignum_In1) (word_bignum_Seq (word_bignum_Load 9 10 word_bignum_In2)
  (word_bignum_Seq (word_bignum_Add 8 3 8 (asm_Reg 9) (asm_Reg 3))
  (word_bignum_Seq (word_bignum_Store 8 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  word_bignum_Continue))))))) /\ mc_iadd1_code = word_bignum_Seq
  (word_bignum_Assign 0 (word_Const (n2w 0))) (word_bignum_If asm_Lower 1
  (asm_Reg 2) (word_bignum_Seq word_bignum_Swap (word_bignum_Seq
  (word_bignum_Assign 0 (word_Const (n2w 1))) (word_bignum_Seq
  (word_bignum_Delete [8]) word_bignum_Skip))) (word_bignum_Seq
  (word_bignum_Assign 8 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 2)) (word_bignum_Seq (word_bignum_Assign 2 (word_Var 8))
  (word_bignum_Seq (word_bignum_Delete [8]) word_bignum_Skip)))))
  /\ mc_idiv_code = word_bignum_Seq (word_bignum_Assign 0 (word_Shift Lsr
  (word_Var 10) (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign 1
  (word_Shift Lsr (word_Var 11) (word_Const (n2w 1)))) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Xor [word_Var 10; word_Var 11]))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_And [word_Var 10;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Assign 20 (word_Var
  10)) (word_bignum_Seq (word_bignum_Assign 21 (word_Var 11))
  (word_bignum_Seq mc_div_code (word_bignum_Seq (word_bignum_Assign 11
  (word_Var 21)) (word_bignum_Seq mc_idiv0_code (word_bignum_Seq
  (word_bignum_Delete [21; 17; 15; 14; 16; 12; 19; 18; 7; 9; 8; 4; 2; 1; 20;
  6; 0; 10; 3]) word_bignum_Skip))))))))) /\ mc_idiv0_code = word_bignum_If
  asm_Equal 3 (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Assign 10
  (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 8 (word_Var 10))
  (word_bignum_Seq mc_fix_code (word_bignum_Seq (word_bignum_Assign 11
  (word_Var 10)) (word_bignum_Seq (word_bignum_Assign 2 (word_Var 20))
  (word_bignum_Seq (word_bignum_Assign 3 (word_Var 2)) (word_bignum_Seq
  mc_add1_call_code (word_bignum_If asm_Equal 11 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 11 (word_Shift Lsl
  (word_Var 11) (word_Const (n2w 1)))) (word_bignum_Seq (word_bignum_Assign
  11 (word_Op asm_Add [word_Var 11; word_Var 3])) (word_bignum_Seq
  (word_bignum_Delete [10; 9; 8; 4; 2; 1; 20; 6; 3; 0])
  word_bignum_Skip))))))))))) (word_bignum_Seq (word_bignum_Assign 2
  (word_Var 20)) (word_bignum_Seq (word_bignum_Assign 1 (word_Var 11))
  (word_bignum_Seq (word_bignum_Assign 1 (word_Shift Lsr (word_Var 1)
  (word_Const (n2w 1)))) (word_bignum_Seq mc_div_sub_call_code
  (word_bignum_Seq mc_idiv_mod_header_code (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 6)) (word_bignum_Seq (word_bignum_Delete
  [10; 9; 8; 4; 2; 1; 20; 6; 3; 0]) word_bignum_Skip)))))))
  /\ mc_idiv_mod_header_code = word_bignum_If asm_Equal 6 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [11]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 6 (word_Shift Lsl (word_Var 6)
  (word_Const (n2w 1)))) (word_bignum_If asm_Test 11 (asm_Imm (n2w 1))
  (word_bignum_Seq (word_bignum_Delete [11]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 6 (word_Op asm_Add [word_Var 6;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [11])
  word_bignum_Skip)))) /\ mc_div_sub_call_code = word_bignum_If asm_Equal 2
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [10; 3; 9; 8; 4; 2;
  1]) word_bignum_Skip) (word_bignum_If asm_Equal 6 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [10; 3; 9; 8; 4; 2; 1])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 8 (word_Var 6))
  (word_bignum_Seq (word_bignum_Assign 9 (word_Var 6)) (word_bignum_Seq
  (word_bignum_Assign 3 (word_Var 1)) (word_bignum_Seq mc_div_sub1_code
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 3)) (word_bignum_Seq
  mc_fix_code (word_bignum_Seq (word_bignum_Assign 6 (word_Var 10))
  (word_bignum_Seq (word_bignum_Delete [10; 3; 9; 8; 4; 2; 1])
  word_bignum_Skip))))))))) /\ mc_div_sub1_code = word_bignum_Seq
  mc_div_sub_aux_code (word_bignum_Seq (word_bignum_Delete [4])
  word_bignum_Skip) /\ mc_div_sub_aux_code = word_bignum_Seq
  (word_bignum_Assign 10 (word_Const (n2w 0))) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Op asm_Add [word_Var 1; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 4 (word_Const (n2w 1)))
  (word_bignum_Seq mc_div_sub_aux1_code word_bignum_Skip)))
  /\ mc_div_sub_aux1_code = word_bignum_Loop F [] (word_bignum_If asm_Equal 1
  (asm_Imm (n2w 1)) (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w
  0))) word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 1 (word_Op
  asm_Sub [word_Var 1; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Load 8 10 word_bignum_In2) (word_bignum_Seq (word_bignum_Load
  9 10 word_bignum_Out) (word_bignum_Seq (word_bignum_Sub 8 4 8 (asm_Reg 9)
  (asm_Reg 4)) (word_bignum_Seq (word_bignum_Store 8 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  word_bignum_Continue))))))) /\ mc_add1_call_code = word_bignum_If asm_Equal
  2 (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [0; 10; 6; 2])
  word_bignum_Skip) (word_bignum_If asm_Equal 6 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [0; 10; 6; 2]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 2 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 2 (word_Op asm_Xor [word_Var 2; word_Op asm_Sub
  [word_Const (n2w 0); word_Const (n2w 1)]])) (word_bignum_Seq mc_add1_code
  (word_bignum_Seq (word_bignum_Delete [0; 10; 6; 2]) word_bignum_Skip))))))
  /\ mc_add1_code = word_bignum_Loop F [0] (word_bignum_If asm_Equal 10
  (asm_Reg 11) (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Store 0 10) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [0; 10; 2]) word_bignum_Skip))))
  (word_bignum_Seq (word_bignum_Load 0 10 word_bignum_Out) (word_bignum_If
  asm_Equal 0 (asm_Reg 2) (word_bignum_Seq (word_bignum_Assign 0 (word_Const
  (n2w 0))) (word_bignum_Seq (word_bignum_Store 0 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [0]) word_bignum_Continue))))
  (word_bignum_Seq (word_bignum_Assign 0 (word_Op asm_Add [word_Var 0;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Store 0 10)
  (word_bignum_Seq (word_bignum_Delete [0; 10; 2]) word_bignum_Skip))))))
  /\ mc_div_code = word_bignum_If asm_Lower 0 (asm_Reg 1) (word_bignum_Seq
  mc_div0_code (word_bignum_Seq (word_bignum_Delete [17; 15; 14; 16; 4; 12;
  11; 10; 8; 19; 18; 9; 7; 2; 1]) word_bignum_Skip)) (word_bignum_If
  asm_Equal 1 (asm_Imm (n2w 1)) (word_bignum_Seq mc_div1_code
  (word_bignum_Seq (word_bignum_Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19;
  18; 9; 7; 2; 1]) word_bignum_Skip)) (word_bignum_Seq (word_bignum_Assign 18
  (word_Var 3)) (word_bignum_Seq (word_bignum_Assign 19 (word_Var 0))
  (word_bignum_Seq (word_bignum_Assign 7 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Assign 9 (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 10
  (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 1 10
  word_bignum_In2) (word_bignum_Seq (word_bignum_Assign 2 (word_Const (n2w
  1))) (word_bignum_Seq mc_calc_d_code (word_bignum_Seq mc_div3_code
  (word_bignum_Seq (word_bignum_Delete [17; 15; 14; 16; 4; 12; 11; 10; 8; 19;
  18; 9; 7; 2; 1]) word_bignum_Skip)))))))))))) /\ mc_div3_code =
  word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 8 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign
  11 (word_Var 1)) (word_bignum_Seq mc_mul_by_single_code (word_bignum_Seq
  (word_bignum_Assign 1 (word_Const (n2w 0))) (word_bignum_Seq
  (word_bignum_Store 1 10) (word_bignum_Seq (word_bignum_Assign 0 (word_Const
  (n2w 0))) (word_bignum_Seq (word_bignum_Assign 1 (word_Var 0))
  (word_bignum_Seq (word_bignum_Assign 3 (word_Var 0)) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 9
  (word_Var 7)) (word_bignum_Seq mc_top_two_code (word_bignum_Seq
  (word_bignum_Assign 7 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 11
  (word_Var 9)) (word_bignum_Seq (word_bignum_Assign 10 (word_Var 19))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10;
  word_Var 9])) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add
  [word_Var 10; word_Const (n2w 2)])) (word_bignum_Seq (word_bignum_Assign 14
  (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 15 (word_Var 1))
  (word_bignum_Seq (word_bignum_Assign 17 (word_Var 10)) (word_bignum_Seq
  mc_div_loop_code (word_bignum_Seq (word_bignum_Assign 8 (word_Var 17))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Var 9)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 9)) (word_bignum_Seq mc_div2_code
  (word_bignum_Seq (word_bignum_Delete [17; 15; 14; 16; 4; 12; 1; 11; 10; 8;
  19; 18; 9; 7; 2]) word_bignum_Skip))))))))))))))))))))))))))
  /\ mc_div2_code = word_bignum_Seq (word_bignum_Assign 9 (word_Var 7))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Const (n2w 0)))
  (word_bignum_Seq mc_simple_div1_code (word_bignum_Seq (word_bignum_Assign 9
  (word_Var 11)) (word_bignum_Seq (word_bignum_Assign 10 (word_Var 9))
  (word_bignum_Seq (word_bignum_Assign 7 (word_Var 8)) (word_bignum_Seq
  mc_fix_code (word_bignum_Seq (word_bignum_Assign 6 (word_Var 10))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 9)) (word_bignum_Seq
  (word_bignum_Assign 3 (word_Var 18)) (word_bignum_Seq (word_bignum_Assign 8
  (word_Var 7)) (word_bignum_If asm_Equal 3 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Const (n2w 0)))
  (word_bignum_Seq mc_copy_down_code (word_bignum_Seq (word_bignum_Assign 0
  (word_Var 7)) (word_bignum_Seq (word_bignum_Delete [2; 9; 18; 11; 10; 8;
  7]) word_bignum_Skip)))) (word_bignum_Seq (word_bignum_Assign 0 (word_Var
  9)) (word_bignum_Seq (word_bignum_Delete [2; 9; 18; 11; 10; 8; 7])
  word_bignum_Skip))))))))))))) /\ mc_copy_down_code = word_bignum_Loop F [0]
  (word_bignum_If asm_Equal 8 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [0; 11; 10; 8]) word_bignum_Skip) (word_bignum_Seq
  (word_bignum_Load 0 10 word_bignum_Out) (word_bignum_Seq
  (word_bignum_Assign 8 (word_Op asm_Sub [word_Var 8; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Store 0 11)
  (word_bignum_Seq (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [0])
  word_bignum_Continue))))))) /\ mc_fix_code = word_bignum_Loop F []
  (word_bignum_If asm_Equal 10 (asm_Imm (n2w 0)) word_bignum_Skip
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 8 10
  word_bignum_Out) (word_bignum_If asm_Equal 8 (asm_Imm (n2w 0))
  word_bignum_Continue (word_bignum_Seq (word_bignum_Assign 10 (word_Op
  asm_Add [word_Var 10; word_Const (n2w 1)])) word_bignum_Skip)))))
  /\ mc_simple_div1_code = word_bignum_Loop F [0] (word_bignum_If asm_Equal
  10 (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [0])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 0 10
  word_bignum_Out) (word_bignum_Seq mc_single_div_code (word_bignum_Seq
  (word_bignum_Store 0 10) (word_bignum_Seq (word_bignum_Delete [0])
  word_bignum_Continue)))))) /\ mc_div_loop_code = word_bignum_Loop F [16; 6;
  2; 3; 0; 4; 12; 8; 1] (word_bignum_If asm_Equal 10 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [16; 6; 2; 3; 0; 4; 12; 8; 1])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 6 (word_Var 14))
  (word_bignum_Seq (word_bignum_Assign 3 (word_Var 15)) (word_bignum_Seq
  (word_bignum_Assign 14 (word_Var 7)) (word_bignum_Seq (word_bignum_Assign
  15 (word_Var 9)) (word_bignum_Seq (word_bignum_Assign 16 (word_Var 10))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Var 9])) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 0 10
  word_bignum_Out) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 1 10
  word_bignum_Out) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 2 10
  word_bignum_Out) (word_bignum_Seq (word_bignum_Assign 11 (word_Var 0))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Assign 9 (word_Var 2)) (word_bignum_Seq (word_bignum_Assign 7
  (word_Var 3)) (word_bignum_Seq (word_bignum_Assign 8 (word_Var 6))
  (word_bignum_Seq mc_div_guess_code (word_bignum_Seq (word_bignum_Assign 0
  (word_Var 6)) (word_bignum_Seq (word_bignum_Assign 6 (word_Var 14))
  (word_bignum_Seq (word_bignum_Assign 9 (word_Var 15)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 16)) (word_bignum_Seq (word_bignum_Assign
  10 (word_Op asm_Sub [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 15 (word_Var 7)) (word_bignum_Seq (word_bignum_Assign
  14 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 7 (word_Var 0))
  (word_bignum_Seq mc_div_adjust_code (word_bignum_Seq (word_bignum_Assign 10
  (word_Op asm_Sub [word_Var 10; word_Var 9])) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 8 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Assign 8 (word_Const (n2w 1))) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign
  12 (word_Var 1)) (word_bignum_Seq mc_div_sub_loop_code (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Store 7 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10; word_Var 9]))
  (word_bignum_Seq (word_bignum_Assign 7 (word_Var 6)) (word_bignum_Seq
  (word_bignum_Delete [16; 6; 2; 3; 0; 4; 12; 8; 1])
  word_bignum_Continue)))))))))))))))))))))))))))))))))))))))))
  /\ mc_div_sub_loop_code = word_bignum_Loop F [2; 3; 0; 4] (word_bignum_If
  asm_Equal 9 (asm_Reg 11) (word_bignum_Seq (word_bignum_Assign 0 (word_Var
  12)) (word_bignum_Seq (word_bignum_Load 3 10 word_bignum_Out)
  (word_bignum_Seq mc_div_sub_code (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 3)) (word_bignum_Seq (word_bignum_Store 1 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [2; 3; 0; 4; 12; 8; 1])
  word_bignum_Skip))))))) (word_bignum_Seq (word_bignum_Assign 0 (word_Var
  6)) (word_bignum_Seq (word_bignum_Load 2 11 word_bignum_In2)
  (word_bignum_Seq mc_single_mul_code (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 12)) (word_bignum_Seq (word_bignum_Assign 12 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Var 0)) (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 7)) (word_bignum_Seq mc_single_mul_code
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 12)) (word_bignum_Seq
  (word_bignum_Assign 12 (word_Var 2)) (word_bignum_Seq (word_bignum_Load 3
  10 word_bignum_Out) (word_bignum_Seq mc_div_sub_code (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 3)) (word_bignum_Seq (word_bignum_Store 1 10) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 11
  (word_Op asm_Add [word_Var 11; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [2; 3; 0; 4])
  word_bignum_Continue)))))))))))))))))))) /\ mc_div_sub_code =
  word_bignum_Seq (word_bignum_Sub 3 8 3 (asm_Reg 0) (asm_Reg 8))
  word_bignum_Skip /\ mc_div_adjust_code = word_bignum_Seq
  (word_bignum_Assign 1 (word_Const (n2w 0))) (word_bignum_Seq
  (word_bignum_Assign 8 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 11
  (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 12 (word_Var 1))
  (word_bignum_Seq mc_adjust_aux_code (word_bignum_If asm_Equal 7 (asm_Imm
  (n2w 0)) (word_bignum_Seq (word_bignum_Delete [8; 2; 3; 0; 4; 12; 1])
  word_bignum_Skip) (word_bignum_If asm_Equal 8 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [8; 2; 3; 0; 4; 12; 1])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 7 (word_Op asm_Sub
  [word_Var 7; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [8;
  2; 3; 0; 4; 12; 1]) word_bignum_Skip)))))))) /\ mc_adjust_aux_code =
  word_bignum_Loop F [2; 3; 0; 4] (word_bignum_If asm_Equal 9 (asm_Reg 11)
  (word_bignum_Seq (word_bignum_Assign 0 (word_Var 12)) (word_bignum_Seq
  (word_bignum_Load 3 10 word_bignum_Out) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq mc_adj_cmp_code (word_bignum_Seq (word_bignum_Delete [2;
  3; 0; 4; 12; 1]) word_bignum_Skip))))) (word_bignum_Seq (word_bignum_Assign
  0 (word_Var 6)) (word_bignum_Seq (word_bignum_Load 2 11 word_bignum_In2)
  (word_bignum_Seq mc_single_mul_code (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 12)) (word_bignum_Seq (word_bignum_Assign 12 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Var 0)) (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 7)) (word_bignum_Seq mc_single_mul_code
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 12)) (word_bignum_Seq
  (word_bignum_Assign 12 (word_Var 2)) (word_bignum_Seq (word_bignum_Load 3
  10 word_bignum_Out) (word_bignum_Seq mc_adj_cmp_code (word_bignum_Seq
  (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Add [word_Var 10;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [2; 3; 0; 4])
  word_bignum_Continue)))))))))))))))) /\ mc_adj_cmp_code = word_bignum_If
  asm_Equal 0 (asm_Reg 3) word_bignum_Skip (word_bignum_Seq
  (word_bignum_Assign 8 (word_Const (n2w 1))) (word_bignum_If asm_Lower 3
  (asm_Reg 0) word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 8
  (word_Const (n2w 0))) word_bignum_Skip))) /\ mc_div_guess_code =
  word_bignum_Seq (word_bignum_Assign 0 (word_Var 10)) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 2
  (word_Var 11)) (word_bignum_Seq mc_div_r1_code (word_bignum_Seq
  (word_bignum_Assign 6 (word_Var 0)) (word_bignum_Seq mc_div_test_code
  (word_bignum_Seq (word_bignum_Delete [0; 3; 2; 1; 12; 4])
  word_bignum_Skip)))))) /\ mc_div_test_code = word_bignum_Loop F [0; 3; 2;
  1; 12; 4] (word_bignum_Seq mc_cmp_mul2_code (word_bignum_If asm_Equal 0
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [0; 3; 2; 1; 12; 4])
  word_bignum_Skip) (word_bignum_Seq mc_sub1_code (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 6)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Const (n2w 0))) (word_bignum_Seq (word_bignum_Assign 2 (word_Var 8))
  (word_bignum_Seq (word_bignum_Assign 3 (word_Var 1)) (word_bignum_Seq
  mc_single_mul_add_code (word_bignum_Seq (word_bignum_Assign 2 (word_Op
  asm_Add [word_Var 2; word_Const (n2w 1)])) (word_bignum_Seq mc_cmp2_code
  (word_bignum_If asm_Equal 1 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [0; 3; 2; 1; 12; 4]) word_bignum_Skip) (word_bignum_Seq
  (word_bignum_Delete [0; 3; 2; 1; 12; 4]) word_bignum_Continue))))))))))))
  /\ mc_cmp2_code = word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w
  1))) (word_bignum_If asm_Equal 2 (asm_Reg 11) (word_bignum_If asm_Equal 0
  (asm_Reg 10) (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w 0)))
  word_bignum_Skip) (word_bignum_If asm_Lower 10 (asm_Reg 0) word_bignum_Skip
  (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w 0)))
  word_bignum_Skip))) (word_bignum_If asm_Lower 11 (asm_Reg 2)
  word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 1 (word_Const (n2w
  0))) word_bignum_Skip))) /\ mc_sub1_code = word_bignum_If asm_Equal 6
  (asm_Imm (n2w 0)) word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 6
  (word_Op asm_Sub [word_Var 6; word_Const (n2w 1)])) word_bignum_Skip)
  /\ mc_cmp_mul2_code = word_bignum_Seq mc_mul_by_single2_code
  (word_bignum_Seq mc_cmp3_code (word_bignum_Seq (word_bignum_Delete [3; 2;
  1; 12; 4]) word_bignum_Skip)) /\ mc_cmp3_code = word_bignum_Seq
  (word_bignum_Assign 0 (word_Const (n2w 1))) (word_bignum_If asm_Equal 3
  (asm_Reg 11) (word_bignum_If asm_Equal 2 (asm_Reg 10) (word_bignum_If
  asm_Equal 1 (asm_Reg 9) (word_bignum_Seq (word_bignum_Assign 0 (word_Const
  (n2w 0))) word_bignum_Skip) (word_bignum_If asm_Lower 9 (asm_Reg 1)
  word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w
  0))) word_bignum_Skip))) (word_bignum_If asm_Lower 10 (asm_Reg 2)
  word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w
  0))) word_bignum_Skip))) (word_bignum_If asm_Lower 11 (asm_Reg 3)
  word_bignum_Skip (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w
  0))) word_bignum_Skip))) /\ mc_mul_by_single2_code = word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 6)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Const (n2w 0))) (word_bignum_Seq (word_bignum_Assign 2 (word_Var 7))
  (word_bignum_Seq mc_single_mul_code (word_bignum_Seq (word_bignum_Assign 12
  (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 0 (word_Var 6))
  (word_bignum_Seq (word_bignum_Assign 1 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 2 (word_Var 8)) (word_bignum_Seq mc_single_mul_code
  (word_bignum_Seq (word_bignum_Assign 3 (word_Var 2)) (word_bignum_Seq
  (word_bignum_Assign 2 (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 1
  (word_Var 12)) (word_bignum_Seq (word_bignum_Delete [12; 0; 4])
  word_bignum_Skip)))))))))))) /\ mc_div_r1_code = word_bignum_If asm_Lower 2
  (asm_Reg 1) (word_bignum_Seq (word_bignum_Div 0 2 2 0 1) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Assign 0 (word_Op asm_Xor [word_Var 0;
  word_Op asm_Sub [word_Const (n2w 0); word_Const (n2w 1)]]))
  word_bignum_Skip)) /\ mc_top_two_code = word_bignum_Loop F [2; 4]
  (word_bignum_If asm_Equal 9 (asm_Reg 11) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 3)) (word_bignum_Seq (word_bignum_Delete
  [2; 4; 3]) word_bignum_Skip)) (word_bignum_Seq (word_bignum_Assign 3
  (word_Var 0)) (word_bignum_Seq (word_bignum_Load 2 11 word_bignum_In2)
  (word_bignum_Seq (word_bignum_Assign 0 (word_Var 8)) (word_bignum_Seq
  mc_single_mul_code (word_bignum_Seq (word_bignum_Assign 1 (word_Var 2))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Delete [2; 4])
  word_bignum_Continue)))))))) /\ mc_single_mul_code = word_bignum_Seq
  (word_bignum_Mul 0 2 0 2) (word_bignum_Seq (word_bignum_Add 0 4 0 (asm_Reg
  1) (asm_Imm (n2w 0))) (word_bignum_Seq (word_bignum_Add 2 4 2 (asm_Imm (n2w
  0)) (asm_Reg 4)) (word_bignum_Seq (word_bignum_Delete [4])
  word_bignum_Skip))) /\ mc_mul_by_single_code = word_bignum_Loop F [3; 0; 2;
  4] (word_bignum_If asm_Equal 9 (asm_Reg 11) (word_bignum_Seq
  (word_bignum_Store 1 10) (word_bignum_Seq (word_bignum_Assign 10 (word_Op
  asm_Add [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Delete [3; 0; 2; 4; 11]) word_bignum_Skip))) (word_bignum_Seq
  (word_bignum_Load 2 11 word_bignum_In1) (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 3
  (word_Const (n2w 0))) (word_bignum_Seq mc_single_mul_add_code
  (word_bignum_Seq (word_bignum_Store 0 10) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Var 2)) (word_bignum_Seq (word_bignum_Assign 10
  (word_Op asm_Add [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq
  (word_bignum_Assign 11 (word_Op asm_Add [word_Var 11; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Delete [3; 0; 2; 4])
  word_bignum_Continue)))))))))) /\ mc_single_mul_add_code = word_bignum_Seq
  (word_bignum_Mul 0 2 0 2) (word_bignum_Seq (word_bignum_Add 0 4 0 (asm_Reg
  1) (asm_Imm (n2w 0))) (word_bignum_Seq (word_bignum_Add 2 4 2 (asm_Imm (n2w
  0)) (asm_Reg 4)) (word_bignum_Seq (word_bignum_Add 0 4 0 (asm_Reg 3)
  (asm_Imm (n2w 0))) (word_bignum_Seq (word_bignum_Add 2 4 2 (asm_Imm (n2w
  0)) (asm_Reg 4)) (word_bignum_Seq (word_bignum_Delete [4])
  word_bignum_Skip))))) /\ mc_calc_d_code = word_bignum_Loop F []
  (word_bignum_If asm_Less 1 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [1]) word_bignum_Skip) (word_bignum_Seq
  (word_bignum_Assign 1 (word_Op asm_Add [word_Var 1; word_Var 1]))
  (word_bignum_Seq (word_bignum_Assign 2 (word_Op asm_Add [word_Var 2;
  word_Var 2])) word_bignum_Continue))) /\ mc_div1_code = word_bignum_Seq
  (word_bignum_Assign 14 (word_Var 3)) (word_bignum_Seq (word_bignum_Assign 2
  (word_Const (n2w 0))) (word_bignum_Seq (word_bignum_Assign 10 (word_Var 2))
  (word_bignum_Seq (word_bignum_Load 9 10 word_bignum_In2) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 0)) (word_bignum_Seq (word_bignum_Assign 8
  (word_Var 0)) (word_bignum_Seq mc_simple_div_code (word_bignum_Seq
  (word_bignum_Assign 6 (word_Const (n2w 0))) (word_bignum_Seq
  (word_bignum_Assign 0 (word_Var 8)) (word_bignum_Seq (word_bignum_Assign 3
  (word_Var 14)) (word_bignum_If asm_Equal 3 (asm_Imm (n2w 0))
  (word_bignum_If asm_Equal 2 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [8; 9; 10; 2; 14; 1]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 6 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Delete [8; 9; 10; 2; 14; 1])
  word_bignum_Skip))) (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w
  1))) (word_bignum_Seq (word_bignum_Assign 10 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Store 2 10) (word_bignum_If asm_Equal 2
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [8; 9; 10; 2; 14;
  1]) word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 6 (word_Const
  (n2w 1))) (word_bignum_Seq (word_bignum_Delete [8; 9; 10; 2; 14; 1])
  word_bignum_Skip)))))))))))))))) /\ mc_simple_div_code = word_bignum_Loop F
  [0] (word_bignum_If asm_Equal 10 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [0]) word_bignum_Skip) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Load 0 10 word_bignum_In1) (word_bignum_Seq
  mc_single_div_code (word_bignum_Seq (word_bignum_Store 0 10)
  (word_bignum_Seq (word_bignum_Delete [0]) word_bignum_Continue))))))
  /\ mc_single_div_code = word_bignum_Seq (word_bignum_Div 0 2 2 0 9)
  word_bignum_Skip /\ mc_div0_code = word_bignum_Seq (word_bignum_Assign 6
  (word_Var 0)) (word_bignum_If asm_Equal 3 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Assign 0 (word_Const (n2w 0)))
  (word_bignum_Seq (word_bignum_Delete [11; 10; 1]) word_bignum_Skip))
  (word_bignum_Seq (word_bignum_Assign 11 (word_Var 0)) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 1)) (word_bignum_Seq (word_bignum_Assign 0
  (word_Const (n2w 0))) (word_bignum_Seq mc_mul_zero_code (word_bignum_Seq
  (word_bignum_Assign 10 (word_Var 11)) (word_bignum_Seq mc_copy_over_code
  (word_bignum_Seq (word_bignum_Assign 0 (word_Var 1)) (word_bignum_Seq
  (word_bignum_Delete [11; 10; 1]) word_bignum_Skip)))))))))
  /\ mc_copy_over_code = word_bignum_Loop F [0] (word_bignum_If asm_Equal 10
  (asm_Imm (n2w 0)) (word_bignum_Seq (word_bignum_Delete [0; 10])
  word_bignum_Skip) (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub
  [word_Var 10; word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Load 0 10
  word_bignum_In1) (word_bignum_Seq (word_bignum_Store 0 10) (word_bignum_Seq
  (word_bignum_Delete [0]) word_bignum_Continue))))) /\ mc_mul_zero_code =
  word_bignum_Loop F [] (word_bignum_If asm_Equal 10 (asm_Imm (n2w 0))
  (word_bignum_Seq (word_bignum_Delete [0]) word_bignum_Skip)
  (word_bignum_Seq (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10;
  word_Const (n2w 1)])) (word_bignum_Seq (word_bignum_Store 0 10)
  word_bignum_Continue))) /\ mc_compare_code = word_bignum_If asm_Lower 10
  (asm_Reg 11) (word_bignum_Seq (word_bignum_Assign 10 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Delete [9; 8; 11]) word_bignum_Skip))
  (word_bignum_If asm_Lower 11 (asm_Reg 10) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Const (n2w 2))) (word_bignum_Seq
  (word_bignum_Delete [9; 8; 11]) word_bignum_Skip)) (word_bignum_Seq
  mc_cmp_code (word_bignum_Seq (word_bignum_Delete [9; 8; 11])
  word_bignum_Skip))) /\ mc_cmp_code = word_bignum_Loop F [9; 8]
  (word_bignum_If asm_Equal 10 (asm_Imm (n2w 0)) (word_bignum_Seq
  (word_bignum_Delete [9; 8]) word_bignum_Skip) (word_bignum_Seq
  (word_bignum_Assign 10 (word_Op asm_Sub [word_Var 10; word_Const (n2w 1)]))
  (word_bignum_Seq (word_bignum_Load 8 10 word_bignum_In1) (word_bignum_Seq
  (word_bignum_Load 9 10 word_bignum_In2) (word_bignum_If asm_Equal 8
  (asm_Reg 9) (word_bignum_Seq (word_bignum_Delete [9; 8])
  word_bignum_Continue) (word_bignum_If asm_Lower 8 (asm_Reg 9)
  (word_bignum_Seq (word_bignum_Assign 10 (word_Const (n2w 1)))
  (word_bignum_Seq (word_bignum_Delete [9; 8]) word_bignum_Skip))
  (word_bignum_Seq (word_bignum_Assign 10 (word_Const (n2w 2)))
  (word_bignum_Seq (word_bignum_Delete [9; 8]) word_bignum_Skip))))))))`,
  CHEAT_TAC);;

(* compiler into wordLang *)

let has_compiled_def = new_definition
  `has_compiled code (n,code_list') =
     match ALOOKUP code_list' code with NONE -> INR (n:num)
     | SOME (index,word_code) -> INL (index:num)`;;

let code_acc_next_def = new_definition
  `code_acc_next (n,code_list') = (n + 1,code_list')`;;

let install_def = new_definition
  `install c (n,code_list') = (n,CONS c code_list')`;;

make_size "word_exp";;
(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let word_bignum_compile_exp_def,word_bignum_compile_exp_ind = define_wf
  `MEASURE (\x0. word_exp_size (\x. 0) x0)`
  `word_bignum_compile_exp x1 =
   match x1 with
     word_Op b [x1; x2] -> word_Op b [word_bignum_compile_exp x1;
       word_bignum_compile_exp x2]
   | word_Var n -> word_Lookup (Temp (n2w n))
   | word_Const w -> word_Const w
   | word_Shift sh x y -> word_Shift sh (word_bignum_compile_exp x)
     (word_bignum_compile_exp y)
   | _ -> word_Const (n2w 0)`;;

let TempIn1_def = new_definition
  `TempIn1 = Temp (n2w 31)`;;
let TempIn2_def = new_definition
  `TempIn2 = Temp (n2w 30)`;;
let TempOut_def = new_definition
  `TempOut = Temp (n2w 29)`;;

let SeqTemp_def = new_definition
  `SeqTemp i r p = word_Seq (word_Assign i (word_Lookup (Temp (n2w r)))) p`;;

let SeqTempImm_def = define_cases
  `(SeqTempImm i (asm_Reg r) p = SeqTemp i r p) /\
   (SeqTempImm i (asm_Imm w) p = word_Seq (word_Assign i (word_Const w)) p)`;;

let SeqTempImmNot_def = define_cases
  `(SeqTempImmNot i (asm_Reg r) p =
      SeqTemp i r (word_Seq (word_Assign i (word_Op asm_Xor [word_Var
          i; word_Const (word_not (n2w 0))])) p)) /\
   (SeqTempImmNot i (asm_Imm w) p = word_Seq (word_Assign i (word_Const
    (word_not w))) p)`;;

let SeqIndex_def = new_definition
  `SeqIndex i r arr p =
     let t = (match arr with word_bignum_Out -> TempOut | word_bignum_In2 ->
       TempIn2 | word_bignum_In1 -> TempIn1) in
       word_Seq (word_Assign i (word_Op asm_Add [word_Lookup t;
            (\sh e n. word_Shift sh e (word_Const (n2w n))) Lsl
              (word_Lookup (Temp (n2w r))) (backend_common_word_shift
              (:'a))])) p:'a word_prog`;;

let div_location_def = new_definition
  `div_location = 23`;;

let DivCode_def = new_definition
  `DivCode l1 l2 n1 n2 n3 n4 n5 =
     word_MustTerminate
       (word_Seq (word_Call (SOME ([n1],(LS one,LN),word_Skip,l1,l2)) (SOME
         div_location) [n3; n4; n5] NONE)
            (word_Assign n2 (word_Lookup (Temp (n2w 28)))))`;;

let LoadRegs_def,LoadRegs_ind = define_rec
  `(LoadRegs [] (p:'a word_prog) = (p:'a word_prog)) /\
   (LoadRegs (CONS n ns) (p:'a word_prog) = ((word_Seq (word_Get (n + 2)
    (Temp (n2w n))) (LoadRegs ns p)):'a word_prog))`;;

let SaveRegs_def,SaveRegs_ind = define_rec
  `(SaveRegs [] = (word_Skip:'a word_prog)) /\
   (SaveRegs (CONS n ns) = ((word_Seq (word_Set (Temp (n2w n)) (word_Var
    (n + 2))) (SaveRegs ns)):'a word_prog))`;;

let word_bignum_compile_def,word_bignum_compile_ind = define_shaped_rec
  "match"
  `word_bignum_compile n l i cs x5 =
     match x5 with
       word_bignum_Skip -> (word_Skip,l,i,cs)
     | word_bignum_Continue -> (word_Call NONE (SOME n) [0] NONE,l,i,cs)
     | word_bignum_Rec save_regs names ->
        (LoadRegs save_regs
          (word_Call (SOME ([1],(LS one,list_insert (MAP (\n. n + 2)
            save_regs) LN),
             SaveRegs save_regs,n,l)) (SOME n) [] NONE),l + 1,i,cs)
     | word_bignum_Loop rec_calls vs body ->
        (match has_compiled body cs with INL existing_index ->
            (word_Call (SOME ([i],(LS one,LN),word_Skip,n,l)) (SOME
              existing_index) [] NONE,l + 1,i + 1,cs)
        | INR new_index ->
            let (new_code,a,b,cs) = word_bignum_compile new_index 2 1
              (code_acc_next cs) body in
              (word_Call (SOME ([i],(LS one,LN),word_Skip,n,l)) (SOME
                new_index) [] NONE,l + 1,i + 1,
               install (body,new_index,new_code) cs))
     | word_bignum_LoopBody b -> word_bignum_compile n l i cs b
     | word_bignum_Seq p1 p2 ->
        let (p1,l,i,cs) = word_bignum_compile n l i cs p1 in
        let (p2,l,i,cs) = word_bignum_compile n l i cs p2 in
          (word_Seq p1 p2,l,i,cs)
     | word_bignum_If t r ri p1 p2 ->
        (let (p1,l,i,cs) = word_bignum_compile n l i cs p1 in
        let (p2,l,i,cs) = word_bignum_compile n l i cs p2 in
          match ri with asm_Reg r2 -> (SeqTemp i r (SeqTemp (i + 1) r2
            (word_If t i (asm_Reg (i + 1)) p1 p2)),
                       l,i + 2,cs)
          | asm_Imm im -> (SeqTemp i r (word_If t i ri p1 p2),l,i + 1,cs))
     | word_bignum_Assign j e ->
        (word_Seq (word_Assign i (word_bignum_compile_exp e)) (word_Set
          (Temp (n2w j)) (word_Var i)),l,i + 1,cs)
     | word_bignum_Delete _ -> ((word_Skip:'a word_prog),l,i,cs)
     | word_bignum_Swap ->
        (word_Seq (word_Assign i (word_Lookup (TempIn1)))
        (word_Seq (word_Set (TempIn1) (word_Lookup (TempIn2)))
             (word_Set (TempIn2) (word_Var i))),l,i + 1,cs)
     | word_bignum_Store r1 r2 ->
        (SeqTemp i r1
        (SeqIndex (i + 1) r2 word_bignum_Out
           (word_Store (word_Var (i + 1)) i)),l,i + 2,cs)
     | word_bignum_Load r1 r2 arr ->
        (SeqIndex i r2 arr
        (word_Seq (word_Assign (i + 1) (word_Load (word_Var i)))
             (word_Set (Temp (n2w r1)) (word_Var (i + 1)))),l,i + 2,cs)
     | word_bignum_Add r0 r1 r2 r3 r4 ->
        (SeqTempImm (i + 4) r4 (SeqTempImm (i + 3) r3 (SeqTemp (i + 2) r2
        (word_Seq (word_Inst (asm_Arith (asm_AddCarry (i + 1) (i + 2) (i +
          3) (i + 4))))
        (word_Seq (word_Set (Temp (n2w r0)) (word_Var (i + 1)))
             (word_Set (Temp (n2w r1)) (word_Var (i + 4))))))),l,i + 5,cs)
     | word_bignum_Sub r0 r1 r2 r3 r4 ->
        (SeqTempImm (i + 4) r4 (SeqTempImmNot (i + 3) r3 (SeqTemp (i + 2) r2
        (word_Seq (word_Inst (asm_Arith (asm_AddCarry (i + 1) (i + 2) (i +
          3) (i + 4))))
        (word_Seq (word_Set (Temp (n2w r0)) (word_Var (i + 1)))
             (word_Set (Temp (n2w r1)) (word_Var (i + 4))))))),l,i + 5,cs)
     | word_bignum_Mul r0 r1 r2 r3 ->
        (SeqTemp (i + 3) r3 (SeqTemp (i + 2) r2
        (word_Seq (word_Inst (asm_Arith (asm_LongMul (i + 0) (i + 1) (i + 2)
          (i + 3))))
        (word_Seq (word_Set (Temp (n2w r1)) (word_Var (i + 0)))
             (word_Set (Temp (n2w r0)) (word_Var (i + 1)))))),l,i + 4,cs)
     | word_bignum_Div r0 r1 r2 r3 r4 ->
        (SeqTemp (i + 4) r4 (SeqTemp (i + 3) r3 (SeqTemp (i + 2) r2
        (word_Seq (DivCode n l (i + 0) (i + 1) (i + 2) (i + 3) (i + 4))
        (word_Seq (word_Set (Temp (n2w r0)) (word_Var (i + 0)))
             (word_Set (Temp (n2w r1)) (word_Var (i + 1))))))),l + 1,i +
               5,cs)
     | _ -> (word_Skip,l,i,cs)`;;

(* HOL4 word_bignumScript.sml:568: ML code, not ported *)

let generated_bignum_stubs_def = new_definition
  `generated_bignum_stubs n =
     let (x1,_,_,(_,cs)) = word_bignum_compile n 2 1 (n + 1,[])
       mc_iop_code in CONS (n,1,word_Seq x1 (word_Return 0 [0])) (MAP
       (\(x,y,z). (y,1,word_Seq z (word_Return 0 [0]))) cs)`;;

let generated_bignum_stubs_eq =
  SIMP_RULE [GSYM ADD_ASSOC] (CAKE_EVAL [generated_bignum_stubs_def;
  clos_to_bvl_compile_def; compile_common_def; num_stubs_def; toAList_def;
  init_code_def; init_globals_def; force_thunk_code_def;
  clos_to_bvl_compile_prog_def; make_name_alist_def;
  partial_app_label_table_loc_def; tuple_tag_def; mk_label_def;
  partial_app_fn_location_def; the_def; balanced_map_fromList_def;
  generate_generic_app_def; generate_partial_app_closure_fn_def;
  mk_const_def; jump_def; mk_cl_call_def; mk_tick_def; closure_tag_def;
  partial_app_tag_def; mk_el_def; partial_app_fn_location_code_def;
  generic_app_fn_location_def; empty_def; install_def]
  `generated_bignum_stubs n`);;

(* and the interface *)
let _ = unhide_overloads ();;
