(* ======================================================== *)
(*  lexer_fun: ported from HOL4's
    semantics/lexer_funScript.sml
    A definition theory, with 25 definitions, 1 datatype and 14
    theorems.  Needed by 8 files of the port.  *)
(* ======================================================== *)

(*
  A functional specification of lexing from strings to token lists.
*)

needs "basis/pure/mlstring.ml";;
needs "lib/ASCIInumbers.ml";;
needs "lib/location.ml";;
needs "lib/sum.ml";;
needs "semantics/tokens.ml";;

(* the theory of this file, and the ones its statements read *)
let _ = cake_theory "lexer_fun"
  ["tokens"];;
(* HOL4 ancestors outside the port: string list *)

(* This script defines the functional spec for the assembly
   implementation of the lexer. This lexer specification consists of
   two phases. The first phase reads a string and returns a list of
   symbols. The second phase converts the symbol list into a list of
   tokens. The implementation merges these two phases. *)

(* intermediate symbols *)

let lexer_fun_symbol_INDUCT,lexer_fun_symbol_RECURSION = define_datatype
  "lexer_fun_symbol =
     lexer_fun_StringS string
   | lexer_fun_CharS char
   | lexer_fun_NumberS int
   | lexer_fun_WordS num
   | lexer_fun_LongS (string list) string
     // [\"Foo\";\"Bar\"] \"<\" is Foo.Bar.<
   | lexer_fun_FFIS string
   | lexer_fun_OtherS string
   | lexer_fun_ErrorS";;

(* helper functions *)
let mkCharS_def = new_definition
  `mkCharS x1 =
     match x1 with
       lexer_fun_StringS s -> if LENGTH s = 1 then lexer_fun_CharS (HD s)
                            else lexer_fun_ErrorS
     | _ -> lexer_fun_ErrorS`;;

let read_while_def,read_while_ind = define_shaped_rec
  "match"
  `lexer_fun_read_while P x2 s =
     match x2 with
       "" -> (IMPLODE (REVERSE s),"")
     | CONS c cs ->
        if P c then lexer_fun_read_while P cs (CONS c s)
               else (IMPLODE (REVERSE s),CONS c cs)`;;

let read_while_thm = prove
 (`!cs s cs' s'.
       (lexer_fun_read_while P cs s = (s',cs')) ==> LENGTH cs' <= LENGTH
         cs`,
  CHEAT_TAC);;

let is_single_char_symbol_def = new_definition
  `is_single_char_symbol c = MEM c "()[]{},;"`;;

let isSymbol_def = new_definition
  `lexer_fun_isSymbol c = MEM c (CONS (CHR 96)
                // backquote
                "!%&$#+-/:<=>?@\\~^|*")`;;

let next_loc_def = new_definition
  `lexer_fun_next_loc n x =
   match x with
     POSN r c -> POSN r (c + n)
   | x -> x`;;

let next_line_def = new_definition
  `lexer_fun_next_line x =
   match x with
     POSN r c -> POSN (r + 1) 0
   | x -> x`;;

let read_char_as_3digits_def = new_definition
  `read_char_as_3digits str =
   let ds = TAKE 3 str in let
       rest = DROP 3 str in
     if LENGTH ds < 3 then NONE
     else match FOLDL (\A d. match A with
                           NONE -> NONE
                         | SOME A0 -> if isDigit d then
                              SOME (10 * A0 + (ORD d - 48))
                              else NONE)
                  (SOME 0) ds with
         NONE -> NONE
       | SOME ci ->
           if ci < 256 then SOME (CHR ci,rest)
           else NONE`;;

let read_char_as_3digits_reduces = prove
 (`!str0 c str.
     read_char_as_3digits str0 = SOME (c,str) ==>
     LENGTH str0 = LENGTH str + 3`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE (LENGTH o FST)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 lexer_funScript.sml:122-126: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let lexer_fun_read_string_def,lexer_fun_read_string_ind = define_guess_cheat
  `lexer_fun_read_string str s (loc:locn) =
     if str = "" then (lexer_fun_ErrorS,loc,"") else if HD str = (CHR 34)
       then (lexer_fun_StringS s,loc,TL str) else if HD str = (CHR 10) then
       (lexer_fun_ErrorS,lexer_fun_next_line loc,TL str) else if ~(HD str =
       (CHR 92)) then
       lexer_fun_read_string (TL str) (APPEND s [HD str])
         (lexer_fun_next_loc 1 loc)
     else match TL str with CONS (CHR 92) cs -> lexer_fun_read_string cs
       (APPEND s "\\") (lexer_fun_next_loc 2 loc)
       | CONS (CHR 34) cs -> lexer_fun_read_string cs (APPEND s "\"")
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 97) cs -> lexer_fun_read_string cs (APPEND s [CHR 7])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 98) cs -> lexer_fun_read_string cs (APPEND s [CHR 8])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 116) cs -> lexer_fun_read_string cs (APPEND s [CHR 9])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 110) cs -> lexer_fun_read_string cs (APPEND s [CHR 10])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 118) cs -> lexer_fun_read_string cs (APPEND s [CHR 11])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 102) cs -> lexer_fun_read_string cs (APPEND s [CHR 12])
         (lexer_fun_next_loc 2 loc)
       | CONS (CHR 114) cs -> lexer_fun_read_string cs (APPEND s [CHR 13])
         (lexer_fun_next_loc 2 loc)
       | CONS c cs -> if isDigit c then
                    match read_char_as_3digits (CONS c cs) with
                      NONE -> (lexer_fun_ErrorS,loc,CONS c cs)
                    | SOME (c,cs') -> lexer_fun_read_string cs' (APPEND s
                      [c])
                              (lexer_fun_next_loc 4 loc)
                  else (lexer_fun_ErrorS,loc,TL str)
       | _ -> (lexer_fun_ErrorS,loc,TL str)`;;

let read_string_thm = prove
 (`!s t l l' x1 x2. (lexer_fun_read_string s t l = (x1,l',x2)) ==>
                    (LENGTH x2 <= LENGTH s + LENGTH t)`,
  CHEAT_TAC);;

(* the termination relation is not in the HOL4 source; this one is
   what the port found for it *)
let skip_comment_def,skip_comment_ind = define_wf
  `MEASURE (\(x0,x1,x2). list_size char_size x0)`
  `(lexer_fun_skip_comment "" d _ = NONE) /\
   (lexer_fun_skip_comment [x] d _ = NONE) /\
   (lexer_fun_skip_comment (CONS x (CONS y xs)) d loc =
        if [x; y] = "(*" then
          lexer_fun_skip_comment xs (d + (1:num)) (lexer_fun_next_loc 2
              loc)
        else if [x; y] = "*)" then
          (if d = 0 then SOME (xs,lexer_fun_next_loc 2 loc)
           else lexer_fun_skip_comment xs (d - 1) (lexer_fun_next_loc 2
               loc))
        else if ORD x = 10 then
          lexer_fun_skip_comment (CONS y xs) d (lexer_fun_next_line loc)
        else lexer_fun_skip_comment (CONS y xs) d (lexer_fun_next_loc
            1 loc))`;;

let skip_comment_thm = prove
 (`!xs d l l' str. (lexer_fun_skip_comment xs d l = SOME (str,l')) ==> LENGTH
  str <= LENGTH xs`,
  CHEAT_TAC);;

let read_FFIcall_def,read_FFIcall_ind = define_rec
  `(read_FFIcall "" acc loc = (lexer_fun_ErrorS,loc,"")) /\
   (read_FFIcall (CONS c s0) acc loc =
          if c = (CHR 41) then
            (lexer_fun_FFIS (REVERSE acc),lexer_fun_next_loc 2 loc,s0)
          else if c = (CHR 10) then (lexer_fun_ErrorS,loc,s0)
          else if isSpace c then
            read_FFIcall s0 acc (lexer_fun_next_loc 1 loc)
          else read_FFIcall s0 (CONS c acc) (lexer_fun_next_loc 1 loc))`;;

let read_FFIcall_reduces_input = prove
 (`!s0 a l0 t l s.
     read_FFIcall s0 a l0 = (t,l,s) ==> LENGTH s < LENGTH s0 + 1`,
  CHEAT_TAC);;

let read_REPLcommand_def,read_REPLcommand_ind = define_rec
  `(read_REPLcommand "" acc loc = (lexer_fun_ErrorS,loc,"")) /\
   (read_REPLcommand (CONS c s0) acc loc =
          if c = (CHR 125) then
            (lexer_fun_FFIS (REVERSE acc),locn_colupdate ((+) 2) loc,s0)
          else if c = (CHR 10) then (lexer_fun_ErrorS,loc,s0)
          else if isSpace c then
            read_REPLcommand s0 acc (locn_colupdate ((+) 1) loc)
          else read_REPLcommand s0 (CONS c acc) (locn_colupdate ((+)
              1) loc))`;;

let read_REPLcommand_reduces_input = prove
 (`!s0 a l0 t l s.
     read_REPLcommand s0 a l0 = (t,l,s) ==> LENGTH s < LENGTH s0 + 1`,
  CHEAT_TAC);;

let isAlphaNumPrime_def = new_definition
  `isAlphaNumPrime c <=> isAlphaNum c \/ (c = (CHR 39)) \/ (c = (CHR 95))`;;

let read_Ident_ret_def = new_definition
  `read_Ident_ret acc n new_loc rest =
     if NULL acc then
       (lexer_fun_OtherS n,new_loc,rest)
     else (lexer_fun_LongS (REVERSE acc) n,new_loc,rest)`;;

(* the termination relation that HOL4 gives is
     MEASURE (LENGTH o FST)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 lexer_funScript.sml:247-251: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let read_Ident_def,read_Ident_ind = define_guess_cheat
  `(read_Ident [] loc acc = (lexer_fun_ErrorS,loc,[])) /\
   (read_Ident (CONS c str) loc acc =
      if is_single_char_symbol c then
        // single character tokens, i.e. delimiters
        if NULL acc then
          (lexer_fun_OtherS [c],lexer_fun_next_loc 1 loc,str)
        else (lexer_fun_ErrorS,loc,str)
      else if lexer_fun_isSymbol c then
        let (n,rest) = lexer_fun_read_while lexer_fun_isSymbol str [c] in
        let new_loc = lexer_fun_next_loc (LENGTH n) loc in
          read_Ident_ret acc n new_loc rest
      else if isAlpha c then
        let (n,rest) = lexer_fun_read_while isAlphaNumPrime str [c] in
        let new_loc = lexer_fun_next_loc (LENGTH n) loc in
          match rest with [] -> read_Ident_ret acc n new_loc rest
          | CONS c1 rest1 ->
            if c1 = (CHR 46) then read_Ident rest1 new_loc (CONS n acc)
            else read_Ident_ret acc n new_loc rest
      else (
         // input not recognised
         lexer_fun_ErrorS,loc,str))`;;

(* next_sym reads the next symbol from a string, returning NONE if at eof *)
(* the termination relation that HOL4 gives is
     MEASURE (LENGTH o FST)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 lexer_funScript.sml:314-320: the tactic that proves the termination *)
let next_sym_def,next_sym_ind = define_guess
  `(lexer_fun_next_sym "" _ = NONE) /\
   (lexer_fun_next_sym (CONS c str) loc =
         if c = (CHR 10) then
            // skip new line
            lexer_fun_next_sym str (lexer_fun_next_line loc)
         else if isSpace c then
           // skip blank space
           lexer_fun_next_sym str (lexer_fun_next_loc 1 loc)
         else if isDigit c then
           // read number
           if ~(str = "") /\ c = (CHR 48) /\ HD str = (CHR 119) then
             if TL str = "" then SOME (lexer_fun_ErrorS,Locs loc loc,"")
             else if isDigit (HD (TL str)) then
               let (n,rest) = lexer_fun_read_while isDigit (TL str) [] in
                 SOME (lexer_fun_WordS (num_from_dec_string n),
                       Locs loc (lexer_fun_next_loc (LENGTH n + 1) loc),
                       rest)
             else if HD (TL str) = (CHR 120) then
               let (n,rest) = lexer_fun_read_while isHexDigit (TL (TL str))
                   [] in
                 SOME (lexer_fun_WordS (num_from_hex_string n),
                       Locs loc (lexer_fun_next_loc (LENGTH n + 2) loc),
                       rest)
             else SOME (lexer_fun_ErrorS,Locs loc loc,TL str)
           else if ~(str = "") /\ c = (CHR 48) /\ HD str = (CHR 120) then
               let (n,rest) = lexer_fun_read_while isHexDigit (TL str) []
                   in
                 SOME (lexer_fun_NumberS (&(num_from_hex_string n)),
                       Locs loc (lexer_fun_next_loc (LENGTH n) loc),
                       rest)
             else let (n,rest) = lexer_fun_read_while isDigit str [] in
                 SOME (lexer_fun_NumberS (&(num_from_dec_string (CONS c
                     n))),
                       Locs loc (lexer_fun_next_loc (LENGTH n) loc),
                       rest)
         else if c = (CHR 126) /\ ~(str = "") /\ isDigit (HD str) then
           // read negative number
           let (n,rest) = lexer_fun_read_while isDigit str [] in
             SOME (lexer_fun_NumberS ((&0) - &(num_from_dec_string n)),
                   Locs loc (lexer_fun_next_loc (LENGTH n + 1) loc),
                   rest)
         else if c = (CHR 39) then
           // read type variable
           let (n,rest) = lexer_fun_read_while isAlphaNumPrime str [c] in
             SOME (lexer_fun_OtherS n,Locs loc (lexer_fun_next_loc (LENGTH
                 n - 1) loc),
                   rest)
         else if c = (CHR 34) then
           // read string
           let (t,loc',rest) = lexer_fun_read_string str ""
               (lexer_fun_next_loc 1 loc) in
             SOME (t,Locs loc loc',rest)
         else if isPREFIX "*)" (CONS c str) then
           SOME (lexer_fun_ErrorS,Locs loc (lexer_fun_next_loc 2 loc),TL
               str)
         else if isPREFIX "#\"" (CONS c str) then
           let (t,loc',rest) = lexer_fun_read_string (TL str) ""
               (lexer_fun_next_loc 2 loc) in
             SOME (mkCharS t,Locs loc loc',rest)
         else if isPREFIX "#(" (CONS c str) then
           let (t,loc',rest) = read_FFIcall (TL str) "" (lexer_fun_next_loc
               2 loc) in
             SOME (t,Locs loc loc',rest)
         else if isPREFIX "(*" (CONS c str) then
           match lexer_fun_skip_comment (TL str) 0 (lexer_fun_next_loc 2
               loc) with NONE -> SOME (lexer_fun_ErrorS,Locs loc
               (lexer_fun_next_loc 2 loc),"")
           | SOME (rest,loc') -> lexer_fun_next_sym rest loc'
         else if c = (CHR 95) then SOME (lexer_fun_OtherS "_",Locs loc
             loc,str)
         else let (tok,end_loc,rest) = read_Ident (CONS c str) loc [] in
             SOME (tok,Locs loc end_loc,rest))`;;

(* EVAL “next_sym "  Foo.Bar.<  " (POSN 0 0)” *)

(* [local] *)
let lem1 = prove
 (`((let (x,y) = z a in f x y) = P a) = (let (x,y) = z a in (f x y = P a))`,
  CHEAT_TAC);;

(* [local] *)
let lem2 = prove
 (`((let (x,y) = z a in f x y) ==> P a) = (let (x,y) = z a in (f x y ==> P
  a))`,
  CHEAT_TAC);;

(* HOL4 lexer_funScript.sml:342: HOL4 computes this statement *)
let read_while_EMPTY = prove
 (`!(P:char->bool) (s:char list). lexer_fun_read_while P [] s = (IMPLODE
  (REVERSE s),[])`,
  CHEAT_TAC);;
add_simp read_while_EMPTY;;

(* [local] *)
let NOT_NIL_EXISTS_CONS = prove
 (`(~(n = []) <=> (?h t. n = CONS h t)) /\
   (list_CASE n F P <=> (?h t. n = CONS h t /\ P h t))`,
  CHEAT_TAC);;

(* HOL4 lexer_funScript.sml:350-351: ML code, not ported *)

let read_Ident_LESS = prove
 (`!xs l acc s loc rest.
     read_Ident xs l acc = (s,loc,rest) ==>
     (if xs = [] then rest = [] else LENGTH rest < LENGTH xs)`,
  CHEAT_TAC);;

let next_sym_LESS = prove
 (`!input l s l' rest.
     lexer_fun_next_sym input l = SOME (s,l',rest) ==>
     LENGTH rest < LENGTH input`,
  CHEAT_TAC);;

let init_loc_def = new_definition
  `lexer_fun_init_loc = POSN 0 0`;;

(*

  EVAL ``next_sym " (* hi (* there \" *) *)\n  ~4 \" (* *)\" <= ;; " init_loc ``
  EVAL ``next_sym "0w10 +" init_loc``;
  EVAL ``next_sym "0wx1A +" init_loc``;

*)

(* next_token reads the next token from a string *)

let processIdent_def = new_definition
  `processIdent s =
     match s with "" -> tokens_LexErrorT
        | CONS c s ->
            if isAlpha c then
              tokens_AlphaT (implode (CONS c s))
            else tokens_SymbolT (implode (CONS c s))`;;

let get_token_def = new_definition
  `lexer_fun_get_token s =
     if s = "#" then tokens_HashT else if s = "(" then tokens_LparT else
       if s = ")" then tokens_RparT else if s = "*" then tokens_StarT else
       if s = "," then tokens_CommaT else if s = "->" then tokens_ArrowT
       else if s = "..." then tokens_DotsT else if s = ":" then
       tokens_ColonT else if s = ":>" then tokens_SealT else if s = ";" then
       tokens_SemicolonT else if s = "=" then tokens_EqualsT else if s =
       "=>" then tokens_DarrowT else if s = "[" then tokens_LbrackT else if
       s = "]" then tokens_RbrackT else if s = "_" then tokens_UnderbarT
       else if s = "{" then tokens_LbraceT else if s = "}" then
       tokens_RbraceT else if s = "|" then tokens_BarT else if s = "and"
       then tokens_AndT else if s = "andalso" then tokens_AndalsoT else if s
       = "as" then tokens_AsT else if s = "case" then tokens_CaseT else if s
       = "datatype" then tokens_DatatypeT else if s = "else" then
       tokens_ElseT else if s = "end" then tokens_EndT else if s = "eqtype"
       then tokens_EqtypeT else if s = "exception" then tokens_ExceptionT
       else if s = "fn" then tokens_FnT else if s = "fun" then tokens_FunT
       else if s = "handle" then tokens_HandleT else if s = "if" then
       tokens_IfT else if s = "in" then tokens_InT else if s = "include"
       then tokens_IncludeT else if s = "let" then tokens_LetT else if s =
       "local" then tokens_LocalT else if s = "of" then tokens_OfT else if s
       = "op" then tokens_OpT else if s = "open" then tokens_OpenT else if s
       = "orelse" then tokens_OrelseT else if s = "raise" then tokens_RaiseT
       else if s = "rec" then tokens_RecT else if s = "sharing" then
       tokens_SharingT else if s = "sig" then tokens_SigT else if s =
       "signature" then tokens_SignatureT else if s = "struct" then
       tokens_StructT else if s = "structure" then tokens_StructureT else if
       s = "then" then tokens_ThenT else if s = "type" then tokens_TypeT
       else if s = "val" then tokens_ValT else if s = "where" then
       tokens_WhereT else if s = "with" then tokens_WithT else if s =
       "withtype" then tokens_WithtypeT else if ~(s = "") /\ HD s = (CHR 39)
       then tokens_TyvarT (implode s) else processIdent s`;;

let to_path_def,to_path_ind = define_rec
  `(to_path [] = tokens_End) /\
   (to_path (CONS x xs) = tokens_Mod x (to_path xs))`;;

let token_of_sym_def = new_definition
  `token_of_sym s =
     match s with lexer_fun_ErrorS -> tokens_LexErrorT
     | lexer_fun_StringS s -> tokens_StringT (implode s)
     | lexer_fun_CharS c -> tokens_CharT c
     | lexer_fun_NumberS i -> tokens_IntT i
     | lexer_fun_WordS n -> tokens_WordT n
     | lexer_fun_LongS xs s -> tokens_LongidT (to_path (MAP implode xs))
       (implode s)
     | lexer_fun_FFIS s -> tokens_FFIT (implode s)
     | lexer_fun_OtherS s -> lexer_fun_get_token s`;;

let next_token_def = new_definition
  `lexer_fun_next_token input loc =
     match lexer_fun_next_sym input loc with NONE -> NONE
     | SOME (sym,locs,rest_of_input) ->
         SOME (token_of_sym sym,locs,rest_of_input)`;;

let next_token_LESS = prove
 (`!s l l' rest input. (lexer_fun_next_token input l = SOME (s,l',rest)) ==>
                   LENGTH rest < LENGTH input`,
  CHEAT_TAC);;

(* top-level lexer specification *)

(* the termination relation that HOL4 gives is
     MEASURE (LENGTH o FST)
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 lexer_funScript.sml:516-518: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let lexer_fun_aux_def,lexer_fun_aux_ind = define_guess_cheat
  `lexer_fun_lexer_fun_aux input loc =
     match lexer_fun_next_token input loc with NONE -> []
     | SOME (token,Locs loc' loc'',rest_of_input) -> CONS (token,Locs loc'
       loc'')
             (lexer_fun_lexer_fun_aux rest_of_input (lexer_fun_next_loc
               1 loc''))`;;

let lexer_fun_def = new_definition
  `lexer_fun input = lexer_fun_lexer_fun_aux input lexer_fun_init_loc`;;

(*

  A few tests:

    EVAL ``lexer_fun "3 (* hi (* there \" *) *) ~4 \" (* *)\" <= ;; "``;
    EVAL ``lexer_fun "3 (* hi (* there  *) *) ~4 \" (* *)\" <= ;; "``;
    EVAL ``lexer_fun "a b cd c2 c3'"``;
    EVAL ``lexer_fun "'a 'b '2"``;
    EVAL ``lexer_fun "'"``;
    EVAL ``lexer_fun "0w10 + 0wxAa3F"``;
    EVAL ``lexer_fun "0w"`;

*)

(* split a list of tokens at top-level semicolons *)

let toplevel_semi_dex_def,toplevel_semi_dex_ind = define_rec
  `(toplevel_semi_dex (i:num) (d:num) [] = NONE) /\
   (toplevel_semi_dex (i:num) (d:num) (CONS (h,l) t) =
        if h = tokens_SemicolonT /\ (d = 0) then SOME (i + 1)
        else if h = tokens_LetT then toplevel_semi_dex (i + 1) (d + 1) t
        else if h = tokens_StructT then toplevel_semi_dex (i + 1) (d + 1) t
        else if h = tokens_SigT then toplevel_semi_dex (i + 1) (d + 1) t
        else if h = tokens_LparT then toplevel_semi_dex (i + 1) (d + 1) t
        else if h = tokens_EndT then toplevel_semi_dex (i + 1) (d - 1) t
        else if h = tokens_RparT then toplevel_semi_dex (i + 1) (d - 1) t
        else toplevel_semi_dex (i + 1) d t)`;;

(* [local] *)
let toplevel_semi_dex_non0 = prove
 (`!i d toks j. (toplevel_semi_dex i d toks = SOME j) ==> 0 < j`,
  CHEAT_TAC);;

(* the termination relation that HOL4 gives is
     MEASURE LENGTH
   which is not one that HOL Light takes here, so the
   port lets its own machinery find one *)
(* HOL4 lexer_funScript.sml:570-578: the tactic that proves the termination *)
(* the first pass assumes the termination:
   replacing the CHEAT_TAC is all that is left *)
let split_top_level_semi_def,split_top_level_semi_ind = define_guess_cheat
  `(split_top_level_semi toks =
    match toplevel_semi_dex 0 0 toks with NONE -> []
    | SOME i -> CONS (TAKE i toks) (split_top_level_semi (DROP i toks)))`;;

(* and the interface *)
let _ = unhide_overloads ();;
