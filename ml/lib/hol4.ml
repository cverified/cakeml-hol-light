(* ================================================================== *)
(*  The vocabulary of the HOL4 basic libraries that HOL Light does not*)
(*  have.                                                             *)
(*                                                                    *)
(*  The definitions are the ones of HOL4's combinTheory, optionTheory,*)
(*  listTheory, rich_listTheory, indexedListsTheory and stringTheory, *)
(*  so                                                                *)
(*  that the CakeML sources can be ported without changing them.      *)
(*                                                                    *)
(*  HOL Light already provides, with the same meaning as in HOL4:     *)
(*    I o FST SND CURRY UNCURRY ARB SUC PRE DIV MOD EXP MIN MAX EVEN  *)
(*    ODD                                                             *)
(*    NIL CONS APPEND LENGTH MAP FILTER MEM EL HD TL LAST NULL REVERSE*)
(*    ZIP MAP2 REPLICATE SOME NONE INL INR OUTL OUTR                  *)
(*  and the following, which the port writes under the HOL Light     *)
(*  name, because it is read as a HOL Light development:              *)
(*    x::xs = CONS x xs, l1 ++ l2 = APPEND l1 l2,                     *)
(*    EVERY = ALL, EXISTS = EX, EVERY2 = LIST_REL = ALL2,             *)
(*    FRONT = BUTLAST, BIGUNION = UNIONS,                             *)
(*    LIST_TO_SET = set_of_list, GENLIST f n = list_of_seq f n,       *)
(*    STRING = CONS, STRCAT = APPEND, STRLEN = LENGTH,                *)
(*    CONCAT = FLAT, LEAST P = minimal n. P n,                        *)
(*    FUNPOW f n x = ITER n f x (Library/iter.ml),                    *)
(*    FOLDR f e l = ITLIST f l e                                      *)
(* ================================================================== *)

(* ------------------------------------------------------------------ *)
(* The HOL4 names and notations of the HOL Light constants that have  *)
(* another name.                                                      *)
(* ------------------------------------------------------------------ *)

(* Nothing here: a notion of HOL4 that HOL Light has is written
   as HOL Light writes it, so the port says CONS and APPEND and
   not :: and ++ (HOL Light has neither infix, and its ++ is the
   addition of realax's nadd), ALL and EX and not EVERY and
   EXISTS, ALL2 and not LIST_REL, BUTLAST and not FRONT,
   list_of_seq and not GENLIST, set_of_list and not LIST_TO_SET,
   UNIONS and not BIGUNION.  tools/overrides.py NAME_MAP is the
   dictionary and a file's preface says the words it uses.  A
   CakeML source that overloads ++ with an append of its own
   (misc's Append on app_list, bvl_to_bvi's SmartAppend) has the
   port write that constant out. *)

(* HOL4's FOLDR takes its arguments in another order than the
   ITLIST of HOL Light, so it is a definition and not a name for
   it *)

let FOLDR_def = new_definition
  `FOLDR (f:A->B->B) e l = ITLIST f l e`;;

let FOLDR_THM = prove
 (`(!f e. FOLDR (f:A->B->B) e [] = e) /\
   (!f e x xs. FOLDR f e (CONS x xs) = f x (FOLDR f e xs))`,
  REWRITE_TAC[FOLDR_def; ITLIST]);;

(* The C and the S of HOL4's combinTheory are not here: HOL Light
   has no combinator of its own and writes the lambda, so where a
   source applies one the port writes that lambda
   (overrides.THM_PATCH).  A constant for them would be a name of
   HOL4 in a statement, which tools/nohol4.py rejects *)

(* HOL4's cwc of cpsScript (the port does not have that
   theory): the combinator that gives a value to a continuation *)

let cwc = new_definition
  `cwc (v:A) (k:A->B) = k v`;;

(* HOL4's count n is the set of the numbers below n
   (wordSem's list_rearrange), and its SET_TO_LIST is the
   list_of_set of HOL Light (word_elimProof's get_store) *)

let count_def = new_definition
  `count n = {m | m < n}`;;

override_interface("SET_TO_LIST",
  `list_of_set:(A->bool)->(A)list`);;

(* HOL4's OPTREL (optionTheory), with the monotonicity theorem that
   an inductive definition over it needs (HOL Light has the ones of
   ALL and ALL2, which are HOL4's EVERY and LIST_REL) *)

let OPTREL_def = new_definition
  `OPTREL R x y <=>
   (x = NONE) /\ (y = NONE) \/
   ?x0 y0. (x = SOME x0) /\ (y = SOME y0) /\ R x0 y0`;;

(* and its SUM_REL (sumTheory) *)

let SUM_REL_def = new_definition
  `SUM_REL P Q x y <=>
   (?a b. (x = INL a) /\ (y = INL b) /\ P a b) \/
   (?a b. (x = INR a) /\ (y = INR b) /\ Q a b)`;;

let OPTREL_MONO = prove
 (`(!x:A y:B. P x y ==> Q x y) ==> OPTREL P x y ==> OPTREL Q x y`,
  REWRITE_TAC[OPTREL_def] THEN MESON_TAC[]);;

monotonicity_theorems := OPTREL_MONO :: !monotonicity_theorems;;

(* ------------------------------------------------------------------ *)
(* combinTheory                                                       *)
(* ------------------------------------------------------------------ *)

let K_DEF = new_definition
  `K (x:A) (y:B) = x`;;

let C_DEF = new_definition
  `C (f:A->B->C) x y = f y x`;;

let W_DEF = new_definition
  `W (f:A->A->B) x = f x x`;;

(* HOL4's FUNPOW f n x is the ITER n f x of Library/iter.ml,
   which the port writes *)

let FLIP_DEF = new_definition
  `FLIP (f:A->B->C) x y = f y x`;;

(* ------------------------------------------------------------------ *)
(* optionTheory                                                       *)
(* ------------------------------------------------------------------ *)

let THE = new_recursive_definition option_RECURSION
  `THE (SOME (x:A)) = x`;;

let IS_SOME = new_recursive_definition option_RECURSION
  `(IS_SOME (SOME (x:A)) <=> T) /\ (IS_SOME NONE <=> F)`;;

let IS_NONE = new_recursive_definition option_RECURSION
  `(IS_NONE (SOME (x:A)) <=> F) /\ (IS_NONE NONE <=> T)`;;

let OPTION_MAP = new_recursive_definition option_RECURSION
  `(OPTION_MAP (f:A->B) (SOME x) = SOME (f x)) /\
   (OPTION_MAP f NONE = NONE)`;;

(* the admissibility of a recursive call under an OPTION_MAP,
   which the machinery of HOL Light has no proforma for
   (bvi_tmc's remove_ticks_exp maps over the handler of a Call) *)

let OPTION_MAP_EQ = prove
 (`!(f:A->B) g u. (!c. u = SOME c ==> f c = g c)
                  ==> OPTION_MAP f u = OPTION_MAP g u`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  SIMP_TAC[OPTION_MAP; distinctness "option";
           injectivity "option"]);;

let ADMISSIBLE_OPTION_MAP = prove
 (`!(<<) p (s:P->S) (h:(A->B)->P->C->D) (l:(A->B)->P->C option).
        admissible(<<) p s l /\
        admissible (<<) (\f (y,x). p f x /\ l f x = SOME y)
                        (\(y,x). s x) (\f (y,x). h f x y)
   ==> admissible (<<) p s
         (\(f:A->B) (x:P). OPTION_MAP (h f x) (l f x))`,
  REWRITE_TAC[admissible; FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(l:(A->B)->P->C option) f a = l g a`
    (fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC OPTION_MAP_EQ THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;


admissible_extra := ("OPTION_MAP",ADMISSIBLE_OPTION_MAP) ::
                    (!admissible_extra);;

let OPTION_BIND = new_recursive_definition option_RECURSION
  `(OPTION_BIND NONE (f:A->B option) = NONE) /\
   (OPTION_BIND (SOME x) f = f x)`;;

let OPTION_IGNORE_BIND = new_definition
  `OPTION_IGNORE_BIND (m:A option) (n:B option) =
   OPTION_BIND m (\x. n)`;;

let OPTION_JOIN = new_recursive_definition option_RECURSION
  `(OPTION_JOIN NONE = (NONE:A option)) /\
   (OPTION_JOIN (SOME x) = x)`;;

let OPTION_MAP2 = new_definition
  `OPTION_MAP2 (f:A->B->C) x y =
   OPTION_BIND x (\a. OPTION_BIND y (\b. SOME (f a b)))`;;

let OPTION_CHOICE = new_recursive_definition option_RECURSION
  `(OPTION_CHOICE NONE (y:A option) = y) /\
   (OPTION_CHOICE (SOME x) y = SOME x)`;;

let OPTION_ALL = new_recursive_definition option_RECURSION
  `(OPTION_ALL (P:A->bool) NONE <=> T) /\
   (OPTION_ALL P (SOME x) <=> P x)`;;

let OPTION_APPLY = new_recursive_definition option_RECURSION
  `(OPTION_APPLY NONE (x:A option) = (NONE:B option)) /\
   (OPTION_APPLY (SOME f) x = OPTION_MAP f x)`;;

(* HOL4's OPTION_GUARD: the condition of a computation in the
   option monad (cmlPEG overloads assert with it) *)

let OPTION_GUARD = new_definition
  `OPTION_GUARD b = if b then SOME one else NONE`;;

(* HOL4's some binder: the choice that gives NONE when there is
   nothing to choose *)

let some_DEF = new_definition
  `some (P:A->bool) = if (?x. P x) then SOME (@x. P x) else NONE`;;

let OPT_MMAP = new_recursive_definition list_RECURSION
  `(OPT_MMAP (f:A->B option) [] = SOME []) /\
   (OPT_MMAP f (CONS h t) =
    OPTION_BIND (f h) (\x. OPTION_MAP (CONS x) (OPT_MMAP f t)))`;;

(* ------------------------------------------------------------------ *)
(* listTheory and rich_listTheory                                     *)
(* ------------------------------------------------------------------ *)

(* HOL4's tail of a list is total: listTheory's TL_DEF has a clause
   for the empty list (src/list/src/listScript.sml:136), where HOL
   Light's TL (lists.ml:31) is defined on a cons only, so that
   `TL []` is a list nobody knows.  A statement of a source that
   mentions TL means HOL4's, and one of them
   (`memory_rel_elements_list_distinct` of
   compiler/backend/proofs/data_to_word_memoryProof.ml) is not even
   true of the partial one.  HOL Light's TL keeps its place in the
   definition of EL, which the proofs of the port unfold. *)

let hol4_TL = new_recursive_definition list_RECURSION
  `(hol4_TL ([]:(A)list) = []) /\
   (hol4_TL (CONS (h:A) t) = t)`;;
(* the name goes to it at the end of the preamble: the files of the
   library below are HOL Light's own and their proofs take HOL
   Light's TL apart *)

(* the two agree on a list that is not empty *)

let hol4_TL_CONS = prove
 (`!(h:A) t. hol4_TL (CONS h t) = t`,
  REWRITE_TAC[hol4_TL]);;


let FOLDL = new_recursive_definition list_RECURSION
  `(FOLDL (f:B->A->B) e [] = e) /\
   (FOLDL f e (CONS x xs) = FOLDL f (f e x) xs)`;;


let FLAT = new_recursive_definition list_RECURSION
  `(FLAT [] = ([]:A list)) /\
   (FLAT (CONS h t) = APPEND h (FLAT t))`;;

let SUM_DEF = new_definition
  `SUM (l:num list) = ITLIST (+) l 0`;;

let SNOC = new_recursive_definition list_RECURSION
  `(SNOC (x:A) [] = [x]) /\
   (SNOC x (CONS y ys) = CONS y (SNOC x ys))`;;


let TAKE = new_recursive_definition list_RECURSION
  `(TAKE n [] = ([]:A list)) /\
   (TAKE n (CONS x xs) =
    if n = 0 then [] else CONS x (TAKE (n - 1) xs))`;;

let DROP = new_recursive_definition list_RECURSION
  `(DROP n [] = ([]:A list)) /\
   (DROP n (CONS x xs) =
    if n = 0 then CONS x xs else DROP (n - 1) xs)`;;

(* HOL4's LASTN of rich_listTheory: the last n elements of a
   list (wordSem's jump_exc takes the stack from the handler on) *)

let LASTN = new_definition
  `LASTN n (l:A list) = REVERSE (TAKE n (REVERSE l))`;;

(* HOL4's SINGL: the list of one element (cmlPtreeConversion) *)

let SINGL = new_definition
  `SINGL (x:A) = [x]`;;

let ALL_DISTINCT = new_definition
  `ALL_DISTINCT (l:A list) <=> PAIRWISE (\x y. ~(x = y)) l`;;

let ALOOKUP = new_recursive_definition list_RECURSION
  `(ALOOKUP [] (k:A) = (NONE:B option)) /\
   (ALOOKUP (CONS p t) k =
    if FST p = k then SOME (SND p) else ALOOKUP t k)`;;

let LUPDATE = new_recursive_definition list_RECURSION
  `(LUPDATE (e:A) n [] = []) /\
   (LUPDATE e n (CONS x xs) =
    if n = 0 then CONS e xs else CONS x (LUPDATE e (n - 1) xs))`;;

let oEL = new_recursive_definition list_RECURSION
  `(oEL n [] = (NONE:A option)) /\
   (oEL n (CONS x xs) = if n = 0 then SOME x else oEL (n - 1) xs)`;;

let MAPi_DEF = new_recursive_definition list_RECURSION
  `(MAPi (f:num->A->B) [] = []) /\
   (MAPi f (CONS h t) = CONS (f 0 h) (MAPi (\n. f (SUC n)) t))`;;

let LIST_BIND = new_definition
  `LIST_BIND (l:A list) (f:A->B list) = FLAT (MAP f l)`;;

let LIST_IGNORE_BIND = new_definition
  `LIST_IGNORE_BIND (m:A list) (n:B list) = LIST_BIND m (\x. n)`;;

let COUNT_LIST = new_definition
  `COUNT_LIST n = list_of_seq (\i:num. i) n`;;

let UNZIP = new_recursive_definition list_RECURSION
  `(UNZIP [] = (([]:A list),([]:B list))) /\
   (UNZIP (CONS p l) =
    (CONS (FST p) (FST (UNZIP l)),CONS (SND p) (SND (UNZIP l))))`;;

let REV = new_recursive_definition list_RECURSION
  `(REV [] (acc:A list) = acc) /\
   (REV (CONS x xs) acc = REV xs (CONS x acc))`;;

let nub = new_recursive_definition list_RECURSION
  `(nub ([]:A list) = []) /\
   (nub (CONS x l) = if MEM x l then nub l else CONS x (nub l))`;;

let SPLITP = new_recursive_definition list_RECURSION
  `(SPLITP (P:A->bool) [] = ([],[])) /\
   (SPLITP P (CONS x xs) =
    if P x then ([],CONS x xs)
    else (CONS x (FST (SPLITP P xs)),SND (SPLITP P xs)))`;;

let INDEX_FIND = new_recursive_definition list_RECURSION
  `(INDEX_FIND i (P:A->bool) [] = NONE) /\
   (INDEX_FIND i P (CONS h t) =
    if P h then SOME (i,h) else INDEX_FIND (SUC i) P t)`;;

(* HOL4's LRC of listTheory: the list is a chain of R from x to
   y; its LLEX, the lexicographic order of two lists; and the
   SPLITL of its rich_listTheory *)

let LRC = new_recursive_definition list_RECURSION
  `(LRC (R:A->A->bool) [] x y <=> x = y) /\
   (LRC R (CONS h t) x y <=> x = h /\ (?z. R x z /\ LRC R t z y))`;;

let LLEX = new_recursive_definition list_RECURSION
  `(LLEX (R:A->A->bool) [] l2 <=> ~(l2 = [])) /\
   (LLEX R (CONS h1 t1) l2 <=>
    ~(l2 = []) /\
    (if R h1 (HD l2) then T
     else if h1 = HD l2 then LLEX R t1 (TL l2) else F))`;;

let SPLITL = new_definition
  `SPLITL (P:A->bool) = SPLITP (\x. ~(P x))`;;

(* the list without its last n elements, of rich_listTheory *)

let BUTLASTN = new_definition
  `BUTLASTN n (xs:(A)list) = REVERSE (DROP n (REVERSE xs))`;;

(* HOL4's FIND of listTheory and LIST_ELEM_COUNT of
   rich_listTheory *)

let FIND = new_definition
  `FIND (P:A->bool) = OPTION_MAP SND o INDEX_FIND 0 P`;;

let LIST_ELEM_COUNT = new_definition
  `LIST_ELEM_COUNT (e:A) l = LENGTH (FILTER (\x. x = e) l)`;;

let INDEX_OF = new_definition
  `INDEX_OF (x:A) l = OPTION_MAP FST (INDEX_FIND 0 (\y. y = x) l)`;;

let PAD_LEFT = new_definition
  `PAD_LEFT (c:A) n l = APPEND (REPLICATE (n - LENGTH l) c) l`;;

let PAD_RIGHT = new_definition
  `PAD_RIGHT (c:A) n l = APPEND l (REPLICATE (n - LENGTH l) c)`;;

let isPREFIX = new_recursive_definition list_RECURSION
  `(isPREFIX [] (l:A list) <=> T) /\
   (isPREFIX (CONS x xs) l <=>
    ~(l = []) /\ x = HD l /\ isPREFIX xs (TL l))`;;

(* HOL4 writes isPREFIX as an infix as well *)

parse_as_infix("<<=",(12,"right"));;
override_interface("<<=",`isPREFIX:(A)list->(A)list->bool`);;

(* IS_SUBLIST of HOL4's rich_listTheory: l2 is a contiguous part
   of l1 (rich_listScript.sml:252-271, where HOL4 makes it with
   new_specification out of the recursion theorem of a list) *)

let IS_SUBLIST = new_recursive_definition list_RECURSION
  `(IS_SUBLIST [] (l:A list) <=> (if NULL l then T else F)) /\
   (IS_SUBLIST (CONS x t) l <=>
    (if NULL l then T
     else (x = HD l) /\ (TL l) <<= t \/ IS_SUBLIST t l))`;;

(* IS_SUFFIX of the same theory: l2 is a suffix of l1, which HOL4
   defines by recursion on a SNOC (rich_listScript.sml:288-304)
   and its IS_SUFFIX_APPEND says is this *)

let IS_SUFFIX = new_definition
  `IS_SUFFIX l1 (l2:A list) <=> ?l. l1 = APPEND l l2`;;

(* and IS_PREFIX of the same theory: l2 is a prefix of l1, which
   HOL4 defines by recursion (rich_listScript.sml:272-287) and its
   IS_PREFIX_APPEND says is this.  The port's isPREFIX of
   listTheory is the same relation with the arguments the other way
   round, which is not an overload: a statement that says IS_PREFIX
   without the definition has a free variable where HOL4 has the
   constant, and says nothing (ISSUES.md) *)

let IS_PREFIX = new_definition
  `IS_PREFIX l1 (l2:A list) <=> ?l. l1 = APPEND l2 l`;;

let LAST_DEF = new_definition
  `LAST_N n (l:A list) = DROP (LENGTH l - n) l`;;

let list_size = new_recursive_definition list_RECURSION
  `(list_size (f:A->num) [] = 0) /\
   (list_size f (CONS h t) = 1 + (f h + list_size f t))`;;

let pair_size = new_definition
  `pair_size (f:A->num) (g:B->num) p = 1 + (f (FST p) + g (SND p))`;;

let option_size = new_recursive_definition option_RECURSION
  `(option_size (f:A->num) NONE = 0) /\
   (option_size f (SOME x) = 1 + f x)`;;

let bool_size = new_definition
  `bool_size (b:bool) = 0`;;

let num_size = new_definition
  `num_size (n:num) = n`;;

(* ------------------------------------------------------------------ *)
(* whileTheory                                                        *)
(* ------------------------------------------------------------------ *)

let OWHILE = new_definition
  `OWHILE G (f:A->A) s =
   if ?n. ~G (ITER n f s)
   then SOME (ITER (minimal n. ~G (ITER n f s)) f s)
   else NONE`;;

let WHILE = new_definition
  `WHILE G (f:A->A) s = THE (OWHILE G f s)`;;

let ISL = new_recursive_definition sum_RECURSION
  `(ISL (INL (x:A)) <=> T) /\ (ISL (INR (y:B)) <=> F)`;;

let ISR = new_recursive_definition sum_RECURSION
  `(ISR (INL (x:A)) <=> F) /\ (ISR (INR (y:B)) <=> T)`;;

(* HOL4's TAILREC of WhileTheory, which it proves to exist from
   this value (unify's tcvwalk and the other tail recursions of
   the unification algorithm use it) *)

let TAILREC = new_definition
  `TAILREC (f:A->A+B) x =
   OUTR (f (WHILE (ISL o f) (OUTL o f) x))`;;

(* HOL4's TAILCALL of WhileTheory: one step of a tail recursion,
   which it writes with a case on the sum *)

let TAILCALL = new_definition
  `TAILCALL (f:A->B+C) k x =
   if ISL (f x) then k (OUTL (f x)) else OUTR (f x)`;;

(* ------------------------------------------------------------------ *)
(* pred_setTheory, bitTheory, alistTheory, set_relationTheory and     *)
(* transferTheory                                                     *)
(* ------------------------------------------------------------------ *)

let COMPL = new_definition
  `COMPL (P:A->bool) = UNIV DIFF P`;;

let PREIMAGE = new_definition
  `PREIMAGE (f:A->B) s = {x | f x IN s}`;;

(* HOL4's FAIL of combinTheory, which it uses to keep a term that
   nothing evaluates (with the name of what failed beside it) *)

let FAIL = new_definition
  `FAIL (x:A) (y:B) = x`;;

(* HOL4 sums a function over a set with ITSET, which says nothing
   about an infinite set; HOL Light's nsum is the same sum *)

let SUM_IMAGE = new_definition
  `SUM_IMAGE (f:A->num) s = nsum s f`;;

let SUM_SET = new_definition
  `SUM_SET (s:num->bool) = nsum s I`;;

let MOD_2EXP = new_definition
  `MOD_2EXP x n = n MOD (2 EXP x)`;;

let DIV_2EXP = new_definition
  `DIV_2EXP x n = n DIV (2 EXP x)`;;

let BITS = new_definition
  `BITS h l n = MOD_2EXP (SUC h - l) (DIV_2EXP l n)`;;

let BIT = new_definition
  `BIT b n <=> BITS b b n = 1`;;

(* the association list with the value of one key mapped, which
   HOL4 writes with a pattern for the pair *)

let AFUPDKEY = new_recursive_definition list_RECURSION
  `(AFUPDKEY (k:A) (f:B->B) [] = []) /\
   (AFUPDKEY k f (CONS kv rest) =
    if k = FST kv then CONS (k,f (SND kv)) rest
    else CONS kv (AFUPDKEY k f rest))`;;

(* the domain and the range of a relation, of HOL4's
   set_relationTheory.  The port cannot have them under the names
   that HOL4 gives them: its domain is the one of sptree
   everywhere else, so the statements that mean these say so
   (overrides.THM_NAMES) *)

let set_relation_domain = new_definition
  `set_relation_domain (r:(A#B)->bool) =
   {x | ?y. (x,y) IN r}`;;

let set_relation_range = new_definition
  `set_relation_range (r:(A#B)->bool) =
   {y | ?x. (x,y) IN r}`;;

(* HOL4's GSPEC takes a function to a pair of an element and a
   condition where HOL Light writes the set abstraction itself,
   so the four statements that use one are written with the
   abstraction (overrides.THM_PATCH) and there is no constant
   for it here *)

let rrestrict = new_definition
  `rrestrict (r:(A#A)->bool) s =
   {kv | kv IN r /\ FST kv IN s /\ SND kv IN s}`;;

(* the surjectivity of a relation, of HOL4's transfer library,
   and the relation between two functions, which HOL4 writes
   R1 |==> R2 (and quotientTheory R1 ===> R2) *)

let surj = new_definition
  `surj (R:A->B->bool) <=> !y. ?x. R x y`;;

let FUN_REL = new_definition
  `FUN_REL (R1:A->B->bool) (R2:C->D->bool) f g <=>
   !x y. R1 x y ==> R2 (f x) (g y)`;;

(* the relation between two pairs, of HOL4's pairTheory, which it
   writes R1 ### R2 (and overloads PAIR_REL with) *)

let RPROD = new_definition
  `RPROD (R1:A->B->bool) (R2:C->D->bool) p q <=>
   R1 (FST p) (FST q) /\ R2 (SND p) (SND q)`;;

let PAIR_REL = RPROD;;

(* ------------------------------------------------------------------ *)
(* The case constants of HOL4's datatypes                             *)
(* ------------------------------------------------------------------ *)

let sum_CASE = new_recursive_definition sum_RECURSION
  `(sum_CASE (INL (x:A)) (f:A->C) (g:B->C) = f x) /\
   (sum_CASE (INR (y:B)) f g = g y)`;;

let option_CASE = new_recursive_definition option_RECURSION
  `(option_CASE NONE (u:B) (f:A->B) = u) /\
   (option_CASE (SOME x) u f = f x)`;;

let list_CASE = new_recursive_definition list_RECURSION
  `(list_CASE [] (b:B) (f:A->(A)list->B) = b) /\
   (list_CASE (CONS h t) b f = f h t)`;;

let pair_CASE = new_definition
  `pair_CASE (p:A#B) (f:A->B->C) = f (FST p) (SND p)`;;

let num_CASE = new_recursive_definition num_RECURSION
  `(num_CASE 0 (b:A) (f:num->A) = b) /\
   (num_CASE (SUC n) b f = f n)`;;

(* ------------------------------------------------------------------ *)
(* stringTheory                                                       *)
(* ------------------------------------------------------------------ *)

let ORD = new_recursive_definition char_RECURSION
  `ORD (ASCII b0 b1 b2 b3 b4 b5 b6 b7) =
   (if b0 then 128 else 0) + (if b1 then 64 else 0) +
   (if b2 then 32 else 0) + (if b3 then 16 else 0) +
   (if b4 then 8 else 0) + (if b5 then 4 else 0) +
   (if b6 then 2 else 0) + (if b7 then 1 else 0)`;;

let CHR = new_definition
  `CHR n =
   ASCII (ODD (n DIV 128)) (ODD (n DIV 64)) (ODD (n DIV 32))
         (ODD (n DIV 16)) (ODD (n DIV 8)) (ODD (n DIV 4))
         (ODD (n DIV 2)) (ODD n)`;;

let char_lt = new_definition
  `char_lt c1 c2 <=> ORD c1 < ORD c2`;;

let char_le = new_definition
  `char_le c1 c2 <=> ORD c1 <= ORD c2`;;

let string_lt = new_recursive_definition list_RECURSION
  `(string_lt s [] <=> F) /\
   (string_lt s (CONS c2 t2) <=>
    if s = [] then T
    else char_lt (HD s) c2 \/
         (HD s = c2 /\ string_lt (TL s) t2))`;;

let string_le = new_definition
  `string_le s1 s2 <=> s1 = s2 \/ string_lt s1 s2`;;

let char_gt = new_definition
  `char_gt c1 c2 <=> char_lt c2 c1`;;

let char_ge = new_definition
  `char_ge c1 c2 <=> char_le c2 c1`;;

let string_gt = new_definition
  `string_gt s1 s2 <=> string_lt s2 s1`;;

let string_ge = new_definition
  `string_ge s1 s2 <=> string_le s2 s1`;;

(* HOL4 overloads the comparisons for the characters and the strings
   (stringTheory), which HOL Light can do as well *)

overload_interface("<",`char_lt:char->char->bool`);;
overload_interface("<=",`char_le:char->char->bool`);;
overload_interface(">",`char_gt:char->char->bool`);;
overload_interface(">=",`char_ge:char->char->bool`);;

overload_interface("<",`string_lt:string->string->bool`);;
overload_interface("<=",`string_le:string->string->bool`);;
overload_interface(">",`string_gt:string->string->bool`);;
overload_interface(">=",`string_ge:string->string->bool`);;

(* HOL4's STRCAT and STRLEN are HOL Light's APPEND and LENGTH,
   because a string is a list of characters in both, and the
   port writes those.  Its EXPLODE and IMPLODE are constants of
   their own, as in HOL4, and are the identity here. *)

let EXPLODE = new_definition
  `EXPLODE (s:string) = s`;;

let IMPLODE = new_definition
  `IMPLODE (l:char list) = l`;;

let isLower = new_definition
  `isLower c <=> 97 <= ORD c /\ ORD c <= 122`;;

let isUpper = new_definition
  `isUpper c <=> 65 <= ORD c /\ ORD c <= 90`;;

let isDigit = new_definition
  `isDigit c <=> 48 <= ORD c /\ ORD c <= 57`;;

let isAlpha = new_definition
  `isAlpha c <=> isLower c \/ isUpper c`;;

let isAlphaNum = new_definition
  `isAlphaNum c <=> isAlpha c \/ isDigit c`;;

let isSpace = new_definition
  `isSpace c <=> ORD c = 32 \/ 9 <= ORD c /\ ORD c <= 13`;;

let isPunct = new_definition
  `isPunct c <=>
   33 <= ORD c /\ ORD c <= 47 \/ 58 <= ORD c /\ ORD c <= 64 \/
   91 <= ORD c /\ ORD c <= 96 \/ 123 <= ORD c /\ ORD c <= 126`;;

let isPrint = new_definition
  `isPrint c <=> 32 <= ORD c /\ ORD c < 127`;;

let isGraph = new_definition
  `isGraph c <=> isPrint c /\ ~isSpace c`;;

let toLower = new_definition
  `toLower c = if isUpper c then CHR (ORD c + 32) else c`;;

let toUpper = new_definition
  `toUpper c = if isLower c then CHR (ORD c - 32) else c`;;

(* ------------------------------------------------------------------ *)
(* What the termination proofs of the port need: the wellfounded      *)
(* relations of HOL4's WF_REL_TAC, and the fact that the elements of a*)
(* list are smaller than the list.                                    *)
(* ------------------------------------------------------------------ *)

let inv_image = new_definition
  `inv_image (R:B->B->bool) (f:A->B) = \x y. R (f x) (f y)`;;

(* HOL4 writes f PERMUTES s for a bijection of a set onto
   itself (backendProof asks it of the register names) *)

parse_as_infix("PERMUTES",(12,"right"));;

let PERMUTES = new_definition
  `(f PERMUTES s) <=> BIJ f s s`;;

parse_as_infix("LEX",(14,"right"));;

let LEX = new_definition
  `((R1:A->A->bool) LEX (R2:B->B->bool)) =
   \(x1,y1) (x2,y2). R1 x1 x2 \/ x1 = x2 /\ R2 y1 y2`;;

let WF_inv_image = prove
 (`!R:B->B->bool f:A->B. WF R ==> WF (inv_image R f)`,
  REWRITE_TAC[inv_image] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC WF_MEASURE_GEN THEN ASM_REWRITE_TAC[]);;

let WF_LEX_ALT = prove
 (`!R1:A->A->bool R2:B->B->bool.
     WF R1 /\ WF R2 ==> WF (R1 LEX R2)`,
  REWRITE_TAC[LEX] THEN MATCH_ACCEPT_TAC WF_LEX);;

let MEM_list_size = prove
 (`!f:A->num x l. MEM x l ==> f x < list_size f l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; list_size] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let sum_measure = new_recursive_definition sum_RECURSION
  `(sum_measure (f:A->num) (g:B->num) (INL a) = f a) /\
   (sum_measure f g (INR b) = g b)`;;

let DIV2 = new_definition
  `DIV2 n = n DIV 2`;;

let DIV2_LT = prove
 (`!n. ~(n = 0) ==> DIV2 n < n`,
  GEN_TAC THEN REWRITE_TAC[DIV2] THEN
  MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN ARITH_TAC);;

let list_size_DROP = prove
 (`!f:A->num l k. list_size f (DROP k l) <= list_size f l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[DROP; list_size; LE_REFL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[list_size; LE_REFL] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `list_size (f:A->num) t` THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_ACCEPT_TAC; ARITH_TAC]);;

let list_size_TAKE = prove
 (`!f:A->num l k. list_size f (TAKE k l) <= list_size f l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TAKE; list_size; LE_REFL; LE_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[list_size; LE_0] THEN
  ASM_SIMP_TAC[LE_ADD_LCANCEL] THEN ASM_ARITH_TAC);;

(* the length of a part of a list is not larger than the length
   of the list (bvl_handle's compile halves one) *)

let LENGTH_TAKE_LE = prove
 (`!l:A list k. LENGTH (TAKE k l) <= LENGTH l`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[TAKE; LENGTH; LE_REFL; LE_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH; LE_0] THEN
  ASM_SIMP_TAC[LE_SUC] THEN ASM_ARITH_TAC);;

let LENGTH_DROP_LE = prove
 (`!l:A list k. LENGTH (DROP k l) <= LENGTH l`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[DROP; LENGTH; LE_REFL; LE_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH; LE_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k - 1`) THEN ARITH_TAC);;

(* the length of the list that a DROP gives, which says more
   than LENGTH_DROP_LE (word_to_stack's word_list drops a part
   that is not empty), and the size of a list of things whose
   size is 0, which is its length *)

let LENGTH_DROP = prove
 (`!l:A list k. LENGTH (DROP k l) = LENGTH l - k`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[DROP; LENGTH] THENL
   [ARITH_TAC;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH] THENL
     [ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `k - 1`) THEN ASM_ARITH_TAC]]);;

let list_size_LENGTH = prove
 (`!l:A list. list_size (\x. 0) l = LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[list_size; LENGTH] THEN
  ARITH_TAC);;

(* HOL4's LOG2, from logrootTheory *)

let LOG2 = define
  `LOG2 n = if n < 2 then 0 else SUC (LOG2 (n DIV 2))`;;

(* the facts about division that termination proofs need; HOL Light
   has DIV_LE and MOD_LE already *)

let DIV_LT_SELF = prove
 (`!m k. ~(m = 0) /\ 2 <= k ==> m DIV k < m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:num`] DIVISION) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= k ==> ~(k = 0)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m DIV k * 2 <= m DIV k * k` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[];
    ASM_ARITH_TAC]);;

let MOD_LT_SELF = prove
 (`!m k. ~(k = 0) ==> m MOD k < k`,
  MESON_TAC[DIVISION]);;

(* the element at a position of a list is smaller than the list *)

let EL_list_size = prove
 (`!(f:A->num) l i. i < LENGTH l ==> f (EL i l) < list_size f l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN
  REWRITE_TAC[EL; HD; TL; list_size; LENGTH; LT_SUC; LT_0] THENL
   [ARITH_TAC;
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ARITH_TAC]);;

(* the first element of a member of a ZIP is a member of the
   first list; for the second element the lists have to be of the
   same length, because ZIP of HOL Light takes the elements of
   the second list with HD and TL *)

let MEM_ZIP_FST = prove
 (`!(f:A->num) (x:A) (y:B) xs ys.
     MEM (x,y) (ZIP xs ys) ==> f x < list_size f xs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ZIP_DEF; MEM; list_size] THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `FST:A#B->A`) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    ARITH_TAC]);;

let MEM_ZIP_SND = prove
 (`!(f:B->num) (x:A) (y:B) xs ys.
     MEM (x,y) (ZIP xs ys) /\ LENGTH xs = LENGTH ys
     ==> f y < list_size f ys`,
  REPLICATE_TAC 3 GEN_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[ZIP_DEF; MEM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `l:A list`] THEN DISCH_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [REWRITE_TAC[LENGTH; NOT_SUC]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `m:B list`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ZIP_DEF; MEM; HD; TL; LENGTH; SUC_INJ; list_size;
              PAIR_EQ] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `m:B list`) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let MEM_list_size_ALT = prove
 (`!(x:A) l. MEM x l ==> !f:A->num. f x < list_size f l`,
  MESON_TAC[MEM_list_size]);;

let list_size_APPEND = prove
 (`!f:A->num l1 l2.
     list_size f (APPEND l1 l2) = list_size f l1 + list_size f l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; list_size] THEN ARITH_TAC);;

let list_size_REVERSE = prove
 (`!f:A->num l. list_size f (REVERSE l) = list_size f l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[REVERSE; list_size; list_size_APPEND] THEN
    ARITH_TAC);;

(* ------------------------------------------------------------------ *)
(* HOL4's integer division and modulus (integerTheory). HOL Light has *)
(* div                                                                *)
(* and rem on the integers, but those are the Euclidean ones (with a  *)
(* nonnegative remainder), while HOL4's / and % round towards negative*)
(* infinity. HOL4 leaves i / j and i % j unspecified for j = 0; the   *)
(* port                                                               *)
(* takes the value that the HOL4 formula gives there.                 *)
(* ------------------------------------------------------------------ *)

let int_div = new_definition
  `int_div (i:int) (j:int) =
     (if &0 < j then
        (if &0 <= i then &(num_of_int i DIV num_of_int j)
         else --(&(num_of_int(--i) DIV num_of_int j)) +
              (if num_of_int(--i) MOD num_of_int j = 0
               then &0 else --(&1)))
      else
        (if &0 <= i
         then --(&(num_of_int i DIV num_of_int(--j))) +
              (if num_of_int i MOD num_of_int(--j) = 0
               then &0 else --(&1))
         else &(num_of_int(--i) DIV num_of_int(--j)))):int`;;

(* HOL Light's int_mod is the congruence relation of the integers, so
   the port renames HOL4's int_mod, the way it renames the CakeML
   names that clash with a HOL Light name *)

let integer_int_mod = new_definition
  `integer_int_mod (i:int) (j:int) = i - int_div i j * j`;;

overload_interface("/",`int_div:int->int->int`);;

parse_as_infix("%",(22,"left"));;
override_interface("%",`integer_int_mod:int->int->int`);;

(* the HOL4 theorems that say that / and % on the nonnegative integers
   are DIV and MOD (INT_DIV and INT_MOD of integerTheory) *)

let INT_DIV_NUM = prove
 (`!m n. ~(n = 0) ==> &m / &n = &(m DIV n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_div] THEN
  ASM_SIMP_TAC[INT_OF_NUM_LT; INT_POS; NUM_OF_INT_OF_NUM;
               ARITH_RULE `~(n = 0) ==> 0 < n`]);;

let INT_MOD_NUM = prove
 (`!m n. ~(n = 0) ==> &m % &n = &(m MOD n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[integer_int_mod; INT_DIV_NUM; INT_OF_NUM_MUL] THEN
  MP_TAC(SPECL [`m:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

(* HOL4's SEG of rich_listTheory: HOL4 specifies it by its equations
   and leaves it underspecified where they do not apply; the port
   takes the witness that HOL4's existence proof uses *)

let SEG = new_definition
  `SEG m k (l:A list) = TAKE m (DROP k l)`;;

(* HOL4's function update of combinTheory, which it writes
   (a =+ b) f *)

let UPDATE = new_definition
  `UPDATE a (b:B) = \(f:A->B) c. if a = c then b else f c`;;

parse_as_infix("=+",(23,"right"));;
override_interface("=+",`UPDATE:A->B->(A->B)->A->B`);;

(* HOL4's LEAST is HOL Light's binder minimal, which the port
   writes: minimal n. P n *)

(* HOL4's ## of pairTheory, the map of a pair *)

let PAIR_MAP = new_definition
  `PAIR_MAP (f:A->C) (g:B->D) p = (f (FST p),g (SND p))`;;

parse_as_infix("##",(20,"right"));;
override_interface("##",`PAIR_MAP:(A->C)->(B->D)->A#B->C#D`);;

(* ------------------------------------------------------------------ *)
(* HOL4's OLEAST (WhileTheory): the least number that satisfies the
   predicate when there is one *)

let OLEAST = new_definition
  `OLEAST (P:num->bool) =
     if ?n. P n then SOME ((minimal) P) else NONE`;;

(* HOL4's left inverse of an injection (pred_setTheory): the one
   that LINV_OPT gives where there is one *)

let LINV_OPT = new_definition
  `LINV_OPT (f:A->B) s y =
   if y IN IMAGE f s then SOME (@x. x IN s /\ f x = y) else NONE`;;

let LINV = new_definition
  `LINV (f:A->B) s y = THE (LINV_OPT f s y)`;;

(* HOL4's marker that a tactic puts on an abbreviation
   (markerTheory), which stack_to_labProof's contain states *)

let abbrev_def = new_definition
  `Abbrev (x:bool) <=> x`;;

(* HOL4's restricted quantifiers (boolTheory) *)

let RES_FORALL = new_definition
  `RES_FORALL p (m:A->bool) <=> !x. x IN p ==> m x`;;

let RES_EXISTS = new_definition
  `RES_EXISTS p (m:A->bool) <=> ?x. x IN p /\ m x`;;

(* HOL4's LEAST_INT (integerTheory) and the floor and the ceiling of a*)
(* real number as an integer (intrealTheory).                         *)
(* ------------------------------------------------------------------ *)

let LEAST_INT = new_definition
  `LEAST_INT (P:int->bool) = (@i. P i /\ (!j. j < i ==> ~P j))`;;

let INT_FLOOR = new_definition
  `INT_FLOOR x = LEAST_INT (\i. x < real_of_int (i + &1))`;;

let INT_CEILING = new_definition
  `INT_CEILING x = LEAST_INT (\i. x <= real_of_int i)`;;

(* ------------------------------------------------------------------ *)
(* HOL Light's machinery for the admissibility of a recursion knows   *)
(* MAP                                                                *)
(* but not ALL, EX or a bounded quantifier, so a definition that      *)
(* recurses                                                           *)
(* under those is made with the right hand side rewritten with these  *)
(* lemmas, and then the definition as it was given is derived from it.*)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* Three more functions of HOL4's list and string theories.           *)
(* ------------------------------------------------------------------ *)

let oHD = new_recursive_definition list_RECURSION
  `(oHD [] = (NONE:A option)) /\
   (oHD (CONS (h:A) t) = SOME h)`;;

let MAX_LIST = new_recursive_definition list_RECURSION
  `(MAX_LIST [] = 0) /\
   (MAX_LIST (CONS h t) = MAX h (MAX_LIST t))`;;

(* HOL4's splitAtPki of listTheory, which parmove's fstep uses *)

let splitAtPki = new_recursive_definition list_RECURSION
  `(splitAtPki P k [] = k [] []) /\
   (splitAtPki P k (CONS h t) =
      if P 0 h then k [] (CONS h t)
      else splitAtPki (P o SUC) (\p s. k (CONS h p) s) t)`;;

let isHexDigit = new_definition
  `isHexDigit c <=>
     ORD c >= 48 /\ ORD c <= 57 \/
     ORD c >= 97 /\ ORD c <= 102 \/
     ORD c >= 65 /\ ORD c <= 70`;;

let ALL_MAPIFY = prove
 (`!f:A->bool l. ALL f l <=> ITLIST (\b a. b /\ a) (MAP f l) T`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[ALL; MAP; ITLIST]);;

let EX_MAPIFY = prove
 (`!f:A->bool l. EX f l <=> ITLIST (\b a. b \/ a) (MAP f l) F`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[EX; MAP; ITLIST]);;


(* MAP3 and dropWhile of listTheory *)

let MAP3 = define
  `(MAP3 (f:A->B->C->D) (CONS h1 t1) (CONS h2 t2) (CONS h3 t3) =
      CONS (f h1 h2 h3) (MAP3 f t1 t2 t3)) /\
   (MAP3 f [] ys zs = []) /\
   (MAP3 f (CONS x xs) [] zs = []) /\
   (MAP3 f (CONS x xs) (CONS y ys) [] = [])`;;

let dropWhile = new_recursive_definition list_RECURSION
  `(dropWhile P ([]:A list) = []) /\
   (dropWhile P (CONS h t) = if P h then dropWhile P t else CONS h t)`;;

(* ADELKEY of alistTheory: an association list without a key *)

let ADELKEY = new_definition
  `ADELKEY (k:A) (alist:(A#B)list) = FILTER (\p. ~(FST p = k)) alist`;;

(* Case of markerTheory marks a case of a proof, and contify of
   cpsTheory hands a value to a continuation *)

let marker_Case = new_definition
  `Case (X:A) <=> T`;;

let contify = new_definition
  `contify (k:A->B) v = k v`;;

(* the other digit of HOL4's numerals, which HOL4 computes some
   statements with (asmProps' all_pcs) *)

let BIT2 = new_definition
  `BIT2 n = 2 * n + 2`;;
