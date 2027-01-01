(* what cv_trans makes of functions of lists and of sparse trees: the
   definitions as HOL4 prints them *)

let cv_lookup_def = new_specification ["cv_lookup"] (prove
 (`?(cv_lookup':cv->cv->cv). !(cv_k:cv) (cv_v:cv). cv_lookup' cv_k cv_v = cv_if
   (cv_ispair cv_v) (cv_if (cv_lt (cv_Num 1) (cv_fst cv_v)) (cv_if (cv_lt
   (cv_Num 2) (cv_fst cv_v)) (cv_if (cv_lt (cv_Num 0) cv_k) (cv_lookup' (cv_div
   (cv_sub cv_k (cv_Num 1)) (cv_Num 2)) (cv_if (cv_sub (cv_Num 1) (cv_mod cv_k
   (cv_Num 2))) (cv_fst (cv_snd cv_v)) (cv_snd (cv_snd (cv_snd cv_v)))))
   (cv_Pair (cv_Num 1) (cv_fst (cv_snd (cv_snd cv_v))))) (cv_if (cv_lt (cv_Num
   0) cv_k) (cv_lookup' (cv_div (cv_sub cv_k (cv_Num 1)) (cv_Num 2)) (cv_if
   (cv_sub (cv_Num 1) (cv_mod cv_k (cv_Num 2))) (cv_fst (cv_snd cv_v)) (cv_snd
   (cv_snd cv_v)))) (cv_Num 0))) (cv_if (cv_lt (cv_Num 0) cv_k) (cv_Num 0)
   (cv_Pair (cv_Num 1) (cv_snd cv_v)))) (cv_Num 0)`,
  CHEAT_TAC));;

let cv_REV_def = new_specification ["cv_REV"] (prove
 (`?(cv_REV':cv->cv->cv). !(cv_v:cv) (cv_acc:cv). cv_REV' cv_v cv_acc = cv_if
   (cv_ispair cv_v) (cv_REV' (cv_snd cv_v) (cv_Pair (cv_fst cv_v) cv_acc))
   cv_acc`,
  CHEAT_TAC));;

let cv_REVERSE_def = new_definition
  `cv_REVERSE cv_L = cv_REV cv_L (cv_Num 0)`;;

let cv_ALOOKUP_def = new_specification ["cv_ALOOKUP"] (prove
 (`?(cv_ALOOKUP':cv->cv->cv). !(cv_v:cv) (cv_q:cv). cv_ALOOKUP' cv_v cv_q =
   cv_if (cv_ispair cv_v) (cv_if (cv_ispair (cv_fst cv_v)) (cv_if (cv_eq
   (cv_fst (cv_fst cv_v)) cv_q) (cv_Pair (cv_Num 1) (cv_snd (cv_fst cv_v)))
   (cv_ALOOKUP' (cv_snd cv_v) cv_q)) (cv_Num 0)) (cv_Num 0)`,
  CHEAT_TAC));;

let cv_DROP_def = new_specification ["cv_DROP"] (prove
 (`?(cv_DROP':cv->cv->cv). !(cv_n:cv) (cv_v:cv). cv_DROP' cv_n cv_v = cv_if
   (cv_ispair cv_v) (cv_if (cv_lt (cv_Num 0) cv_n) (cv_DROP' (cv_sub cv_n
   (cv_Num 1)) (cv_snd cv_v)) (cv_Pair (cv_fst cv_v) (cv_snd cv_v)))
   (cv_Num 0)`,
  CHEAT_TAC));;

let cv_FRONT_def = new_specification ["cv_FRONT"] (prove
 (`?(cv_FRONT':cv->cv). !(cv_v:cv). cv_FRONT' cv_v = cv_if (cv_ispair cv_v)
   (cv_if (cv_ispair (cv_snd cv_v)) (cv_Pair (cv_fst cv_v) (cv_FRONT' (cv_snd
   cv_v))) (cv_Num 0)) (cv_Num 0)`,
  CHEAT_TAC));;

let cv_LAST_def = new_specification ["cv_LAST"] (prove
 (`?(cv_LAST':cv->cv). !(cv_v:cv). cv_LAST' cv_v = cv_if (cv_ispair cv_v)
   (cv_if (cv_ispair (cv_snd cv_v)) (cv_LAST' (cv_snd cv_v)) (cv_fst cv_v))
   (cv_Num 0)`,
  CHEAT_TAC));;

let cv_LEN_def = new_specification ["cv_LEN"] (prove
 (`?(cv_LEN':cv->cv->cv). !(cv_v:cv) (cv_n:cv). cv_LEN' cv_v cv_n = cv_if
   (cv_ispair cv_v) (cv_LEN' (cv_snd cv_v) (cv_add cv_n (cv_Num 1))) cv_n`,
  CHEAT_TAC));;

let cv_LENGTH_def = new_definition
  `cv_LENGTH cv_L = cv_LEN cv_L (cv_Num 0)`;;

let cv_TAKE_def = new_specification ["cv_TAKE"] (prove
 (`?(cv_TAKE':cv->cv->cv). !(cv_v:cv) (cv_n:cv). cv_TAKE' cv_n cv_v = cv_if
   (cv_ispair cv_v) (cv_if (cv_lt (cv_Num 0) cv_n) (cv_Pair (cv_fst cv_v)
   (cv_TAKE' (cv_sub cv_n (cv_Num 1)) (cv_snd cv_v))) (cv_Num 0)) (cv_Num 0)`,
  CHEAT_TAC));;

let cv_insert_def = new_specification ["cv_insert"] (prove
 (`?(cv_insert':cv->cv->cv->cv). !(cv_v:cv) (cv_k:cv) (cv_a:cv). cv_insert'
   cv_k cv_a cv_v = cv_if (cv_ispair cv_v) (cv_if (cv_lt (cv_Num 1) (cv_fst
   cv_v)) (cv_if (cv_lt (cv_Num 2) (cv_fst cv_v)) (cv_if (cv_lt (cv_Num 0)
   cv_k) (cv_if (cv_sub (cv_Num 1) (cv_mod cv_k (cv_Num 2))) (cv_Pair (cv_Num
   3) (cv_Pair (cv_insert' (cv_div (cv_sub cv_k (cv_Num 1)) (cv_Num 2)) cv_a
   (cv_fst (cv_snd cv_v))) (cv_Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_snd
   (cv_snd (cv_snd cv_v)))))) (cv_Pair (cv_Num 3) (cv_Pair (cv_fst (cv_snd
   cv_v)) (cv_Pair (cv_fst (cv_snd (cv_snd cv_v))) (cv_insert' (cv_div (cv_sub
   cv_k (cv_Num 1)) (cv_Num 2)) cv_a (cv_snd (cv_snd (cv_snd cv_v))))))))
   (cv_Pair (cv_Num 3) (cv_Pair (cv_fst (cv_snd cv_v)) (cv_Pair cv_a (cv_snd
   (cv_snd (cv_snd cv_v))))))) (cv_if (cv_lt (cv_Num 0) cv_k) (cv_if (cv_sub
   (cv_Num 1) (cv_mod cv_k (cv_Num 2))) (cv_Pair (cv_Num 2) (cv_Pair
   (cv_insert' (cv_div (cv_sub cv_k (cv_Num 1)) (cv_Num 2)) cv_a (cv_fst
   (cv_snd cv_v))) (cv_snd (cv_snd cv_v)))) (cv_Pair (cv_Num 2) (cv_Pair
   (cv_fst (cv_snd cv_v)) (cv_insert' (cv_div (cv_sub cv_k (cv_Num 1)) (cv_Num
   2)) cv_a (cv_snd (cv_snd cv_v)))))) (cv_Pair (cv_Num 3) (cv_Pair (cv_fst
   (cv_snd cv_v)) (cv_Pair cv_a (cv_snd (cv_snd cv_v))))))) (cv_if (cv_lt
   (cv_Num 0) cv_k) (cv_if (cv_sub (cv_Num 1) (cv_mod cv_k (cv_Num 2)))
   (cv_Pair (cv_Num 3) (cv_Pair (cv_insert' (cv_div (cv_sub cv_k (cv_Num 1))
   (cv_Num 2)) cv_a (cv_Num 0)) (cv_Pair (cv_snd cv_v) (cv_Num 0)))) (cv_Pair
   (cv_Num 3) (cv_Pair (cv_Num 0) (cv_Pair (cv_snd cv_v) (cv_insert' (cv_div
   (cv_sub cv_k (cv_Num 1)) (cv_Num 2)) cv_a (cv_Num 0)))))) (cv_Pair (cv_Num
   1) cv_a))) (cv_if (cv_lt (cv_Num 0) cv_k) (cv_if (cv_sub (cv_Num 1) (cv_mod
   cv_k (cv_Num 2))) (cv_Pair (cv_Num 2) (cv_Pair (cv_insert' (cv_div (cv_sub
   cv_k (cv_Num 1)) (cv_Num 2)) cv_a (cv_Num 0)) (cv_Num 0))) (cv_Pair (cv_Num
   2) (cv_Pair (cv_Num 0) (cv_insert' (cv_div (cv_sub cv_k (cv_Num 1)) (cv_Num
   2)) cv_a (cv_Num 0))))) (cv_Pair (cv_Num 1) cv_a))`,
  CHEAT_TAC));;

(* what the translator proves of every function (cv_repScript.sml) *)

let cv_rep_def = new_definition
  `cv_rep pre_cond (cv_tm:cv) (from_fun:'a->cv) hol_tm <=>
     pre_cond ==>
     from_fun hol_tm = cv_tm`;;
