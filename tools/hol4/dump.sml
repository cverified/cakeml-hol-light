(* dump.sml : print the statements of a HOL4 theory for the port
   to compare its own with.

   Used by tools/bin/hol4dump, in a HOL4 session.  A theorem is one
   line,

     <theory> TAB <name> TAB <kind> TAB <term>

   and a term is written as its structure and not as HOL4 prints
   it: every constant with its theory and its type, every variable
   with its type, so that nothing of it depends on the grammar.

     (C thy name ty)  (V name ty)  (A f x)  (L v body)

   and a datatype of the theory is a line of kind type, with its
   constructors, which a case constant does not name.

   A type is (v name) or (t thy name ty ...).  A name goes between
   double quotes, with the bytes that are no printing ASCII, the
   quote and the backslash as \ and three decimal digits. *)

structure CakeDump = struct
  open HolKernel

  fun esc s = "\"" ^ String.translate
    (fn c => if Char.isPrint c andalso c <> #"\"" andalso c <> #"\\"
             then str c
             else "\\" ^ StringCvt.padLeft #"0" 3
                           (Int.toString (Char.ord c))) s ^ "\""

  fun ty out t =
    if is_vartype t then
      (out "(v "; out (esc (dest_vartype t)); out ")")
    else let val {Thy,Tyop,Args} = dest_thy_type t in
      out "(t "; out Thy; out " "; out (esc Tyop);
      app (fn a => (out " "; ty out a)) Args; out ")" end

  fun tm out t =
    if is_var t then let val (n,a) = dest_var t in
      out "(V "; out (esc n); out " "; ty out a; out ")" end
    else if is_const t then
      let val {Thy,Name,Ty} = dest_thy_const t in
        out "(C "; out Thy; out " "; out (esc Name); out " ";
        ty out Ty; out ")" end
    else if is_comb t then let val (f,x) = dest_comb t in
      out "(A "; tm out f; out " "; tm out x; out ")" end
    else let val (v,b) = dest_abs t in
      out "(L "; tm out v; out " "; tm out b; out ")" end

  fun theory file thy = let
    val f = TextIO.openOut file
    fun out s = TextIO.output (f,s)
    fun one kind (n,th) =
      (out thy; out "\t"; out n; out "\t"; out kind; out "\t";
       tm out (list_mk_imp (hyp th, concl th)); out "\n")
    (* the constructors of a datatype, in their order, as a theorem
       that says nothing: type TAB "type" TAB (K thy name) ... *)
    fun tyinfo (n,_) = let
      val cs = TypeBasePure.constructors_of
                 (valOf (TypeBase.read {Thy = thy, Tyop = n}))
    in
      (out thy; out "\t"; out n; out "\ttype\t(K";
       app (fn c => let val {Thy,Name,...} = dest_thy_const c in
              out " (K "; out Thy; out " "; out (esc Name); out ")"
            end) cs; out ")\n")
    end handle _ => ()
  in
    app tyinfo (Theory.types thy);
    app (one "axiom") (DB.axioms thy);
    app (one "def") (DB.definitions thy);
    app (one "thm") (DB.theorems thy);
    TextIO.closeOut f
  end
end
