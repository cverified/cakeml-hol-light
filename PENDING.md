# What the port does not have yet

Every file of the port loads as an abstract, and every statement in
it is read by HOL Light (2027-01-01).  This file says what is not in
it, and where it deviates from HOL4 on purpose.  The numbers are of
`CAKE_ALL=1 CAKE_KINDS=1 python3 -I tools/coverage.py`:

| | in the sources | in the port |
|---|---|---|
| definitions, datatypes, inductive relations | 6,691 | 6,691 |
| theorems | 15,576 | 15,224 |

## Theorems with a pointer instead of a statement

There are 352 of them, each with a comment that names it and points at
the HOL4 source:

| | a pointer |
|---|---|
| `ThmValue` (the value of an ML expression) | 172 |
| a theorem that ML code states (`Q.prove`) | 177 |
| `Theorem` | 3 |

In each of them HOL4 *computes* the statement, so the source has no
text to read off.  The port can get such a statement in two ways:
`tools/derive.py` does the computation that the ML does, and
`tools/hol4/values.py` takes the statement from HOL4 itself, for a
theory that is built and printed in `hol4-build/`.  What is left is in
theories that have not been printed, or is a theorem that HOL4 does
not store.

## Constants without a value

`cake_declare` introduces a constant of which nothing is known (it is
an implicit definition and no axiom).  There are about 600:

- **what HOL4's translator makes** (most of them): the code of a
  translated function, the environments and states that its modules
  build (`..._v`, `..._env`, `..._st`), and the side conditions
  (`..._side`, `..._pre`).  HOL4 computes their values with ML;
- **what the decompiler makes** for the Silver system calls
  (`ag32_ffi_codeProof`, `..._decomp`);
- **the code that the bootstrap computes** (`<target>Bootstrap_code`,
  `_data`, `_info`): the compiler applied to itself;
- **the machine models**: see below.

Nothing can be proved about the value of any of these, so the theorems
that need one wait for it.

## The machine models

The models of x64, ARMv8, ARMv7, MIPS, RISC-V and Silver are files
that L3 generated, and they build their types and functions with the
ML of HOL4's `Import`.  `tools/l3model.py` reads the types out of
those files, so the port has all the datatypes and records of the
five, in `ml/lib/<model>.ml`; `ml/lib/ag32.ml` is written by hand.
The small functions that CakeML uses are defined there as well.  The
encoder, the decoder and the step function of each are **declared
without a value**.

The six `<target>_target` theories stand on this and are ported in
full: the encoders and configurations of CakeML are real definitions.

## Checks

A statement that reads need not say what HOL4 says.  Two checks
compare the two, for the theories that HOL4 has printed:

- `tools/bin/samecheck` reads HOL4's print of every statement into the
  session of an abstract and compares the terms;
- `tools/strayfree.py` lists the free names of a theorem that are not
  variables in HOL4's statement.

The functions `raise_...` and `handle_...` of a state monad are more
general than HOL4's: HOL4 makes them for one type of state, and the
port for any (`linear_scan` uses those of `reg_alloc` at its own).

## Why the per-file overload scope stays

`ml/lib/theorem.ml` gives every file the interface of its own
ancestry: `cake_theory` takes out the overloads of every theory
the source cannot see and `unhide_overloads` puts them back at
the end of the file.  That is bookkeeping -- four refs, two
restore paths, and a recovery call that `tools/mkdriver.py` and
`tools/bin/checkseq` inject after every file in case the file
died before its own -- and the obvious thought is that the port
no longer needs it: names are resolved at conversion time, so
the port writes `sptree_lookup` and `bvlSem_evaluate` and not a
bare name that an interface has to decide.

That is true of the words and false of the symbols, and the
statement that settles it is `mlstring_lt_antisym`:

```
let mlstring_lt_antisym = prove
 (`!s t. ~(s < t /\ t < s)`,
```

HOL4 writes `¬(s < t ∧ t < s)` there and means `mlstring_lt`,
because `mlstringScript.sml` overloads `<` four lines above it.
Nothing in the statement says a type.  The port writes the same
`<`, because `<` is an infix HOL Light has and the printer
writes HOL Light's infix for it -- so what the statement means
is whatever the interface says, and it means `mlstring_lt` only
because `hol4_overload` put that pair in **front** of the
interface and the scope keeps it out of every later file.

So the two halves hold each other up:

- registering those pairs at the back (`hol4_overload_last`)
  would let the file's own statements fall through to HOL
  Light's `<` on numbers -- silently, because a statement of two
  unconstrained variables typechecks either way;
- registering them at the front without the scope would let
  `mlstring_lt` take every later unconstrained `<` in the port.

Six registrations in three files are all that is scoped
(`mlstring`'s four comparisons, `data_space`'s `num_size`,
`clos_knownProps`'s `◁`); the rest of the interface is the
library layer's, which `cake_library` puts in every scope.  But
six is not zero, and the way to be rid of the machinery is to
resolve those six at conversion time as well -- to write
`mlstring_lt s t` where the source writes `s < t` -- which is a
decision about how the port reads, not a simplification to make
on the way past.

## Definitions whose form deviates from HOL4's

Three of them are definitions whose value HOL4 computes with ML
code (`EVAL` or `type_of`) and states as the value it finds.  The
port states the expression that HOL4 evaluates, which is provably
the same value; `REPLACE` in `tools/overrides.py` has the text.
(To compute the value in HOL Light instead, the call by value
machinery of `compute.ml` of the HOL Light distribution, which is
a translation of HOL4's `computeLib`, and the fuller version at
https://github.com/hol-light-family/compute-hol-light are what to
use; nothing of the first pass evaluates anything.)

| definition | what the port says |
|---|---|
| `infer$start_type_id` | `ITLIST MAX (Tlist_num :: Tbool_num :: prim_type_nums) 0 + 1` |
| `infer$err_var` (a `Type`) | `tenv_abbrev`, the type of the `t` field of a `type_env` |
| `mlint$exp_tm` (the value that `num_to_chars` divides by) | `10 EXP exp_for_dec_enc` |
| `data_to_word$AnyArith_call_tree` | `full_call_graph AnyArith_location (fromAList (stubs (:1) ...))`, the call graph of the bignum stubs for a configuration with `call_empty_ffi` and `has_longdiv` false |
| `data_to_wordProof$stubs_fst` | `MAP FST (data_to_word_stubs (:1) ARB)`, the names of the bignum stubs (HOL4's `EVAL` computes the list, in which the type of the stubs and the configuration are free) |

One definition of `compiler` and the five `<target>_export` have
a body that HOL4 builds with ML code of the source file, which
the port writes out instead:

| definition | what HOL4 does |
|---|---|
| `compiler$help_string` | the text of the `--help` quotation at the head of the source without its first line.  The port makes the term of the text with `mk_string`, because the text has a backquote in it |
| `export_x64$x64_export` and the four other `<target>_export` of a target with an FFI block | the FFI block of the assembly, the Windows one and the entry point code are ML values of the source, each the `EVAL` of a term that the ML code before it builds; the port writes the term that HOL4 evaluates (`tools/hol4.py` reads both terms of the binding that gives the value for the two values of the flag) |

One definition cannot be ported as it stands, because its value
is the one of the machine that built the theory:

| definition | what HOL4 does |
|---|---|
| `compiler$current_build_info_str` | `EVAL` of a string that holds the git commit of CakeML, the one of HOL4, the version of PolyML and the time of the build.  The port states the expression that HOL4 evaluates, with the three versions absent (`NONE`) and the date the empty string |

In HOL4's `AnyArith_call_tree` the type of the stubs and the other
fields of the configuration are free, and `EVAL` computes a value
that has neither in it, so the value does not depend on them; the
port instantiates the type with `:1` and the configuration with
`ARB`, which is therefore the same call graph.

The deep embedding of the bignum routines
(`word_bignum$mc_iop_code` and the ten others) is built by the
port, as HOL4 builds it: `to_deep` of `word_bignumScript.sml`
runs the shallow definitions of `mc_multiword` through a
translator written in the ML of that source, which the port has
in OCaml (`tools/word_bignum_todeep.ml`, which `ML_PORTED` of
`tools/overrides.py` writes where the source has its ML).  The
shallow definitions themselves are made the way HOL4 makes them
as well: each is the `SHORT_TAILREC` of a step function
(`ml/lib/mc_tailrec.ml`, the counterpart of HOL4's
`mc_tailrecLib`), and the equation that unfolds it, which HOL4
proves there, is assumed -- 132 of the assumed theorems of the
port are these.

The configuration of the backend for a target is data, and is a
definition of the port, in the file that HOL4 has it in: the six
`compiler/backend/<target>/<target>_configScript.sml` are ported
(`<target>_names`, the register names, and
`<target>_backend_config`, the configuration of the eight passes),
and they need nothing of the machine model.  HOL4 writes the
configurations of `clos_to_bvl`, `bvl_to_bvi`, `data_to_word`,
`word_to_word`, `word_to_stack`, `stack_to_lab` and
`lab_to_target` into it with the ML code of the file, and the port
states the expression that this ML code evaluates, as it does
everywhere else (`tools/hol4.py` reads the quotation of a binding
whose ML reads it, `rconc (EVAL ...)` as well as `eval ...`).
The theory that exports the code of a target needs only `export`,
which the port has, so `<target>_export` is a definition of the
port as well.

Four constants of the triangular unification algorithm are
defined by the graph of their equation, because HOL4 defines
them with a schema (`xDefineSchema`, for `vwalk` and `walkstar`)
or with `new_specification` out of a theorem about a tail
recursive version (`unify`): the equation holds under the
hypothesis that the substitution is wellfounded (`wfs s`), and
the recursion terminates only then.  The port states the graph
of the equation as an inductive relation and takes a value of
it (`vwalk s v = @r. VWALKR s v r`), which adds no axiom; HOL4's
equation is a theorem of the second pass.  (`unifDef$oc` is a
`Hol_reln` in HOL4 already, and is ported as it stands.)

Four more constants are declared, for the same reason: the step
functions of the tail recursive versions of the unification
algorithm, which HOL4 builds with the ML code of the source
(`tcallify_th` of `tcallUnifLib` turns the equation of a function
into the step function of a `TAILREC`).  The port cannot run that
code, so it declares `cvwalk_code`, `kcocwl_code`,
`kcwalkstarwl_code` and `cunify_code` with the type that the
`TAILREC` uses them at, and the seven definitions that use them
(`tcvwalk`, `tcwalk`, `tcocwl`, `tcwalkstarwl`, `tcwalkstar_p1`,
`tcwalkstar_p2` and `tcunify`) are ported as they stand.

One definition of the first pass is not ported, because HOL4
makes it from a theorem that the second pass has to prove first
(`new_specification` of a Skolem form):

| definition | what HOL4 does |
|---|---|
| `pegComplete$fFail` (`fFAIL1`, `fFAIL2`) | the Skolem functions of `peg_respects_firstSets`, which say where the parser fails on a token outside the first set.  Only the proofs of `pegComplete` use them |

One definition is proved to exist by hand, because HOL Light
cannot find the termination argument that HOL4 gives:

| definition | how |
|---|---|
| `misc$Lnext` | HOL4 proves the termination with the induction principle of `llistTheory`'s `eventually`; the port proves the existence of the function with `new_specification`, from the number of steps to the first tail that satisfies the predicate (`MINIMAL_SUC`, `eventually_LTL` and `LDROP_SUC` of `ml/lib/llist.ml`) |

Two definitions cost the port a run to work out, and cost it
nothing now: `bvi_let$compile` and `bvi_let$compile_sing`.  Their
`Let` clause compiles the body in an environment that the result
of the first recursive call builds, which reads like a nested
recursion -- and is not one as far as HOL Light is concerned,
because the measure of HOL4's relation is on the third argument
alone and that inner call sits in the first.  What they needed was
three things, and none of them a proof:

| what | why |
|---|---|
| `list_size f (BUTLAST l) <= list_size f l` and `~(l = []) ==> f (LAST l) <= list_size f l` in `cake_term_facts` | the `Let` clause recurses on the list without its last expression and on that last expression, and `ml/lib/define.ml` invites a ported file to add the facts that its own definitions ask for (`overrides.EXTRA_BEFORE` adds them, `EXTRA_AFTER` takes them back) |
| a budget of more than eight seconds | eight is what a definition of the port gets before it is assumed instead, and these two take about twenty each |
| the relation handed to `define_single` rather than to `cake_define_gen` (`overrides.DEFINE_REL`) | the chain of `cake_define_gen` tries eight strategies before the relation, one of them declares the constant and then fails, and `with Failure _ when not (declared ())` tries nothing after that -- so the relation never got its turn |

With the three in place `compiler/backend/bvi_let.ml` adds **no
axiom**: both constants come from `new_specification` and their
clauses are theorems.  It took a wrong diagnosis first, and that
one is in `PORTING-GUIDE.md` entry 17, because the way it went
wrong is the part worth keeping.
