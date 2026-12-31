# Porting CakeML from HOL4 to HOL Light

## Goal

Port the CakeML formalization (verified compiler for a subset
of Standard ML, developed in HOL4) to HOL Light.

Scope: everything that is needed for the main correctness
theorem, which in HOL4 is `compilerProofTheory.compile_correct`
in `compiler/proofs/compilerProofScript.sml`.

The work has three phases:

1. _Phase one (done):_ **all** definitions (and type
   definitions) of the HOL4 sources in the dependency closure
   of the main correctness theorem.  No theorems, no proofs.
   "All of them" means all of them: this phase is only done when
   every `Datatype`, `Type`, `Overload`, `Definition` and
   `Inductive` of every ported source file has a HOL Light
   counterpart.  `tools/coverage.py` is what checks it, and the
   handful of blocks that are out are in `PENDING.md`, each with
   the reason.

2. _Phase two (done, but for `PENDING.md`):_ **everything else
   of the sources except the proofs** -- every `Theorem` (and
   `Triviality`, and the theorems that HOL4 binds to the value
   of an ML expression), with its statement and its name and its
   attributes, and every comment, in the order of the source.
   Every proof is `CHEAT_TAC`.

   The test of this phase is to read a HOL4 source and its port
   next to each other: they have to **clearly read "the same"**.
   Same blocks in the same order, same names, same statements,
   same comments in the same places; where HOL4 has `Proof ...
   QED` the port has a cheat, and that is the only difference
   that a reader should see.

   So phase two is where every _statement_ of CakeML is settled.
   That is worth doing before any proof, because a statement
   that changes afterwards throws its proof away, and because a
   statement that will not even typecheck is the one real test
   of whether phase one got the definitions, the types, the
   notation and the names right.

   Attributes (`[simp]`, `[compute]`, `[local]`,
   `[allow_rebind]`) are kept, because they are part of what the
   source says, but they are not load bearing: phase three does
   not replay HOL4's automation.

3. _Phase three (current):_ the proofs.  Every `CHEAT_TAC` of
   phases one and two is replaced by a real proof, until
   `length (axioms ())` is 3.  Then the port is done.

   **A statement is settled before its proof is written.**  That
   was the point of doing phase two first, and it still is the
   rule: a proof is written for a file whose statements are all
   in, because a statement that changes afterwards throws its
   proof away.  Phase two is in except for what `PENDING.md`
   says, so a file whose statements are all in may be proved;
   one that is still missing statements gets those first.

   **The proofs of phase three are written by hand.**  They are
   not a mechanical conversion of HOL4's tactics: the HOL4 proof
   is read, understood and then written as a HOL Light proof.
   Do not build a tactic translator.

   The one proof that is not written here is one **taken from
   LightCake**, the other HOL Light port of CakeML (`README.md`
   says how).  That is not a translation of a HOL4 tactic: it is
   a HOL Light proof already, written against a statement that
   HOL4 gave both ports, and what the import does is write this
   port's names into it.  Whether the two fit is not a matter of
   reading -- the statement is this port's and the proof is
   LightCake's -- so every one of them is **run** before it is
   kept, and the ones that do not go through are taken out again
   with the reason (`tools/lightcake/<theory>.nofill`).  A proof
   of LightCake's that rests on HOL4's tactic style is one this
   port does not take.

**In phases one and two proofs are irrelevant.**  Not "kept
short", irrelevant: no time goes on one.  HOL Light will not
make a recursive definition without a termination proof, so when
its machinery does not discharge the termination condition and
the condition is evidently true, it is assumed with `CHEAT_TAC`
and the definition is made.  Do not look for a measure, do not
prove a lemma to help one, do not spend a budget on one.  The
same holds for any other condition that stands between a source
definition and its HOL Light counterpart, and it holds for every
theorem of phase two: the statement is the work, the proof is a
cheat, and a cheat that another cheat depends on is fine.

## Ground rules

- The HOL4 sources are a _cloned release_ (tag `v3479`) of
  https://github.com/CakeML/cakeml in `cakeml-src/`.
  That directory is read-only reference material and is not
  part of this git repo (see `.gitignore`).
- The port is a source-level port, not an export/import: no file
  of it is made from what HOL4 prints.  HOL4 may be **run as a
  reference** (Freek, 2027-01-01), as long as it does not use
  excessive memory: to print a statement that HOL4 computes, and to
  check a statement of the port.  It is built in `hol4-build/`
  (untracked), at the commit that the CakeML release names.
- The HOL Light sources must be _as similar in style to the
  original CakeML sources as possible_: same directory layout,
  same file names (`fooScript.sml` becomes `foo.ml`), same
  order of the blocks, same names of constants and of theorems,
  and the original comments kept in place.
- The port is **read next to its HOL4 source and written in
  HOL Light**, and those two pull against each other.  Where
  they do: the _shape_ follows HOL4 -- the same blocks in the
  same order under the same names, so that the two files read
  side by side and it is plain what matches what -- and the
  _vocabulary_ follows HOL Light.  Where the two systems have
  one notion under two names, the port writes HOL Light's:
  `APPEND` not `STRCAT`, `CONS` not `::`, `ALL` not `EVERY`,
  `ALL2` not `LIST_REL`, `BUTLAST` not `FRONT`, `FLAT` not
  `CONCAT`, `ITER` not `FUNPOW`, `minimal` not `LEAST`,
  `set_of_list` not `LIST_TO_SET`, `UNIONS` not `BIGUNION`.
  `NAME_MAP` in `tools/overrides.py` is the whole list, and it
  is what the translation applies and what a hand-written proof
  follows too.  A HOL4 convention that HOL Light does not share
  does not come across to keep a name company: HOL4's case
  constants (`option_CASE`, `spt_CASE`) are how HOL4 writes a
  case split and HOL Light writes `match`, so the port writes
  `match`.  Notation goes the same way -- HOL Light has no `::`
  and no `++`, so neither has the port.

  What the port may **add** is support for a kind of reasoning
  HOL Light is thin on, so that it can say what HOL4 says: the
  induction theorem of a recursive definition is the big one,
  and `ml/lib/` is where such support lives.  That is not a
  licence to bring HOL4's names or HOL4's tactics across; it is
  the opposite, the thing that makes them unnecessary.
- A comment of a source is kept **unaltered**, whatever it is
  about -- a comment about HOL4 is a comment of the source and
  stays as it stands.  It is not reflowed and not shortened, so
  a line of one may be longer than 79 characters; `tools/lines.py`
  is the check, and what it has to report is no line over 79
  _outside_ a comment.  The one thing that is put right is a
  quote that OCaml would read as the start of a string.
- Every file of the port starts with a **preface**: a comment
  that says what the file is (a definition theory of CakeML, a
  proof theory and of which file, or a HOL4 library theory of
  which the port has what CakeML needs), how many definitions,
  datatypes and theorems its source has, and which files of the
  port need it.  It is at most **eight lines**, the empty line
  after it counted, and `tools/preface.py` writes it (after the
  port, because which files need a file is only known when every
  file has its `needs` lines).
- **No HOL4 code in the port.**  Not in a definition, not in a
  proof and not in a comment: no SML, no HOL4 tactic, no HOL4
  quotation, not even one line of it.  Where the port cannot say
  what the source says (the ML code of a source that builds a
  term, the tactic of a `Termination`, an `Overload` or a `Type`
  that the port expands), it puts a comment that **points at the
  HOL4 source** instead -- the file and the line range, or
  something more precise:

  ```
  (* HOL4 word_bignumScript.sml:243-389: the ML code that builds
     the deep embedding *)
  ```

  The port's own prose about what HOL4 does is not HOL4 code and
  stays.  The reference material is in `cakeml-src/`, which is
  always there to read; copying it into the port only makes two
  copies of it to keep in step.
- The HOL Light files must **load efficiently**.  A definition
  that takes minutes to process is a bug; fix it (or record the
  timing in a comment if there really is no alternative).
- Lines in `.ml` files are at most 79 characters.
- The port must not add **any axiom** _when the whole port is
  done_: `length (axioms())` has to be 3 then, the three axioms
  of HOL Light's kernel.  So in the end no `mk_thm`, no
  `new_axiom` and no cheat is left, and every definition goes
  through `new_definition`, `new_specification` or `define_type`.

  **Until phase three this rule is suspended, and so is the
  rule that nothing may depend on a cheat.**  A cheat is how
  phase one gets on with the next definition and how phase two
  gets on with the next statement.  What it costs is visible
  and counted the whole time: `ml/CHEATS.md` lists every one
  with the reason, and `length (axioms())` counts them.  There
  are four kinds, and the first three are the good ones.  Each of
  them says so where it stands, so a file is read for what it
  assumes and not only `ml/CHEATS.md`:

  - a _theorem of the source_ is assumed: its statement is
    stated, with its name, and `CHEAT_TAC` stands where HOL4's
    proof is.  This is what phase two does, and what phase
    three turns into a proof, one theorem at a time.
  - the _termination_ of a definition is assumed (a way whose
    name ends in `_cheat`), and the definition itself is made:
    the constant is introduced by `new_specification`, it has the
    right type, and its clauses are theorems.  One axiom, and
    everything after it can be ported as if the definition were
    there, because it is.
  - the _induction theorem_ of a definition is assumed, which is
    what happens when its termination is: the statement is read
    off the clauses either way and is right, but it rests on the
    same assumption the definition does.  One axiom, and the load
    says `foo_ind ASSUMED`.
  - the _definition_ is assumed (`assume_definition`, with the
    reason as its first argument), or the constant is declared
    without a value (`cake_declare`), because HOL Light cannot
    make the definition at all: the body has a type variable that
    the constant's type does not reflect, or it uses a constant
    that the port does not have.  These are the ones to work on,
    and they need a decision or a missing piece ported, not a
    proof.

  Paying the debt back is phase three, with HOL4's own proof (or
  its `Termination` tactic) to transliterate.

## Layout of this directory

- `CLAUDE.md`     this file
- `PLAN.md`       the plan of the current pass
- `PORTING-GUIDE.md`
                  the HOL4 idioms that cost work to port and what
                  the port does about each; **read it before writing
                  a proof, and add to it whenever an idiom takes
                  more than ten minutes to get right**
- `cakeml-src/`   the HOL4 CakeML release (reference, untracked)
- `tools/`        scripts for analysing the HOL4 sources and
                  for the translation
- `ml/`           the HOL Light port; mirrors the directory
                  structure of `cakeml-src/`
- `SESSIONS.md`   which tmux HOL Light sessions exist and what
                  has been loaded in them

## How to work: the abstract is the loop, the run is the audit

**Freek's instruction, 2026-11-16, and it overrides any habit of
loading the whole port to see whether a change worked:**

1. First make the abstracts work.
2. Then develop everything **using the abstracts**, not the real
   thing.
3. When that works, do a run.
4. When the run shows the abstract behaved differently from the
   real thing, **that is a bug in the abstract**: fix it, and go
   back to the abstracts until they work again.

A _run_ is a cold session that loads every file of `ml/` in
order and makes every definition for real: an hour and a half,
and over three hours once the scope is 445 theories.  An
_abstract_ (`tools/bin/abstract`, `tools/bin/abstractall`) makes
every constant and **assumes** its equations, skips every proof,
and takes about ten minutes.  `ml/lib/fast.ml` is what makes it
sound: the statements are the same terms either way.

So an abstract answers everything the statement work asks --
does the constant exist, with the right type, and does the
statement parse and typecheck against it -- which is what a
resolution failure, an unread statement and a bad name all are.
It does not answer whether a **termination** goes through, or
anything else that making a definition for real does and
assuming it does not.  That is the whole of what a run adds, and
it is why a run stays the audit and never the loop.

**Do not load the whole port to check a change.**  The loop is:
change `tools/overrides.py` (or the translation), port, load the
abstract, read the failures.  Ten minutes, not ninety.  A run
goes at the **end of a round**, and what it reports that the
abstract did not is a thing to fix in the abstract.

`tools/bin/tryfile` is the same idea for one file: the port it
stands on as an abstract, the file itself for real.

## What an abstract may do, and what it may not

**The standing goal, beside the `/goal` itself: an abstract is to
be as fast as possible while being as compatible as possible.  The
only difference in side effect it may have from a real load is in
kernel lists that the port never looks at.**  (Freek, 2026-11-16.)

Those two pull against each other and the order matters:
compatibility is the constraint, speed is what is maximised inside
it.  A faster abstract that diverges is worth nothing, because the
abstract *is* the measurement -- the loop reads its report and
believes it.  So no speed-up goes in until the same tree has been
loaded both ways and the two reports diffed.

**An abstract reproduces every side effect of a real load, with
the same statements, and proves nothing.**  Freek, 2026-11-16:
"the side effects should (apart from the state of some kernel
lists) be exactly the same", and "the distinctness and injectivity
theorems need to be stated, but the proofs don't need to be
given".

So for anything a file makes -- a definition, a datatype, an
inductive -- the abstract makes the constants and the types for
real, through the kernel, and *assumes* every theorem.  It also
fills every table a later file might read, because a statement of
the port may ask for one by name and OCaml will evaluate that even
where the proof it is part of is thrown away
(`REWRITE_TAC[distinctness "ordering"]`).

A statement that an abstract assumes is **harvested from a real
construction, not computed**.  HOL Light states and proves a
datatype's induction and recursion theorems together, and a
datatype that recurses through a list -- CakeML's expressions do
-- gets a statement about the list as well.  Harvesting makes the
abstract's theorem the run's theorem by construction;
`tools/harvest_datatypes.ml` and `tools/mkdatatypes.py` write
`ml/lib/datatypes.txt`, which `ml/lib/fast.ml` reads.

**The rule has been broken twice, both times silently**, and both
were found only by loading the same tree each way and diffing:

- `fast_definition` assumed a definition's equations as the file
  writes them, with no quantifier, where a real load closes every
  clause (`close_clause`).  Every theorem that HOL4 computes by
  specializing a definition then died in `dest_forall`.
- the datatype fake left HOL Light's `distinctness_store`,
  `injectivity_store` and `basic_rectype_net` empty, and ten
  statements of `ternaryComparisons`, `toto` and `sptree` were
  reported unread that a run reads.  The first fix called
  `extend_rectype_net`, which *proves* those two theorems -- the
  one thing an abstract must not do.

So the test of any change here is not a count.  It is the **same
list**: load the tree with the abstract and with a real
construction, and diff the statements each reports.

### Where an abstract's time goes (measured, 492 files)

| | wall | unread |
|---|---|---|
| file at a time, as `tools/bin/abstract` ran it | ~2850 s | |
| one `loadt` of a generated driver, datatypes real | 2564 s | 364 |
| the same, datatypes assumed, the stores left empty | 2011 s | 374 |
| the same, with the stores filled | 2212 s | **364, the same list** |

The third row is what the two broken fakes above cost.  The fourth
is the comparison that the table had to pass and now has (2026-11-16,
492 files each way): not the count but the **list**, and the two
reports differ in nothing but HOL Light's type variable counter
(`?210600` against `?210035`), which is a kernel counter and one of
the lists the port never looks at.  So `ml/lib/datatypes.txt` is
checked, and it is worth 11% of an abstract.

`tools/bin/absfast` is the loop with all of that in it: the whole
port as one `loadt`, the datatypes assumed, and the same two
reports as `tools/bin/abstractall`.  Measured end to end,
2026-11-17: **33 minutes**, against the 47.5 of a file at a time.

It refuses to report a load that did not happen.  Twice it came
back in two minutes with "492 files, 0 with a failure, 0 unread
statements": `repl-step` reads the pane until a prompt, and a
fresh clone can show the prompt it came up with before the output
of the command reaches the fifo, so the step that loads
`ml/lib/fast.ml` returns with the file still loading.  A longer
timeout cannot fix a step that returns too *early*.  So the
driver is sent only after a probe the session can answer when it
is free, and no report is printed at all when the load took less
than ten minutes.

**Where the port stands, 2026-11-17, measured this way:** 492
files, **46 that fail to load**, **330 statements** HOL Light
cannot read, and 2 `PORT FAILED` blocks in 2 files.  It began the
night at 106, 364 and 17.

97% of an abstract is HOL Light parsing and typechecking the
15,000 statements and making the assumed definitions.  The shell
is 2.5%; `tools/mkdriver.py` writes all 492 instrumented copies in
0.92 seconds and one file that loads them in order, where
`tools/bin/abstract` spent a tmux round trip and two python
processes on each.  Do not guess at this: I twice told Freek the
harness was half an abstract, from comparing processor time on the
first 160 files -- the small ones -- against elapsed time averaged
over all 492.

## The resolution round: the typechecker says what a name means

HOL4 resolves an overloaded name **by the type that makes the term
typecheck**, in the scope of the theory.  The port decides
statically (`con_thy`), and `PLAN.md` says that is the wrong
mechanism: it needs an override line every time upstream gives two
theories a name, and the port is to be kept in step with HOL4 for
a while.

HOL Light has the same machinery and the port already builds the
interface, one scope per file (`ml/lib/theorem.ml`, `cake_theory`).
So a **round** asks it:

```
tools/bin/resolveround
```

1. `CAKE_RESOLVE=1 tools/dryport.py tmp/res` writes the whole port
   with every overloaded name as the source writes it, says where
   each block stands (`cake_at`), and registers each constant
   under its HOL4 name as the block defining it goes by
   (`cake_ovl`).  **That registration is the round**: the port
   itself registers nothing, so without it a bare name is a free
   variable, not an overloaded one -- and a statement full of free
   variables typechecks and means nothing.  The first round was
   written without it and reported *fewer* unread statements than
   a real load, which is the kind of number to read twice.
2. `tools/resolve.ml` shadows `parse_term`, so every term the
   session reads logs the constants it resolved to, and registers
   the overloads of the hand written library layer that no file of
   the port registers (`baseovl.txt`: `Num` is `num_of_int` as
   well as `cfFFIType_Num`).
3. `tools/mkresolved.py table` writes `tools/resolved.txt`:

   ```
   <theory> <block> <HOL4 name> <the theory it means, or *lib*>
   ```

   A **theory**, not a constant: names move (adding the Silver
   model's datatypes gave `asm`'s `Imm` its prefix in eighty
   files), and `tools/port.py` turns the theory back into the name
   it gives that theory's constant.

A plain port reads the table in `hterm.Ctx.name`, as a step of its
own: after the rule that a block defining a name writes that name,
and before every rule that guesses.

**The round converges.**  Three were run on 2026-11-17: the first
settled 10,274 names, the second added 79 over a port that its own
answers had improved, and the **third added none and disagreed
with nothing**.  So the table is saturated for what a round can
reach, and what still fails is not a resolution failure -- which
is worth knowing before reaching for the round again.

**What a round cannot answer** is a block that means a name two
ways -- `cfHeapsBase`'s `encode_int` writes `Num (Num (ABS i))`,
integer's inside cfFFIType's.  The table is per block, so such a
block comes back as a conflict and is dropped; those are what
`DEF_PATCH` is for, and there are few.

## Running HOL Light

The opam HOL Light needs its own opam switch, so first

```
. tools/holenv.sh
```

which puts `hol.sh` and the `repl-*` scripts in the path.
Then use the `repl-*` scripts as described in the CLAUDE.md
one directory up (`repl-clone`, `repl-step`, `repl-kill`, ...).

A _run_ (`tools/bin/checkseq`, which `tools/bin/runall` starts on
the whole load order) loads the files of `ml/` one after the
other in one session, which takes over an hour.  **While a run
is going, nothing may write into `ml/`**: a file that the run
has not reached yet would be loaded in a state that no report
describes, and a file that a `needs` of a later file reloads
with another digest is an error of its own.  `tools/port.py`
refuses to write while a run is going, and `tools/bin/trydef`
refuses to use the session of one.

`tools/unstated.py` is the table of the statements that HOL
Light's parser rejects, and the port writes a pointer at the
source in the place of each one.  So the port that a harvest
loads does not have them, and a plain harvest can only add to
that table and never take from it.  `tools/bin/retryharvest` is
the run that takes from it: it writes `ml/` with the table
ignored (`RETRY=1`), loads that, rebuilds the table from what
the session says and writes `ml/` again without `RETRY`.  Run it
after a pass that changes how statements are rendered.
