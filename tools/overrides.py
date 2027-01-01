"""Per theory corrections that the translation cannot guess.

ACCESSORS: the record fields that HOL4 declares with ML code
  (add_record_field), so that they are not in a Datatype block
FIELD_OF: the record type of a field name where several record
  types have a field of that name
"""
import os, re

SRC = (os.path.dirname(os.path.dirname(os.path.abspath(__file__))) +
       '/cakeml-src/')


def ocaml_string(text, width=60):
  """the text as the OCaml string literals of a port, one per line
     of the text and split where a line is too long to fit"""
  out = []
  for line in text.split('\n')[:-1] if text.endswith('\n') \
      else text.split('\n'):
    s = line.replace('\\', '\\\\').replace('"', '\\"') + '\\n'
    while len(s) > width:
      k = width
      while k > 1 and s[k-1] == '\\': k -= 1
      out.append('"' + s[:k] + '"'); s = s[k:]
    out.append('"' + s + '"')
  return out


def help_string():
  """compiler's help_string is the quotation of the --help text at
     the head of the source without its first line, which HOL4
     takes with the ML code of help_string_tm.  The port writes the
     text out as an OCaml string and makes the term of it, because
     a string literal of HOL Light holds the characters that are in
     it, and this text has newlines and a backquote in it."""
  src = open(SRC + 'compiler/compilerScript.sml',
             encoding='utf-8').read()
  m = re.search(r'val help_string =.*?\u2018(.*?)\u2019', src, re.S)
  text = m.group(1)
  text = text[text.index('\n') + 1:]
  body = ' ^\n   '.join(ocaml_string(text))
  return ("""
(* HOL4 takes this string from the quotation of the --help text at
   the head of the source, without its first line (the ML code of
   help_string_tm above).  The port writes the text out and makes
   the term of it, because a string literal of HOL Light holds the
   characters that are in it, and this text has newlines and a
   backquote in it. *)

let help_string_def = new_definition
  (mk_eq(`help_string:mlstring`,
         mk_comb(`implode`, mk_string
  (""" + body + "))));;\n")

# HOL4 names of notions that HOL Light has under another name
NAME_MAP = {
  # HOL Light's int_mod is the congruence
  'int_mod': 'integer_int_mod',
  # (the port has FCP at a word and nowhere else)
  'FCP': 'word_of_bits',
  # A notion that HOL Light has is written as HOL Light writes
  # it, because the port is read as a HOL Light development and
  # not as a transcript of HOL4: HOL Light has no :: and its ++
  # is the addition of realax's nadd, so a list is CONS and
  # APPEND.  The HOL4 word stays in the name of a theorem about
  # it, so isPREFIX_STRCAT is still isPREFIX_STRCAT, and the
  # preface of a file says which word is which.
  '::': 'CONS',
  '++': 'APPEND',
  'STRING': 'CONS',
  'EMPTYSTRING': 'NIL',
  'EVERY': 'ALL',
  'EXISTS': 'EX',
  'EVERY2': 'ALL2',
  'LIST_REL': 'ALL2',
  'FRONT': 'BUTLAST',
  'SGN': 'int_sgn',
  'GENLIST': 'list_of_seq',
  'LIST_TO_SET': 'set_of_list',
  'BIGUNION': 'UNIONS',
  'STRCAT': 'APPEND',
  'STRLEN': 'LENGTH',
  'CONCAT': 'FLAT',
  # HOL Light has HOL4's LEAST as the binder minimal
  'LEAST': 'minimal',
  'measure': 'MEASURE',
  'set': 'set_of_list',
  '()': 'one',
  'Num': 'num_of_int',
  'ABS': 'abs',
  'ARB': 'ARB',
  # the word constants of HOL4's wordsTheory
  'INT_MINw': 'word_L',
  'INT_MAXw': 'word_H',
  'UINT_MAXw': 'word_T',
  'word_extract': '(><)', 'word_div': 'word_udiv',
  'UNCURRY': 'UNCURRY',
  'I': 'I',
  # combin's flip is its C (the export theories of the targets
  # filter the symbols with flip MEM)
  'flip': 'C',
  # the gcd of HOL4 takes its two arguments one at a time where
  # the one of HOL Light takes a pair, which the printer writes
  # out (hterm.TUPLED)
  'gcd': 'gcd',
  # HOL4's option theory overloads lift2 with OPTION_MAP2
  'lift2': 'OPTION_MAP2',
  # monadsyntax's unit bind, which the overloads of a source that
  # enables the option monad expand to (fromSexp's guard)
  'monad_unitbind': 'OPTION_IGNORE_BIND',
  # the failure of the option monad, which
  # option_monadsyntax.add_option_monadsyntax overloads with NONE
  'fail': 'NONE',
}

# HOL4 type names of types that HOL Light has under another name
# THY_FILE: the source of a theory whose name more than one
# source of the distribution declares.  Twenty-seven names are
# declared twice, because Candle has two developments of its
# kernel side by side (candle/standard and candle/overloading) and
# the tutorial has a solution beside every problem; for all but
# one of them at most one source is in the scope, so nothing has
# to be said.  HOL4 resolves such a name the way Holmake does,
# which is the source in the directory of the theory that needs
# it, and tools/deps.py reports every name it cannot resolve that
# way.
THY_FILE = {
  # seven of the eight in-scope theories that need candle_kernelProg
  # are in candle/prover, which has a candle_kernelProg of its own
  # (the one that adds the compute primitive), and the eighth is
  # compiler/repl's repl_moduleProg, which needs that one too.  The
  # one of candle/overloading/ml_kernel is needed by nothing in the
  # scope.  The other names of Candle keep the candle/standard
  # source, which is the development the prover is built against:
  # of the twenty in-scope theories that need holSyntax, twelve are
  # in candle/standard
  'candle_kernelProg': 'candle/prover/candle_kernelProgScript.sml',
}

# the directories whose source of a doubly declared name is the
# one not to take.  Candle develops its kernel twice over, once in
# candle/standard and once in candle/overloading, and thirteen
# theory names are declared in both; the port takes
# candle/standard, which is the development candle/prover is built
# against -- of the twenty in-scope theories that need holSyntax,
# twelve are in candle/standard and none in candle/overloading
THY_DIR_LAST = [
  'candle/overloading/',
]

TYPE_MAP = {
  # HOL4's one (and its abbreviation unit) is the type with one
  # element, which HOL Light calls 1 (its element is one, as in
  # HOL4)
  'one': '1',
  'unit': '1',
}

# TYPE_ABBREV: a type abbreviation of HOL4 that the port writes
# out, because HOL Light has no type abbreviations and the port
# does not declare one.  The value is the text of the type with a
# %s for each argument of it, in order
TYPE_ABBREV = {
  # ml_translator abbreviates state for semanticPrimitives' state,
  # which takes a parameter -- and HOL Light's new_type_abbrev
  # takes none, so the port cannot declare it and writes it out.
  # A key that names the theory is for a name that one theory of
  # the port abbreviates and the rest mean something else by
  ('ml_translator', 'state'): '(%s)semanticPrimitives_state',

  # HOL4's substScript.sml abbreviates the type of a triangular
  # substitution (type_abbrev_pp ("subst", ``:(num |-> 'a term)``))
  'subst': '(num,%s term)fmap',
}

ACCESSORS = {
  'location': {'row': 'locnrow', 'col': 'locncol'},
  # labProps hides mem from its parser (its statements use it for
  # a variable of their own), where the field syntax of HOL4 reads
  # the field all the same: the mem of its statements is the one
  # of a labSem state
  'labProps': {'mem': 'labSem_state_mem',
               'mem_fupd': 'labSem_state_mem_fupd',
               # four statements of it have a variable mem and
               # read the mem_domain of a labSem state, which the
               # name of the field would lose with the others
               'mem_domain': 'labSem_state_mem_domain'},
}

# THM_ACCESSORS: the accessor that a statement reads a record
# field with, where the overloaded name of the field is a variable
# of the statement itself.  Where the record of the variable is
# known (overrides.FIELD_VAR) that one settles it, which is the
# first thing to try.
THM_ACCESSORS = {
  # the v of this statement is the v of a sem_env three times
  # over, the third of them of the sem_env that extend_env gives
  # (a field of an application, which the record of a variable
  # cannot say)
  ('source_to_flatProof', 'nsAll_extend_env'):
    {'v': 'source_to_flat_environment_v'},
  # these two read the code of a wordSem state, where the code of
  # a dataSem state is what the file means by the bare name (the
  # s of the right hand side a FILE_PATCH puts right)
  ('data_to_word_assignProof', 'set_var_consts'):
    {'code': 'wordSem_state_code'},
  ('data_to_word_assignProof', 'push_env_store'):
    {'code': 'wordSem_state_code'},


  # this one has a variable compile and a variable compile_oracle,
  # so it is read with the overloads of the field names taken
  # away, and the stack that it updates is the one of a wordSem
  # state (the clock of it is read through the name that HOL4
  # gives that accessor, which keeps its overload)
  ('wordProps', 'get_var_imm_with_const'):
    {'stack': 'wordSem_state_stack'},
  # these read a field through the name of it and have a variable
  # of the name of another field, so the overloads of the field
  # names are taken away and the accessor has to be written out
  # (tools/diag.py finds them: it says which statement applies a
  # name that the port made a variable, where the source reads a
  # field of that name)
  ('backendProof', 'compile_correct_is_safe_for_space'):
    {'ffi_names': 'lab_to_target_config_ffi_names'},
  ('data_to_wordProof', 'compile_semantics'):
    {'be': 'data_to_word_config_be'},
  ('data_to_word_assignProof', 'parts_to_words_NONE'):
    {'has_fp_ops': 'data_to_word_config_has_fp_ops'},
  # the t whose mem this one reads is a state of the target: the
  # bytes_in_mem of the statement takes a memory of bytes, which
  # the mem of an asm_state is and the mem of a labSem state
  # (a memory of word_loc) is not
  ('lab_to_targetProof', 'asm_fetch_NOT_ffi_entry_pcs'):
    {'mem': 'asm_state_mem'},
  ('stack_allocProof', 'inst_correct'):
    {'compile_oracle': 'stackSem_state_compile_oracle',
     'stack': 'stackSem_state_stack'},
  ('stack_removeProof', 'evaluate_init_code'):
    {'compile_oracle': 'stackSem_state_compile_oracle'},
  ('stack_removeProof', 'init_semantics'):
    {'compile_oracle': 'stackSem_state_compile_oracle'},
  ('stack_removeProof', 'make_init_opt_SOME_semantics'):
    {'compile_oracle': 'stackSem_state_compile_oracle'},
  # the stack that state_rel compares is the one of the stackSem
  # state of the two
  ('word_to_stackProof', 'evaluate_wLive'):
    {'stack': 'stackSem_state_stack'},
  ('word_to_stackProof', 'alloc_IMP_alloc'):
    {'stack': 'stackSem_state_stack'},
  ('targetProps', 'ffi_interfer_ok_post_ffi_asm'):
    {'ffi_names': 'machine_config_ffi_names'},
}

# OVERLOAD_TEXT: what an overload stands for where the source says it
# with ML code: the constructors and the type stamps that the
# TYPE_TYPE, the TERM_TYPE and the THM_TYPE of the Candle kernel have,
# and the environment and the state after the basis program
# (basisProg's basis_Decls_thm)
OVERLOAD_TEXT = {
  ('candle_kernel_vals', 'type_ctors_set'): '{«Tyvar»; «Tyapp»}',
  ('candle_kernel_vals', 'term_ctors_set'):
    '{«Var»; «Const»; «Comb»; «Abs»}',
  ('candle_kernel_vals', 'thm_ctors_set'): '{«Sequent»}',
  ('candle_kernel_vals', 'type_stamp_n'): '21n',
  ('candle_kernel_vals', 'term_stamp_n'): '22n',
  ('candle_kernel_vals', 'thm_stamp_n'): '23n',
  ('candle_prover_semantics', 'basis_env'): 'basisProg_env_9',
  ('candle_prover_semantics', 'basis_state'): 'basisProg_st_0',
}

# UPDATERS: the field updates that HOL4 declares with ML code
# (add_record_fupdate)
UPDATERS = {
  'location': {'row': 'locn_rowupdate', 'col': 'locn_colupdate'},
  'lexer_fun': {'row': 'locn_rowupdate', 'col': 'locn_colupdate'},
}

# RECORD_OF: the record type of a literal of a definition where the
# fields that it gives do not say which record type it is
RECORD_OF = {
  ('bviSem', 'bvi_to_bvl_def'): 'bvlSem_state',
  # the record of the initial state that define_run makes has the
  # fields of the state record of the monad
  ('reg_alloc', 'reg_alloc_aux_def'): 'ira_state',
  ('linear_scan', 'run_linear_reg_alloc_intervals_def'):
    'i_linear_scan_hidden_state',
  # the environment that env_all_rel relates is a sem_env, of
  # which it writes the c and the v: the global_env of the file
  # has those fields as well
  ('source_to_flatProof', 'env_all_rel'): 'sem_env',
  ('to_data_cv', 'compile_decs_alt_def'): 'source_to_flat_environment',
}

# THM_RECLITS: the record types of the literals of a statement, in
# the order in which they stand in it, where several record types
# have the fields that they give and what each literal is an
# argument of is the only thing that says which
THM_RECLITS = {
  # the second argument of global_env_inv is an environment of
  # source_to_flat and the fourth a sem_env, and both of the
  # literals give a v and a c
  ('source_to_flatProof', 'global_env_inv_extend'):
    ['source_to_flat_environment', 'sem_env'],
  ('source_to_flatProof', 'invariant_make_varls'):
    ['source_to_flat_environment', 'sem_env'],
  # the build_env that this one builds is a sem_env, and the two
  # literals after it are the environments of source_to_flat that
  # global_env_inv and env_domain_eq take
  ('source_to_flatProof', 'alloc_tags_invariant'):
    ['sem_env', 'source_to_flat_environment',
     'source_to_flat_environment'],
}

# FIELD_DEFAULT: the record type that a field name means where
# several record types in scope have it and nothing says which one.
# A field that has a default is not an overloaded name, so the port
# does not have to rename the variables that are called after it
# (v and c are the fields of sem_env and the names of a great many
# variables of the CakeML sources)
FIELD_DEFAULT = {
  'v': 'sem_env',
  'c': 'sem_env',
  'max_app': 'closSem_state',
}

# the record type whose name the port puts in front of the
# overload of a field that several records have, where they are
# not all of one name and the bare field name would be the
# overload (db.ambiguous_fields).  A bare one is a name that HOL4
# writes for a variable, so every bound variable of that name
# takes a prime; a qualified one is the name HOL4 gives the
# accessor itself and clashes with nothing.
#
# Four of these were qualified before the port took in Pancake and
# Candle, because every record that had the field was called
# state: a context of Pancake with a field of the same name made
# them bare and put a prime on a hundred and eighty variables of
# the compiler's proofs.  So the type that was there first is
# named here, and the other records reach the field through the
# accessor of their own type, as they did before
FIELD_OVERLOAD = {
  'loc': 'loc_err_info',       # infer's, against panStatic's context
  'target': 'machine_config',  # targetSem's, against crep_to_loop's
  'locals': 'state',           # dataSem's and wordSem's
  'globals': 'state',          # closSem's, bvlSem's and flatSem's
  'last': 'context',           # panStatic has it on two records
}

# the record type of a variable, where one theory uses two record
# types that have a field of the same name and the type of the
# variable is the only thing that says which one it is
# the theories that a source restricts its grammar to with
# set_grammar_ancestry: a name that it writes without a theory in
# front of it is one of these (and of their ancestors), not of
# whichever ancestor has it (backendProof's config is backend's,
# although compiler is an ancestor of it too)
GRAMMAR_ANCESTRY = {
  'backendProof': ['backend', 'backend_common', 'backendProps',
                   'primSemEnv', 'semanticsProps', 'labProps',
                   'source_evalProof'],
}

FIELD_VAR = {
  'typeSoundInvariants': {'tenv': 'type_env'},
  # prim_tenv is the type environment of the primitive types,
  # whose c and t the inferencer's init_config takes over
  'infer': {'prim_tenv': 'type_env',
            'primTypes$prim_tenv': 'type_env'},
  # a tenv is a type environment in the theories about the
  # inferencer, and an env an environment of flatSem in the
  # ones about the flat language
  'inferProps': {'tenv': 'type_env'},
  # a tenv is a type environment in the theories about the type
  # system and about the soundness of the inferencer as well
  'typeSound': {'tenv': 'type_env'},
  'typeSysProps': {'tenv': 'type_env'},
  # the environments that weakening is about are type
  # environments, whose v and c a sem_env has as well
  'weakening': {'tenv': 'type_env', 'tenv1': 'type_env',
                'tenv2': 'type_env', "tenv'": 'type_env'},
  'infer_eSound': {'tenv': 'type_env'},
  'infer_eComplete': {'tenv': 'type_env'},
  'envRel': {'tenv': 'type_env'},
  'type_dCanon': {'tenv1': 'type_env', 'tenv2': 'type_env',
                  'tenv': 'type_env'},
  # the machine configuration, the state of labSem and the state
  # of the target that the theory relates: the fields that it
  # reads of them (mem, ffi_names, pc, ...) are the fields of a
  # dozen records, and ffi_names is a variable of a statement of
  # its own as well
  'lab_to_targetProof': {'mc_conf': 'machine_config',
                         's1': 'labSem_state', 't1': 'asm_state'},
  # the hidden state of the monad that linear_scan runs in: the
  # port has two records of that name (the one of the arrays,
  # whose int_beg is a list, and the one of the indices that the
  # monad's define_run makes, whose int_beg is a pair), and the
  # statements are about the first
  'linear_scanProof': {'sth': 'linear_scan_hidden_state',
                       'sthout': 'linear_scan_hidden_state',
                       'sth1': 'linear_scan_hidden_state',
                       'sth2': 'linear_scan_hidden_state'},
  'flat_elimProof': {'env': 'flatSem_environment'},
  'flat_patternProof': {'env1': 'flatSem_environment',
                        'env2': 'flatSem_environment',
                        'env3': 'flatSem_environment',
                        'an_env': 'flatSem_environment',
                        'env': 'flatSem_environment'},
  # t is the state of wordSem and s the one of dataSem in the
  # invariant that these relate them with
  'data_to_word_gcProof': {'t': 'wordSem_state'},
  # s is the state of stackSem and t the one of labSem in the
  # invariant that these relate them with
  # s and s1 are the states of stackSem that this theory relates
  # with the states t, t1 and t2 of labSem (s1 is read with the
  # mdomain, the memory and the be of a stackSem state, and t1 and
  # t2 with the pc, the ptr_reg and the mem of a labSem one)
  'stack_to_labProof': {'s': 'stackSem_state', 't': 'labSem_state',
                        's1': 'stackSem_state', 't1': 'labSem_state',
                        't2': 'labSem_state'},
  # the state that make_init makes is a stackSem state, and the
  # fields that it sets are of several records
  'stack_allocProof': {'s': 'stackSem_state'},
  # the compile of the s and the t of this theory is the field of
  # a stackSem state, where a bare compile is the constant of a
  # compiler pass (the port has 28 of those under that name)
  'stack_namesProof': {'s': 'stackSem_state', 't': 'stackSem_state'},
  # stack_rawcall goes from stackLang to stackLang, so the two
  # states its invariant relates are both stackSem's
  'stack_rawcallProof': {'s': 'stackSem_state',
                         't': 'stackSem_state'},
  # s is the state of dataSem that these relate to the state t of
  # wordSem, and the r that an evaluate gives is wordSem's
  'data_to_word_bignumProof': {'s': 'dataSem_state',
                               't': 'wordSem_state',
                               'r': 'wordSem_state',
                               "r'": 'wordSem_state'},
  # t and u are the states of wordSem that state_rel_ext relates,
  # and s is the dataSem state it relates them to
  'data_to_wordProof': {'t': 'wordSem_state', 'u': 'wordSem_state',
                        't1': 'wordSem_state',
                        't2': 'wordSem_state',
                        's': 'dataSem_state',
                        's1': 'dataSem_state',
                        'r': 'wordSem_state'},
  # s is the dataSem state that state_rel relates to the wordSem
  # state t, and r and t' are what an evaluate of wordSem gives
  'data_to_word_assignProof': {'s': 'dataSem_state',
                               's1': 'wordSem_state',
                               's2': 'dataSem_state',
                               't': 'wordSem_state',
                               "t'": 'wordSem_state',
                               'r': 'wordSem_state'},
  # that the eval_config of a flatSem state is
  'flat_to_closProof': {'ic': 'install_config'},
  # the c of the three definitions that have one is the
  # configuration of clos_to_bvl, whose max_app the state of
  # closSem has as well
  # the configuration of clos_to_bvl, whose max_app the state of
  # closSem has as well
  'clos_to_bvlProof': {'c': 'clos_to_bvl_config',
                       "c'": 'clos_to_bvl_config'},
  # the v of genv is the one of the global_env of the file (what
  # FIELD_OF says), of env the one of a sem_env, of comp_map the
  # one of source_to_flat's environment and of the local
  # environments the one of flatSem's
  # the state that these are about is the one of their own
  # semantics, which the overloaded accessors do not say
  'bvlProps': {'s': 'bvlSem_state'},
  # the states that these theories are about, whose clock, code,
  # stack, ffi and compile oracle every other state has as well
  'wordProps': {'s': 'wordSem_state', 's1': 'wordSem_state',
                's2': 'wordSem_state'},
  'bvl_inlineProof': {'s1': 'bvlSem_state', 's2': 'bvlSem_state',
                      't1': 'bvlSem_state', 't2': 'bvlSem_state'},
  'data_to_word_memoryProof': {'s': 'dataSem_state'},
  'source_to_flatProof': {
    'env': 'sem_env',
    'comp_map': 'source_to_flat_environment',
    # senv is the environment of the source that the invariant
    # relates, comp_map2 one of source_to_flat as comp_map is,
    # and e1 and e2 the two sem_envs that extend_env extends
    'senv': 'sem_env',
    # env' is the sem_env of a Recclosure, as env is
    "env'": 'sem_env',
    # gen is the store of the generations of the environments,
    # whose generation and next the oracle state of
    # semanticPrimitives has as well
    'gen': 'environment_generation_store',
    # c is the configuration of source_to_flat, whose envs and
    # next several records have (the c of orac_rel_inner is a
    # state of flatSem, which FIELD_VAR_DEF says)
    'c': 'source_to_flat_config',
    'comp_map2': 'source_to_flat_environment',
    # the extend_env of this theory is source_to_flat's, so the
    # two environments that nsAll_extend_env is about are its
    'e1': 'source_to_flat_environment',
    'e2': 'source_to_flat_environment',
    "env_v_local'": 'flatSem_environment',
    'flat_env': 'flatSem_environment'},
}

# SIZE_OF: the theory of the type of a size function that a
# theory writes without one, where the scope of the theory does
# not give the one that HOL4 means (closProps is about the exp of
# closLang, and the last theory of its scope that has an exp is
# flatLang)
SIZE_OF = {
  'closProps': {'exp_size': 'closLang'},
  # the exp_size of the induction principles of these two is the
  # one of bvi, the language that they are about (flatLang has an
  # exp as well, and it is the last theory of their scope that
  # has one)
  'bvi_tailrecProof': {'exp_size': 'bvi'},
  'bvi_tmcProof': {'exp_size': 'bvi'},
  # the exp_size of the induction principle of this one is bvl's,
  # the language of the evaluate that it is about
  'bvl_to_bviProof': {'exp_size': 'bvl'},
  # the prog_size of the relation of dataSem's evaluate is the one
  # of dataLang (wordLang has a prog as well)
  'dataSem': {'prog_size': 'dataLang'},
  # the pat_size that stands beside a pat1_size is the one of the
  # same language, which the qualified pat1_size says and the
  # bare pat_size does not (pattern_semantics has a pat as well,
  # and it is the last theory of their scope that has one)
  'source_to_flat': {'pat_size': 'ast'},
  'flat_pattern': {'pat_size': 'flatLang'},
  'presLang': {'pat_size': 'flatLang'},
}

# the constructors of a wordLang program and of the expressions
# in it, for a definition that builds one and nothing else
WORDLANG_PROG = dict((c, 'wordLang') for c in
                     ['Skip', 'Assign', 'Seq', 'If', 'Call', 'Var',
                      'Op', 'Const', 'Lookup', 'Load', 'Shift',
                      'Move', 'Get', 'Set', 'Store', 'Raise',
                      'Return', 'Tick', 'MustTerminate'])

# the constructors of a stackLang program, for a definition that
# reads another language and builds one
STACKLANG_PROG = dict((c, 'stackLang') for c in
                      ['Break', 'Continue',
                       'Skip', 'Inst', 'Get', 'Set', 'Call', 'Seq',
                       'If', 'Loop', 'Alloc', 'Raise', 'Return',
                       'Tick', 'LocValue', 'Install', 'FFI',
                       'Halt', 'StackAlloc', 'StackFree',
                       'StackStore', 'StackLoad', 'RawCall',
                       'JumpLower', 'OpCurrHeap', 'StoreConsts',
                       'ShMemOp', 'CodeBufferWrite',
                       'DataBufferWrite', 'BitmapLoad'])

# CON_BODY: the theory of a constructor in the _body_ of a
# clause, where the pattern of the same clause means the one of
# another theory with that name.  The evaluate of wordSem and of
# stackSem matches on the Break and the Continue of the language
# and gives the ones of its own result type; '*' stands for every
# constructor name of the theory.
CON_BODY = {
  # ag32_enc reads an instruction of asm and builds ones of ag32
  ('ag32_target', 'ag32_enc_def'):
    {'Jump': 'ag32', 'Reg': 'ag32', 'Imm': 'ag32'},
  # trace_to_json builds a json object, so its String is
  # jsonLang's and not the one of a display expression
  ('displayLang', 'trace_to_json_def'): {'String': 'jsonLang'},
  ('displayLang', 'display_to_json_def'): {'String': 'jsonLang'},
  # line_enc_with_nop is the same: the Jump and the JumpCmp of
  # the bodies are the asm that the encoder takes
  ('lab_to_targetProof', 'line_enc_with_nop_def'):
    {'Jump': 'asm', 'JumpCmp': 'asm'},
  # halt_view matches on the result of stackSem and gives the
  # machine_result of targetSem, and both have Halt
  ('stack_to_labProof', 'halt_view_def'): {'Halt': 'targetSem'},
  # line_encd matches on the asm_with_lab of a LabAsm and gives
  # what the encoder takes, which is an asm: the JumpCmp and the
  # Call of the bodies are asm's where the ones of the patterns
  # are labLang's (the Jump and the Loc of the bodies are read
  # right, because labLang's Jump takes a lab)
  ('lab_to_targetProof', 'line_encd_def'):
    {'JumpCmp': 'asm', 'Call': 'asm'},
  # encode_val reads a value of flatSem and builds a term of
  # pattern_semantics, and both have Litv
  ('flat_patternProof', 'encode_val_def'):
    {'Litv': 'pattern_semantics'},
  # and display_to_str_tree builds the str_tree of mlsexp
  ('displayLang', 'display_to_str_tree_def'): {'String': 'mlsexp'},
  # compile_pat reads an ast pattern and builds a flatLang one,
  # and the two have Pany, Pvar, Plit, Pcon, Pas and Pref
  ('source_to_flat', 'compile_pat_def'): {'*': 'flatLang'},
  # call_graph matches on a wordLang program and builds a
  # call_tree, and both have Call
  ('word_depth', 'call_graph_def'): {'Call': 'word_depth'},
  # word_cseInst matches on an instruction of asm and builds a
  # program of wordLang, and both have Inst
  ('word_cse', 'word_cseInst_def'): {'Inst': 'wordLang'},
  # lab_inst reads a labLang instruction and gives an asm one,
  # and both have Jump
  ('lab_to_target', 'lab_inst_def'): {'*': 'asm'},
  ('ag32_memory', 'startup_asm_code_def'): {'*': 'asm'},
  # bvl_to_bvi reads bvl and builds bvi, and the two share Call,
  # Var, Op, Let, If, Raise, Tick and Handle: the bodies are bvi
  ('bvl_to_bvi', 'compile_exps_def'): {'*': 'bvi'},
  ('bvl_to_bvi', 'compile_exps_sing_def'): {'*': 'bvi'},
  # clos_to_bvl reads closLang and builds bvl
  ('clos_to_bvl', 'compile_exps_def'): {'*': 'bvl'},
  ('clos_to_bvl', 'compile_exp_sing_def'): {'*': 'bvl'},
  # lookup_word_op matches on an opw and gives the binop of asm
  # that it is, and WordOp64_on_32 builds wordLang Ops of them
  ('data_to_word', 'lookup_word_op_def'):
    {'Xor': 'asm', 'Add': 'asm', 'Sub': 'asm'},
  ('data_to_word', 'WordOp64_on_32_def'):
    {'Xor': 'asm', 'Add': 'asm', 'Sub': 'asm',
     'And': 'asm', 'Or': 'asm'},
  ('data_to_word', 'assign_WordOpW64_def'):
    {'Xor': 'asm', 'Add': 'asm', 'Sub': 'asm',
     'And': 'asm', 'Or': 'asm'},
  # get_live_tree reads a clash_tree of reg_alloc and builds a
  # live_tree of its own, and the two share Seq and Branch (the
  # patterns say reg_alloc$ themselves)
  ('linear_scan', 'get_live_tree_def'):
    {'Seq': 'linear_scan', 'Branch': 'linear_scan'},
  # ssa_cc_trans_inst matches on an asm instruction and gives a
  # wordLang program, as the note of the source says it must
  ('word_alloc', 'ssa_cc_trans_inst_def'):
    {'Skip': 'wordLang', 'Inst': 'wordLang'},
  # copy_prop_inst matches on an asm instruction and gives a
  # wordLang program, and both have Skip
  ('word_copy', 'copy_prop_inst_def'):
    {'Skip': 'wordLang', 'Inst': 'wordLang'},
  # wInst matches on an asm instruction and wraps it in the Inst
  # of a stackLang program, and comp reads a wordLang program and
  # builds a stackLang one
  ('word_to_stack', 'wInst_def'): {'Inst': 'stackLang'},
  ('word_to_stack', 'comp_def'): STACKLANG_PROG,
  # word_bignum's compile reads its mini language and builds a
  # wordLang program, and the two share Skip, Seq, If, Call and
  # the rest
  ('word_bignum', 'compile_def'): WORDLANG_PROG,
  # data_to_word's comp reads a dataLang program and builds a
  # wordLang one, and the two share If, Seq, Call, Skip and more
  ('data_to_word', 'comp_def'): WORDLANG_PROG,
  # line_ok_light asks asm_ok of the asm instruction that a
  # labelled one stands for, so the Jump, the JumpCmp, the Call
  # and the Loc of its bodies are asm's
  ('lab_to_target', 'line_ok_light_def'):
    {'Jump': 'asm', 'JumpCmp': 'asm', 'Call': 'asm',
     'Loc': 'asm'},
  ('wordSem', 'evaluate_def'): {'*': 'wordSem'},
  ('stackSem', 'evaluate_def'): {'*': 'stackSem'},
  # bvi_to_data's compile matches on a bvi expression and builds a
  # dataLang program, and the two languages share the names Call
  # and Return with the same number of arguments, so nothing but
  # this says which is which
  ('bvi_to_data', 'compile_def'):
    {'Call': 'dataLang', 'Return': 'dataLang'},
  ('bvi_to_data', 'compile_sing_def'):
    {'Call': 'dataLang', 'Return': 'dataLang'},
}

# CON_CLAUSE: the theory of a constructor in the body of _one_
# clause of a definition, where the rest of the body means
# another theory's.  The clause is named by a name of its
# pattern, not by a number, which would move with every clause
# added before it.  The compile of bvi_to_data builds dataLang
# programs, so its Return is dataLang's everywhere -- except in
# the clause for LetCall, which compares the y of its pattern
# with the Return of bvi that y may be.
CON_CLAUSE = {
  ('bvi_to_data', 'compile_def'): {('LetCall', 'Return'): 'bvi'},
  ('bvi_to_data', 'compile_sing_def'):
    {('LetCall', 'Return'): 'bvi'},
}

# FIELD_VAR_DEF: the same for one definition, where the theory
# uses the name for another record there (the s of
# stack_to_labProof is the state of stackSem everywhere except in
# make_init, which builds one out of a state of labSem)
FIELD_VAR_DEF = {
  ('repl_types', 'check_ref_types_TS_def'): {'types': 'type_env'},
  # the environment of source_to_flat, whose compile_decs this is
  ('to_data_cv', 'compile_decs_alt_def'):
    {'env': 'source_to_flat_environment',
     'next': 'next_indices',
     'envs': 'environment_generation_store',
     "envs'": 'environment_generation_store'},
  # bvl_to_bvi takes the refs, the clock and the ffi of a state of
  # bvlSem and puts them in one of bviSem
  ('bviSem', 'bvl_to_bvi_def'):
    {'s': 'bvlSem_state', 't': 'bviSem_state'},
  # the gen that compile_decs gives back is the generation store,
  # which nothing in these two says: its generation is a field of
  # two records and its next and its envs of three
  ('source_to_flat', 'compile_prog_def'):
    {'gen': 'environment_generation_store'},
  # and its c is the config, which nothing in this one says: its
  # next and its envs are fields of the generation store as well,
  # and the mod_env that settles it in compile_prog is not here
  ('source_to_flat', 'inc_compile_prog_def'):
    {'gen': 'environment_generation_store',
     'c': 'source_to_flat_config'},
  # the state that bvl_to_bvi's state_rel relates to a state of
  # bviSem is one of bvlSem, which its globals say and the
  # statement does not
  ('bvl_to_bviProof', 'state_rel_def'): {'s': 'bvlSem_state'},
  # the s of source_to_flat's s_rel and of its invariant is the
  # state of the source and the other one is the state of flatLang
  ('source_to_flatProof', 's_rel'):
    {'s': 'semanticPrimitives_state', "s'": 'flatSem_state'},
  ('source_to_flatProof', 'invariant_def'):
    {'s': 'semanticPrimitives_state', 's_i1': 'flatSem_state'},
  # the conf a combined gc runs with is the one of a generational
  # gc, which the clause before this one says and this one does not
  ('gc_combined', 'gc_combined_def'): {'conf': 'gen_gc_conf'},
  # the envs that compile_decs carries is the generation store,
  # and source_to_flat has an environment_store as well
  ('source_to_flat', 'compile_decs_def'):
    {'envs': 'environment_generation_store',
     "envs'": 'environment_generation_store'},
  # and the x of these is the state of bviSem that bvi_to_bvl
  # reads, where the field on the left of the equation is the one
  # of the state of bvlSem that it gives
  ('bviProps', 'bvi_to_bvl_refs'): {'x': 'bviSem_state'},
  # the state that a pass proof gives no type of, and that no
  # other statement of the block names (the relation of the pass
  # is what names it in the rest of them)
  ('backendProof', 'source_eval_to_flat_semantics'):
    {'s0': 'semanticPrimitives_state'},
  ('source_to_flatProof', 'compile_prog_correct'):
    {'s': 'semanticPrimitives_state'},
  ('clos_to_bvlProof', 'cl_rel_NEW_F'): {'t2': 'bvlSem_state'},
  ('clos_to_bvlProof', 'compile_exps_LIST_IMP_compile_exps_EL'):
    {'t1': 'bvlSem_state'},
  ('clos_to_bvlProof', 'do_build_const_thm'):
    {'t1': 'bvlSem_state', 't2': 'bvlSem_state'},
  ('data_to_wordProof', 'cut_state_opt_ffi'):
    {'r': 'dataSem_state', 'v1': 'dataSem_state'},
  ('data_to_wordProof', 'compile_correct_lemma'):
    {'s1': 'dataSem_state'},
  ('data_to_wordProof', 'compile_correct'): {'s1': 'dataSem_state'},
  ('data_to_word_assignProof', 'cut_state_opt_IMP_ffi'):
    {'s': 'dataSem_state', 'x': 'dataSem_state'},
  ('data_to_word_bignumProof', 'IMP_bignum_code_rel'):
    {'t': 'wordSem_state'},
  ('data_to_word_bignumProof', 'lookup_Arith_location'):
    {'t': 'wordSem_state'},
  ('word_to_stackProof', 'share_load_lemma1'):
    {'t1': 'stackSem_state'},
  ('bviProps', 'bvi_to_bvl_code'): {'x': 'bviSem_state'},
  ('bviProps', 'bvi_to_bvl_clock'): {'x': 'bviSem_state'},
  ('bviProps', 'bvi_to_bvl_ffi'): {'x': 'bviSem_state'},
  ('bviProps', 'bvi_to_bvl_to_bvi_with_ffi'): {'x': 'bviSem_state'},
  ('stack_to_labProof', 'make_init_def'): {'s': 'labSem_state'},
  # the s2 of this statement is the state of labSem that the
  # semantics is taken of, where the s2 of the statements about
  # evaluate is the state of stackSem that it gives
  ('stack_to_labProof', 'flatten_semantics'): {'s2': 'labSem_state'},
  # the s1 of these four is a state of the target, where the s1
  # of the theory is one of labSem (the asm_step_nop of the
  # definition is a step of the target machine)
  ('lab_to_targetProof', 'asm_step_nop_def'): {'s1': 'asm_state'},
  ('lab_to_targetProof', 'upd_pc_with_pc'): {'s1': 'asm_state'},
  ('lab_to_targetProof', 'evaluate_nop_steps'): {'s1': 'asm_state'},
  ('lab_to_targetProof', 'asm_step_IMP_evaluate_step_nop'):
    {'s1': 'asm_state'},
  # the env that make_varls is evaluated in is an environment of
  # flatSem, where the env of this theory is a sem_env
  ('source_to_flatProof', 'evaluate_make_varls'):
    {'env': 'flatSem_environment'},
  ('source_to_flatProof', 'invariant_make_varls'):
    {'env': 'flatSem_environment'},
  # the env whose v this one updates is an environment of flatSem,
  # which the annotation of the other side of the equation says
  ('source_to_flatProof', 'env_updated_lem'):
    {'env': 'flatSem_environment'},
  # the var_map of env_domain_eq is an environment of
  # source_to_flat, where the v and the c of this theory are
  # the ones of its own global_env
  ('source_to_flatProof', 'env_domain_eq_def'):
    {'var_map': 'source_to_flat_environment'},
  # the s of these two is the state of dataSem whose locals
  # AllocVar cuts and the r the state of wordSem that the
  # evaluate of it gives (the s of the statements about the
  # garbage collector is a gc_state, which has an r and an h of
  # its own)
  ('data_to_word_gcProof', 'AllocVar_thm_gen'):
    {'s': 'dataSem_state', 'r': 'wordSem_state'},
  ('data_to_word_gcProof', 'AllocVar_thm'):
    {'s': 'dataSem_state', 'r': 'wordSem_state'},
  # and the r, the t1 and the t2 that an evaluate of wordSem
  # gives are its states, where the s of this theory is dataSem's
  ('data_to_word_gcProof', 'evaluate_GiveUp'):
    {'s': 'dataSem_state', 'r': 'wordSem_state'},
  ('data_to_word_gcProof', 'evaluate_IMP_domain_EQ'):
    {'t1': 'wordSem_state', 't2': 'wordSem_state'},
  ('data_to_word_gcProof', 'evaluate_IMP_domain_EQ_Exc'):
    {'t1': 'wordSem_state'},
  # the t that the evaluate of halt_assum gives is a state of
  # stackSem, where the s of this theory is one of labSem
  ('stack_to_labProof', 'halt_assum_def'): {'t': 'stackSem_state'},
  # the s of these two is the wordSem state that jump_exc and
  # call_env read, and the one of size_of_heap_call_push_env is
  # the dataSem state that cut_env reads
  ('data_to_word_gcProof', 'jump_exc_call_env'):
    {'s': 'wordSem_state'},
  ('data_to_word_gcProof', 'size_of_heap_call_push_env'):
    {'s': 'dataSem_state'},
  # the s and the s' of pop_env_ffi are wordSem states
  ('word_to_stackProof', 'pop_env_ffi'):
    {'s': 'wordSem_state', "s'": 'wordSem_state'},
  # the t that the evaluate of the hypothesis of this one gives is
  # a state of stackSem, where the t of the theory is one of
  # labSem (the halt_assum of the definition above says the same
  # of its own t)
  # and the s2 that that evaluate gives is a stackSem state too
  ('stack_to_labProof', 'flatten_call_correct'):
    {'t': 'stackSem_state', 's2': 'stackSem_state'},
  # the s that the read_reg of this one reads is a state of
  # labSem, where the s of the theory is one of stackSem (the
  # port puts the argument into the body of the overload, so the
  # record of that argument is the one it writes the accessor of)
  ('stack_to_labProof', 'FLOOKUP_regs'): {'s': 'labSem_state'},
  # the s of compile_jump_correct is a labSem state too, as the
  # pc, the code and the clock it is read with say
  ('stack_to_labProof', 'compile_jump_correct'):
    {'s': 'labSem_state'},
  # the t of memory_assumption is a state of labSem, where the
  # regs of this theory are the ones of stackSem; the s is the
  # variable of the overload read_reg (\r s. s.regs r)
  ('stack_to_labProof', 'memory_assumption_def'):
    {'t': 'labSem_state', 's': 'labSem_state'},
  # the s whose oracle orac_rel_inner reads is the state of an
  # EvalOracle, and its c is the state of flatSem whose compile
  # and compile_oracle it is about (the c of the theory is the
  # configuration of source_to_flat)
  ('source_to_flatProof', 'orac_rel_inner_def'):
    {'s': 'eval_oracle_state', 'c': 'flatSem_state'},
  # and the s whose generation and envs this reads is the state of
  # an EvalOracle as well
  ('source_to_flatProof', 'init_eval_state_ok_def'):
    {'s': 'eval_oracle_state'},
  # the t whose registers the initial labSem state takes over is
  # the state of the machine, an asm_state
  ('lab_to_targetProof', 'make_init_def'): {'t': 'asm_state'},
  # the s2 that the closSem evaluate of this gives back is a
  # closSem state, where the t2 beside it is bvlSem's
  ('clos_to_bvlProof', 'eval_sim_def'): {'s2': 'closSem_state'},
  # and the c whose be this reads is a configuration of
  # data_to_word
  ('data_to_word_memoryProof', 'build_part_words_def'):
    {'c': 'data_to_word_config'},
  # the memory that get_var_consts writes is the one of a wordSem
  # state, and the state that do_app_AllocThunk writes the refs,
  # the safe_for_space and the stack_max of is the dataSem one
  # that consume_space gives back
  ('data_to_word_assignProof', 'get_var_consts'): {'s': 'wordSem_state'},
  ('data_to_word_assignProof', 'do_app_AllocThunk'):
    {'s1': 'dataSem_state'},
}

FIELD_OF = {
  # both grammar and peg have the fields rules and start
  'pegexec': {'rules': 'peg', 'start': 'peg'},
  'peg': {'rules': 'peg', 'start': 'peg'},
  'pegSound': {'rules': 'peg', 'start': 'peg'},
  'pegComplete': {'rules': 'peg', 'start': 'peg'},
  'NTproperties': {'rules': 'grammar', 'start': 'grammar'},
  # source_to_flat's environment has the fields of sem_env
  'source_to_flat': {'v': 'source_to_flat_environment',
                     'c': 'source_to_flat_environment'},
  'source_to_flatProof': {'v': 'global_env',
                          'c': 'global_env'},
  'flatSem': {'v': 'flatSem_environment'},
  # the environment of flatProps' evaluate_match is the one of
  # flatSem, whose v is an association list
  'flatProps': {'v': 'flatSem_environment'},
  # the environment that these proofs are about is flatSem's,
  # whose v is an association list
  'flat_to_closProof': {'v': 'flatSem_environment'},
  'typeSystem': {'v': 'type_env',
                 'c': 'type_env'},
  'clos_to_bvl': {'max_app': 'clos_to_bvl_config'},
}

# names in the HOL4 libraries that the port does not really need:
# the dependency analysis found them because a CakeML definition
# happens to use a variable of that name
# the names that the port takes from a HOL4 library theory, where
# it only needs a part of it: the other definitions of the theory
# are not in the port's namespace at all (of regexp_compiler the
# port only needs the vector that CakeML's mlvector is about)
ONLY_NAMES = {
  'regexp_compiler': set(['vector', 'Vector', 'sub_def', 'sub',
                          'length_def', 'length']),
  # of simpleSexp the port needs the s-expressions that fromSexp
  # reads the CakeML abstract syntax from, not the parser of them
  'simpleSexp': set(['sexp', 'SX_CONS', 'SX_SYM', 'SX_NUM',
                     'SX_STR', 'destSXNUM_def', 'destSXNUM',
                     'destSXSYM_def', 'destSXSYM',
                     'destSXCONS_def', 'destSXCONS',
                     'strip_sxcons_def', 'strip_sxcons',
                     'sxMEM_def', 'sxMEM',
                     'dstrip_sexp_def', 'dstrip_sexp',
                     'arb_sexp_def', 'arb_sexp',
                     # the empty s-expression list, which the
                     # brackets of an s-expression list end in
                     'nil']),
}

NOT_NEEDED = set([
  # CakeML's mlint has its own toString and fromString
  ('integer_word', 'toString'), ('integer_word', 'fromString'),
  ('toto', 'comp'), ('toto', 'cpn'), ('toto', 'lexTO'),
  ('toto', 'lextoto'),
  # of regexp_compiler the port only needs the vector that
  # mlvector is about, not the sets of a regular expression
  ('regexp_compiler', 'union'), ('regexp_compiler', 'set'),
  # the occurs check of walkstar is in the hand written part of
  # that file already (EXTRA_HEAD below), where its rules are
  # closed over the substitution: HOL4 leaves that one free
  ('walkstar', 'oc'),
])

# theories that a file needs although HOL4's Ancestors do not say so
EXTRA_NEEDS = {
  'integer_word': ['ASCIInumbers'],
  # compile_pancake matches on the error of errorMonad, which the
  # port writes with the names of that theory (LOCAL_NAMES), so
  # the scan of the source does not see where they come from
  'compiler': ['errorMonad'],
}

# names that the dependency analysis misses, because the CakeML
# sources use them through HOL4 syntax that mentions them only
# indirectly (a record field declared with ML code, say)
ALSO_NEEDED = set([
  # a do block reads the bind of the monad without naming it
  ('errorLogMonad', 'bind'), ('toto', 'TO_of_LinearOrder'),
  ('binary_ieee', 'float_ulp'), ('simpleSexp', 'valid_sexp'),
  ('simpleSexp', 'valid_symbol'), ('simpleSexp', 'valid_symchar'),
  ('simpleSexp', 'valid_first_symchar'),
  # the ~> and <~ of peg are the infixes that its ML code maps to
  # ignoreL and ignoreR, which the dependency scan does not see
  ('peg', 'ignoreL'), ('peg', 'ignoreR'), ('peg', 'wfpeg'),
  # bvl_handleProof's env_rel uses indexedLists' LIST_RELi, which
  # indexedLists is not an ancestor of
  ('indexedLists', 'LIST_RELi'),
  # set_sep's separating conjunction is the overloaded *, and
  # SEP_EXISTS is a binder, so the dependency analysis does not see
  # that the port needs them
  ('set_sep', 'STAR'), ('set_sep', 'SEP_EXISTS'),
  ('set_sep', 'SPLIT'), ('set_sep', 'SEP_T'),
  ('location', 'locnrow'), ('location', 'locncol'),
  # the tail recursion of the bignum library: mc_multiword builds
  # its functions with the ML of mc_tailrecLib, which the port
  # mirrors (ml/lib/mc_tailrec.ml), so the scan of the sources
  # does not see that it needs these four
  ('tailrec', 'TAILREC'), ('tailrec', 'TAILREC_PRE'),
  ('tailrec', 'SHORT_TAILREC'), ('tailrec', 'SHORT_TAILREC_PRE'),
  # the factorial of mc_multiword, which HOL4 defines with a
  # measure and the step function of its mc_use_fac calls (the
  # example of the deep embedding that produces a Rec)
  ('mc_multiword', 'mc_fac'), ('mc_multiword', 'mc_fac_pre'),
  # the error of errorMonad is the result type of Pancake's static
  # check, which compiler's compile_pancake matches on; the port
  # declares the check itself, so the scan only sees the two
  # constructors
  ('errorMonad', 'error'), ('errorMonad', 'return'),
  # HOL4 generates the fp64 encoding of machine_ieee with ML code
  # (machine_ieeeLib), which the port writes out by hand; these are
  # the binary_ieee definitions that it uses
  ('binary_ieee', 'float_to_real'), ('binary_ieee', 'float_to_int'),
  ('binary_ieee', 'real_to_float'), ('binary_ieee', 'float_sqrt'),
  ('binary_ieee', 'float_negate'), ('binary_ieee', 'float_abs'),
  ('binary_ieee', 'float_is_nan'), ('binary_ieee', 'float_add'),
  ('binary_ieee', 'float_sub'), ('binary_ieee', 'float_mul'),
  ('binary_ieee', 'float_div'), ('binary_ieee', 'float_compare'),
  ('binary_ieee', 'float_equal'),
  ('binary_ieee', 'float_less_than'),
  ('binary_ieee', 'float_less_equal'),
  ('binary_ieee', 'float_greater_than'),
  ('binary_ieee', 'float_greater_equal'),
  ('binary_ieee', 'float_mul_add'),
  # comparison's num_cmp is an overload of ternaryComparisons'
  # num_compare, which HOL4 reaches through toto
  ('ternaryComparisons', 'num_compare'),
  # HOL4 declares the field updates of locn with ML code
  ('location', 'locn_rowupdate'), ('location', 'locn_colupdate'),
  # clos_to_bvl's init_code uses sptree$fromList and
  # bvi_inlineProof's cache_code_labels sptree$toList, which the
  # dependency analysis took for the ones of llist
  ('sptree', 'fromList'),
  ('sptree', 'toList'),
])

# the name that the port gives a constant where the usual rules
# would give it one that is taken: llist's fromList is one of the
# hand written constants of ml/lib, so sptree's needs a name of
# its own
RENAME = {
  # the C of combinTheory, which relationTheory hides from HOL4's
  # parser: a statement that means the combinator writes combin$C
  # and one that writes a bare C means a variable of its own, so
  # the qualified name gets a name of its own.  The library layer
  # has no constant of that name: HOL Light writes the lambda and
  # so does the port (THM_PATCH).  The name is kept so that an
  # occurrence no patch reaches is caught by tools/nohol4.py
  # instead of being read as a variable
  ('combin', 'C'): 'hol4_C',
  ('sptree', 'fromList'): 'sptree_fromList',
  ('sptree', 'toList'): 'sptree_toList',
  # comparison overloads these with the constructors of the
  # ordering of ternaryComparisons, which the port has under the
  # names that HOL4 gives them there
  ('comparison', 'Less'): 'LESS',
  ('comparison', 'Equal'): 'EQUAL',
  ('comparison', 'Greater'): 'GREATER',
  # HOL4's optionTheory overloads assert with OPTION_GUARD, which
  # the library layer has; the port writes that name, because
  # asmSem and labSem have an assert of their own and HOL Light
  # resolves a name over the whole namespace
  ('cmlPEG', 'assert'): 'OPTION_GUARD',
  ('fsFFI', 'assert'): 'OPTION_GUARD',
  # the every of lazy lists, which HOL4 calls LL_ALL as well
  ('llist', 'every'): 'LL_ALL', ('cfDiv', 'every'): 'LL_ALL',
  ('fsFFIProps', 'assert'): 'OPTION_GUARD',
  ('camlPEG', 'assert'): 'OPTION_GUARD',
  ('camlPtreeConversion', 'assert'): 'OPTION_GUARD',
  ('cmlPtreeConversion', 'assert'): 'OPTION_GUARD',
  ('fromSexp', 'assert'): 'OPTION_GUARD',

  # HOL4 lets a variable shadow a constant and HOL Light does not,
  # so a constant whose name is one that CakeML writes for a
  # variable costs a prime on every one of those variables -- and
  # the name of a constant is the port's to choose, where the
  # names of the variables are HOL4's and the port keeps them.
  # Each of these is defined in one theory of the whole
  # distribution and is a variable in many: h is an overload of
  # one of Candle's axioms and is the head of a list in thirty-four
  # files of the compiler, exps is one definition of Pancake's
  # crepLang and a variable of the closure conversion, name is one
  # of basis' CommandLineProof.  Together they were a prime on
  # six hundred variables
  ('holAxioms', 'h'): 'holAxioms_h',
  # the variables of a term of HOL4's unification library: vars
  # is a variable in every statement of data_to_word_memoryProof
  # about a stack (LightCake calls it term_vars as well)
  ('term', 'vars'): 'term_vars',
  ('CommandLineProof', 'name'): 'CommandLineProof_name',
  ('compute_eval', 'subst'): 'compute_eval_subst',
  ('compute_eval', 'check'): 'compute_eval_check',
  ('crepLang', 'exps'): 'crepLang_exps',
  ('holSyntaxExtra', 'db'): 'holSyntaxExtra_db',
  ('DoubleProg', 'sign'): 'DoubleProg_sign',
  ('cf', 'cf'): 'cf_cf',
  ('setSpec', 'pair'): 'setSpec_pair',
  ('basis_ffi', 'post'): 'basis_ffi_post',
  ('errorLogMonad', 'log'): 'errorLogMonad_log',
}

# the same for a constant whose name a type of the same theory
# has as well: the type keeps the name, which HOL Light holds
# apart from the names of the constants
RENAME_CONST = {
  # cfFFIType builds its own type of FFI values and calls the
  # seven functions that build one Str, Num, Cons, List, Stream,
  # Fun and Inner.  Num is the name HOL4's integerTheory gives the
  # conversion of an integer to a number, which NAME_MAP sends to
  # HOL Light's num_of_int, so the port defined cfFFIType's
  # constructor as num_of_int and stated its injectivity about
  # that: `num_of_int n1 = num_of_int n2 <=> n1 = n2`, which is
  # false of the conversion.  Its name is its theory's, as the
  # Str and the Cons beside it have
  ('cfFFIType', 'Num'): 'cfFFIType_Num',

  # While's TAILREC is in the library layer by hand already
  ('tailrec', 'TAILREC'): 'tailrec_TAILREC',

  # the semantics of every intermediate language is called
  # semantics, and the one of CakeML itself is in the theory
  # semantics, so the port cannot keep that name for the
  # constant: the definition would be parsed with the overloads
  # that the other theories declared for theirs before it
  ('semantics', 'semantics'): 'semantics_semantics',

  # clos_to_bvl has a compile_inc and a clos_to_bvl_compile_inc,
  # and the theory in front of the first gives the name of the
  # second; the second takes the theory in front of it as well,
  # as its binding does
  ('clos_to_bvl', 'compile_inc'): 'clos_to_bvl_compile_inc',
  ('clos_to_bvl', 'clos_to_bvl_compile_inc'):
    'clos_to_bvl_clos_to_bvl_compile_inc',
}

# the constant that a name means in one theory of the port, where
# the name is one of the hand written library layer as well (the
# fromList of data_to_word and flat_pattern is sptree's, the one
# of the semantics theories is llist's)
LOCAL_NAMES = {
  ('compiler64Prog', 'backend_passes_to_bvi_all_side'):
    'compiler64Prog_backend_passes_to_bvi_all_side',
  ('to_word64Prog', 'word_cse_word_cse_ind'): 'to_word64Prog_word_cse_word_cse_ind',
  ('to_word64Prog', 'misc_anub_ind'): 'to_word64Prog_misc_anub_ind',
  ('to_word64Prog', 'word_inst_inst_select_exp_ind'): 'to_word64Prog_word_inst_inst_select_exp_ind',
  ('from_pancake64Prog', 'pan_globals_compile_decs_ind'): 'from_pancake64Prog_pan_globals_compile_decs_ind',
  ('from_pancake64Prog', 'panptreeconversion_conv_arglist_ind'): 'from_pancake64Prog_panptreeconversion_conv_arglist_ind',
  ('from_pancake64Prog', 'panptreeconversion_conv_prog_ind'): 'from_pancake64Prog_panptreeconversion_conv_prog_ind',
  ('from_pancake64Prog', 'panptreeconversion_conv_topdeclist_ind'): 'from_pancake64Prog_panptreeconversion_conv_topdeclist_ind',
  ('from_pancake64Prog', 'panptreeconversion_localise_prog_ind'): 'from_pancake64Prog_panptreeconversion_localise_prog_ind',
  # the mapi of word_alloc maps over a num_map, so it is sptree's
  ('word_alloc', 'mapi'): 'sptree_mapi',
  # the toList of these two is sptree's, on a num_map; HOL Light
  # has a toList of its own, on a lazy list
  ('flat_patternProof', 'toList'): 'sptree_toList',
  ('bvl_inlineProof', 'toList'): 'sptree_toList',
  ('data_to_word_gcProof', 'toList'): 'sptree_toList',
  # the word_shift that a Shift of an assembly instruction does is
  # asmSem's; backend_common's is the number of bits of a word
  ('labSem', 'word_shift'): 'asmSem_word_shift',
  # compile_pes reads the patterns of an ast expression, so the
  # pat_bindings it takes of one is ast's and not flatLang's
  ('source_to_flat', 'pat_bindings'): 'pat_bindings',
  # listCmp gives an ordering of ternaryComparisons, and asm has
  # a Less and an Equal of its own
  # the comparison of two rationals gives an ordering, and ast has
  # an Equal of its own (a test of the source language), which is
  # what the name alone resolves to.  RatProg is the only file of
  # the port that writes one of ast's tests beside the ordering
  ('RatProg', 'Equal'): 'EQUAL',
  # ml_translator has an Eval of its own -- the judgement that a
  # HOL term is the value of a piece of CakeML -- and ast has the
  # Eval that is an operation of the source language
  ('ml_translator', 'Eval'): 'ml_translator_Eval',
  # and its And, which combines a precondition with the relation
  # between a HOL value and a CakeML one; asm and ast both have an
  # And of their own and theirs are constructors, which is what
  # the name alone resolves to
  ('ml_translator', 'And'): 'ml_translator_And',
  ('word_cse', 'Less'): 'LESS',
  ('word_cse', 'Equal'): 'EQUAL',
  ('word_cse', 'Greater'): 'GREATER',
  # and the same of the proof: listCmp gives an ordering, where
  # asm has a Less and an Equal of its own
  ('word_cseProof', 'Less'): 'LESS',
  ('word_cseProof', 'Equal'): 'EQUAL',
  ('word_cseProof', 'Greater'): 'GREATER',
  ('bvi_inlineProof', 'toList'): 'sptree_toList',
  # the toString of a number is ASCIInumbers' num_to_dec_string
  # (mlint has a toString of its own, so the port qualifies the
  # name, and the qualified one is not the constant)
  ('simpleSexpParse', 'toString'): 'num_to_dec_string',
  # mkNT is the ML overload of simpleSexp for INL, which the port
  # does not see (the one of gram is an Overload block)
  ('simpleSexpPEG', 'mkNT'): 'INL',
  ('simpleSexpParse', 'mkNT'): 'INL',
  # the stack that this measures is the one of wordSem (the port
  # gives wordSem's stack_size the plain name), and nothing in
  # the invariant says so
  # (a CON_OF for the same name does not work: the branch for a
  # size function looks the type `stack` up, which is dataSem's)
  ('data_to_word_gcProof', 'stack_size'): 'stack_size',
  # the v_rel of source_to_flatProof's result_rel and the Eval of
  # word_bignumProof's Corr are the ones of their own theory; the
  # clause says nothing about the type (every proof theory has a
  # v_rel, and ast has an Eval of its own)
  ('source_to_flatProof', 'v_rel'): 'source_to_flatProof_v_rel',
  # the id of source_evalProof's v_rel is a variable of the rule,
  # and linear_scanProof overloads id with a constant of its own,
  # which HOL Light (one namespace) reads it as
  ('source_evalProof', 'id'): "id'",
  ('word_bignumProof', 'Eval'): 'word_bignumProof_Eval',
  # the values of bvi_tailrecProof are bviSem's, which are the
  # ones of bvlSem (dataSem is not an ancestor of it, and in the
  # one namespace of the port its v comes later); nothing in
  # env_rel says the type, and its sibling op_id_val, which the
  # type of its result says it for, has bvlSem's
  ('bvi_tailrecProof', 'Number'): 'bvlSem_Number',
  ('bvi_tailrecProof', 'v_to_list'): 'bvlSem_v_to_list',
  # the error and the return of compile_pancake's match are the
  # constructors of errorMonad's error, which is the result type
  # of Pancake's static check (peg has an error of its own, and
  # several theories of the port a return)
  ('compiler', 'error'): 'errorMonad_error',
  ('compiler', 'return'): 'errorMonad_return',
  ('data_to_word', 'fromList'): 'sptree_fromList',
  ('flat_pattern', 'fromList'): 'sptree_fromList',
  ('flat_patternProof', 'fromList'): 'sptree_fromList',
  ('clos_to_bvl', 'fromList'): 'sptree_fromList',
}

# constants that the port declares itself (cake_declare), which
# the HOL4 sources make with ML code, so that the database knows
# their names: a variable of that name is renamed, as it is for
# any other constant (semantics/ffi has an oracle called oc)
# a datatype that the port takes over although the theory that
# has it is not ported: the constructors and the type of every
# argument, so that the db knows the names (the port writes the
# datatype itself in EXTRA_HEAD)
# the HOL4 theory that a name of the hand written library layer
# stands for, where it is not the theory of the file that holds
# it: ml/lib/words4.ml has what the port needs of words, of
# bitstring and of integer_word alike, and three of them are a
# constant of HOL Light under another name (override_interface).
# A name in here is not ported again under a prefix, because the
# layer already has that theory's -- which is what tools/db.py
# asks of every name the layer provides
PROVIDED_THY = {
  'v2w': 'bitstring', 'w2v': 'bitstring',
  'i2w': 'integer_word', 'w2i': 'integer_word',
  'word_sdiv': 'integer_word', 'UINT_MAX': 'integer_word',
  'INT_MAX': 'integer_word', 'INT_MIN': 'integer_word',
  'word_slice_alt': 'byte',
}

EXTRA_DATATYPES = {
  # cv, the binary trees of numbers that HOL4 computes with: cvScript
  # is a theory of HOL4's own, which ml/lib/cv.ml has by hand
  ('cv', 'cv'): [('Num', ['num']), ('Pair', ['cv', 'cv'])],
  # ag32, the Silver instruction set: HOL4's ag32Script.sml is a
  # file that L3 generated and builds its types by calling the ML
  # of HOL4's Import library, so the theory is outside the port
  # (tools/excluded.txt).  Seven files of the load order use the
  # model all the same, and what they use of it is data: these
  # four datatypes, the record of the machine state
  # (EXTRA_RECORDS) and four constants (EXTRA_DEFS), which
  # ml/lib/ag32.ml makes.  PENDING.md says the rest
  ('ag32', 'funcT'): [(c, []) for c in
    ['fAdd', 'fAddWithCarry', 'fSub', 'fCarry', 'fOverflow', 'fInc',
     'fDec', 'fMul', 'fMulHU', 'fAnd', 'fOr', 'fXor', 'fEqual',
     'fLess', 'fLower', 'fSnd']],
  ('ag32', 'shiftT'): [(c, []) for c in
    ['shiftLL', 'shiftLR', 'shiftAR', 'shiftRor']],
  ('ag32', 'reg_immT'): [('Imm', ['(6)word']), ('Reg', ['(6)word'])],
  ('ag32', 'instruction'): [
    ('Accelerator', ['(6)word#reg_immT']),
    ('In', ['(6)word']),
    ('Interrupt', []),
    ('Jump', ['funcT#(6)word#reg_immT']),
    ('JumpIfNotZero', ['funcT#reg_immT#reg_immT#reg_immT']),
    ('JumpIfZero', ['funcT#reg_immT#reg_immT#reg_immT']),
    ('LoadConstant', ['(6)word#bool#(23)word']),
    ('LoadMEM', ['(6)word#reg_immT']),
    ('LoadMEMByte', ['(6)word#reg_immT']),
    ('LoadUpperConstant', ['(6)word#(9)word']),
    ('Normal', ['funcT#(6)word#reg_immT#reg_immT']),
    ('Out', ['funcT#(6)word#reg_immT#reg_immT']),
    ('ReservedInstr', []),
    ('Shift', ['shiftT#(6)word#reg_immT#reg_immT']),
    ('StoreMEM', ['reg_immT#reg_immT']),
    ('StoreMEMByte', ['reg_immT#reg_immT']),
  ],
}

# the records of such a theory: the fields in the order of the
# source and the type of each, as tools/db.py reads them off a
# Datatype block of a theory that is ported
EXTRA_RECORDS = {
  ('ag32', 'ag32_state'): [
    ('CarryFlag', 'bool'),
    ('MEM', '(32)word->(8)word'),
    ('OverflowFlag', 'bool'),
    ('PC', '(32)word'),
    ('R', '(6)word->(32)word'),
    ('data_in', '(2)word'),
    ('data_out', '(10)word'),
    ('io_events', '((32)word->(8)word)list'),
  ],
}

EXTRA_DEFS = [
  ('x64_target', 'x64_target'), ('arm8_target', 'arm8_target'),
  ('cv_std', 'cv_rep'), ('backend_arm8_cv', 'e_sf'),
  ('decProg', 'AST_DEC_TYPE'), ('decProg', 'AST_DEC_v'),
  ('decodeProg', 'BACKEND_CONFIG_TYPE'),
  ('decodeProg', 'BACKEND_CONFIG_v'),
  ('compiler32Prog', 'compiler32_prog'),
  ('compiler64Prog', 'compiler64_prog'),
] + [(t + 'Bootstrap', c) for t in ('ag32', 'arm8', 'x64', 'x64_32')
     for c in ('code', 'data', 'conf', 'oracle', 'info')] + [
  ('rat', 'RATN'), ('rat', 'RATD'),
  # constants that the source makes with ML code (EXTRA_BEFORE)
  ('fsFFI', 'decode'), ('clFFI', 'decode'),
  ('setModel', 'is_V'), ('setModel', 'V_mem_rep'),
  ('setModel', 'mk_V'), ('setModel', 'dest_V'),
  ('setModel', 'V_choice'), ('setModel', 'V_indset'),
  ('walk', 'vwalk'), ('walkstar', 'walkstar'),
  ('walkstar', 'oc'), ('unifDef', 'unify'),
  # the four names of the Silver model that the sources write and
  # whose value is the ML of the file L3 generated: ml/lib/ag32.ml
  # declares them, as the port declares the six encoders
  ('ag32', 'Encode'), ('ag32', 'Decode'),
  ('ag32', 'Run'), ('ag32', 'Next'),
] + [('ag32', "dfn'" + c) for c in
     ['Accelerator', 'In', 'Interrupt', 'Jump', 'JumpIfNotZero',
      'JumpIfZero', 'LoadConstant', 'LoadMEM', 'LoadMEMByte',
      'LoadUpperConstant', 'Normal', 'Out', 'Shift', 'StoreMEM',
      'StoreMEMByte']]

# the HOL Light constant that an infix of HOL4 means where no
# CakeML source overloads it with one of its own; a source that does
# (bvl_to_bvi overloads ++ with SmartAppend) has the port declare
# that overload before its definitions and this one after them, so
# that the files that come after mean this one again
BASE_INFIX_CONST = {'++': 'APPEND'}

# definitions in which the numerals are integers or reals, not
# natural numbers (HOL Light writes both as &n; the exponent of pow,
# EXP and ** stays a natural number)
INT_NUMERALS = set([
  ('RuntimeProg', 'fullGC_def'),
  ('multiword', 'i2mw_def'),
  ('multiword', 'int_op_def'),
  ('binary_ieee', 'float_is_zero_def'),
  ('binary_ieee', 'float_round_with_flags_def'),
  ('binary_ieee', 'float_to_int_def'),
  ('binary_ieee', 'float_add_def'),
  ('binary_ieee', 'float_sub_def'),
  ('binary_ieee', 'float_mul_def'),
  ('binary_ieee', 'float_div_def'),
  ('binary_ieee', 'float_mul_add_def'),
  ('integer_word', 'toString_def'),
  ('backend_common', 'small_enough_int_def'),
  ('bvl_const', 'SmartOp2_def'),
  ('clos_op', 'int_op_def'),
  ('integer_word', 'fromString_def'),
  ('semanticPrimitives', 'copy_array_def'),
  # the number of the instruction that the intervals start from
  # is the integer 0
  ('linear_scan', 'get_intervals_ct_def'),
  ('linear_scan', 'get_intervals_ct_monad_def'),
  # the size of a clash tree is an integer (2i and 1i in the
  # first two clauses)
  ('linear_scan', 'size_of_clash_tree_def'),
  # the IntT arm compares the integer v2 with 0
  ('semanticPrimitives', 'do_arith_def'),
  # the elements of the list are the integers of an int spt
  ('linear_scanProof', 'sptree_eq_list_def'),
  # the number of the arguments of a closure is the integer of
  # bvlSem's Number
  ('clos_to_bvlProof', 'unpack_closure'),
])

# the variables of the statement of a theorem that hold an
# integer, where nothing in the statement says so: the port writes
# the numerals that they are compared with as integers then.  The
# entries come from what HOL Light says of a statement that it
# cannot typecheck ("n cannot have type num and int
# simultaneously"), which tools/mkintvars.py turns into this
# table.
# the statements whose type variables the port leaves out: HOL4
# unifies the type variables that a statement writes and HOL Light
# does not, so a statement about two states of types ('a,'b) and
# ('c,'d) whose fields have to agree does not typecheck there.
# Without the annotations HOL Light infers the types, which are
# the ones that HOL4 gives the theorem.
# a name that one statement means another constant by: HOL4's
# set_relationTheory has a domain and a range of a relation, which
# the port cannot have under those names (sptree's domain is what
# the port means by domain everywhere else), and HOL4's GSPEC
# takes a function to a pair while HOL Light's takes a predicate.
# The library layer has them under a name of their own and the
# statements that mean them say so here.
THM_NAMES = {
  # the return of these is the overload of compute_eval
  ('compute_pmatch', 'do_arith_PMATCH'): {'return': 'st_ex_return'},
  ('compute_pmatch', 'do_reln_PMATCH'): {'return': 'st_ex_return'},
  ('inferProg', 'ty_var_name_eq'): {'concat': 'mlstring_concat'},
  ('candle_kernel_perms', 'perms_ok_filter_v'):
    {'filter_v': 'ListProg_filter_v'},
  ('to_closProg', 'num_abs_intro'): {'Num': 'num_of_int'},
  # the const_list of a compute expression, next to holSyntax's
  ('computeProof', 'const_list_imp_cexp_consts_ok'):
    {'const_list': 'compute_const_list'},
  # the variable free, where clos_known has a function of the name
  ('data_to_word_memoryProof', 'memory_rel_do_build_const'):
    {'free': 'free'},
  ('word_to_stackProof', 'word_to_stack_compile_lab_pres'):
    {'extract_labels': 'extract_labels'},
  ('compiler64Prog', 'semantics_compiler64_prog'):
    {'init_state': 'ml_prog_init_state'},
  # the Num of an integer, where the scope has the one of compute_syntax
  ('to_word32Prog', 'assign_rw'): {'Num': 'num_of_int'},
  ('to_word32Prog', 'Smallnum_alt'): {'Num': 'num_of_int'},
  ('to_word64Prog', 'assign_rw'): {'Num': 'num_of_int'},
  ('to_word64Prog', 'Smallnum_alt'): {'Num': 'num_of_int'},
  ('arm8Prog', 'Num_rw'): {'Num': 'num_of_int'},
  # the list that LPREFIX takes is a lazy one, so the fromList of
  # this is llist's and not sptree's
  ('dataProps', 'semantics_Div_IMP_LPREFIX'): {'fromList': 'fromList'},
  # the prog_size of these is the one of the language the seqs
  # are of, which the port read as labLang's
  ('presLang', 'MEM_append_data_seqs'):
    {'prog_size': 'data_prog_size'},
  ('presLang', 'list_size_append_data_seqs'):
    {'prog_size': 'data_prog_size'},
  ('presLang', 'MEM_append_stack_seqs'):
    {'prog_size': 'stack_prog_size'},
  ('presLang', 'list_size_append_stack_seqs'):
    {'prog_size': 'stack_prog_size'},
  ('presLang', 'MEM_append_word_seqs'):
    {'prog_size': 'word_prog_size'},
  # presLang reads five languages, so an auxiliary size function
  # of one name is a different one in each of its theorems: the
  # name says the size itself here
  ('presLang', 'MEM_pat_size'):
    {'pat1_size': 'list_size flat_pat_size'},
  ('presLang', 'MEM_funs_size'):
    {'exp1_size': 'list_size (pair_size mlstring_size'
                  ' (pair_size mlstring_size flat_exp_size))'},
  ('presLang', 'MEM_exps_size'):
    {'exp6_size': 'list_size flat_exp_size'},
  ('presLang', 'MEM_pats_size'):
    {'exp3_size': 'list_size (pair_size flat_pat_size'
                  ' flat_exp_size)'},
  ('presLang', 'MEM_clos_exps_size'):
    {'exp3_size': 'list_size clos_exp_size'},
  ('presLang', 'MEM_bvl_exps_size'):
    {'exp1_size': 'list_size bvl_exp_size'},
  ('presLang', 'MEM_bvi_exps_size'):
    {'exp2_size': 'list_size bvi_exp_size'},
  # the fromList of a vector is the overload of its Vector that
  # HOL4's regexp_compiler makes, and llist has a fromList too
  ('mlvector', 'toList_fromList'): {'fromList': 'Vector'},
  # the compile that takes the word_to_word configuration is
  # word_to_word's, and backend has a compile of its own
  ('backend', 'to_word_thm'): {'compile': 'word_to_word_compile'},
  # the If of a wordLang program takes the comparison of asm,
  # where every other Equal of word_cse is an ordering's
  # (LOCAL_NAMES, which is of the whole file)
  ('word_cse', 'test_if_merge'): {'Equal': 'asm_Equal'},
  ('word_cse', 'test_if_merge_clobber'): {'Equal': 'asm_Equal'},
  # the toString of a number as a string of characters is
  # ASCIInumbers' num_to_dec_string, not mlint's of an mlstring
  ('mlint', 'fromString_helper'): {'toString': 'num_to_dec_string'},
  ('mlint', 'fromString_hd'): {'toString': 'num_to_dec_string'},
  ('mlint', 'toString_len'): {'toString': 'num_to_dec_string'},
  ('mlint', 'toString_len_1'): {'toString': 'num_to_dec_string'},
  # and as an mlstring it is num_to_str
  ('mlint', 'fromNatString_toString'): {'toString': 'num_to_str'},
  ('mlint', 'num_to_str_imp_cons'): {'toString': 'num_to_str'},
  # the Var, the Pair and the Const of these are the ones of the
  # term that unification is about (ml/lib/term.ml), not ast's
  ('unify', 'encode_eq_var'): {'Var': 'term_Var'},
  ('unify', 'swalk_encode_infer_ts_EQ_VAR'): {'Var': 'term_Var'},
  ('unify', 'svwalk_result_encodable'): {'Var': 'term_Var'},
  ('unify', 'subterm_thm'):
    {'Var': 'term_Var', 'Pair': 'term_Pair', 'Const': 'term_Const'},
  # these relate the partial collector with the full one, so the
  # gc_move_list and the heap_ok that take what to_gen_conf and
  # to_gen_state give are gen_gc's
  ('gen_gc_partial', 'gc_move_ref_list_simulation'):
    {'gc_move_list': 'gen_gc_gc_move_list'},
  ('gen_gc_partial', 'heap_ok_simulation'):
    {'gc_move_list': 'gen_gc_gc_move_list'},
  # the toList and the fromList of a sparse tree, where the name
  # resolves to the one of a lazy list (ml/lib/llist.ml)
  ('misc', 'tlookup_bij_suff'): {'toList': 'sptree_toList'},
  ('misc', 'tlookup_bij_iff'): {'toList': 'sptree_toList'},
  ('misc', 'lookup_fromList2'): {'fromList': 'sptree_fromList'},
  # the fromList of a sparse tree, where the one the name resolves
  # to is the fromList of a lazy list (ml/lib/llist.ml)
  ('misc', 'LIST_REL_lookup_fromList'): {'fromList': 'sptree_fromList'},
  ('misc', 'LIST_REL_lookup_fromList_MAP'):
    {'fromList': 'sptree_fromList'},
  ('misc', 'domain_rrestrict_subset'): {'domain': 'set_relation_domain'},
  ('misc', 'range_rrestrict_subset'): {'range': 'set_relation_range'},
  ('misc', 'TotOrd_num_cmp'): {'num_cmp': 'num_compare'},
  # HOL4's GSPEC takes a function to a pair of an element and a
  # condition, where HOL Light writes the set abstraction itself:
  # the statement is written with the abstraction (THM_PATCH) and
  # the name is what catches an occurrence that no patch reaches
  ('misc', 'GSPEC_o'): {'GSPEC': 'hol4_GSPEC'},
  ('cmlNTProps', 'IMAGE_GSPEC1'): {'GSPEC': 'hol4_GSPEC'},
  ('cmlNTProps', 'BIGUNION_singletons'): {'GSPEC': 'hol4_GSPEC'},
  ('gramProps', 'GSPEC_INTER'):
    {'GSPEC': 'hol4_GSPEC', 'S': 'hol4_S'},
  # the S of HOL4's combinTheory, which the port writes as the
  # lambda it stands for (THM_PATCH), under a name of its own
  # because a source uses the name for a variable
  ('word_allocProof', "LET_FORALL_ELIM'"): {'S': 'hol4_S'},
  # exp2_size is the size function that HOL4 generates for a list
  # of the expressions of bvi, which the port calls bvi_exp_size1
  # (tools/port.py writes a size prelude with that name)
  ('bvi_let', 'exp2_size_APPEND'): {'exp2_size': 'bvi_exp_size1'},
  ('bvi_letProof', 'exp_size_APPEND'): {'exp2_size': 'bvi_exp_size1'},
}

# the statements whose annotations say the same type with other
# type variables, which HOL4 unifies and HOL Light cannot (a type
# variable that a quotation writes is rigid there): the port writes
# the type variables of the first annotation of a type operator in
# every other annotation of it, which is the type that HOL4 gives
# the theorem.  THM_NO_TYVARS leaves such an annotation out
# instead, which loses the record type with it.
# the statements of the theorems that HOL4 binds to the value of an
# ML expression, where phase three has done the computation that
# the expression is: the statement is written in HOL4's notation
# and tools/port.py translates it like any other statement of the
# source.  PENDING.md says which of the 454 these are and why the
# rest are still pointers; the proof is a section of the file's
# proof store, under the name of the theorem.
# the theorems that HOL4 states as the value of an ML expression
# whose HOL Light counterpart the port writes but does not keep:
# it was run and it did not go through, and the reason is here.
# A rule that rewrites does not compute the same theorem in the
# two systems, because the simpsets differ, so the ones that go
# are the ones whose value HOL Light cannot reach.
NO_DERIVE = {
  # HOL4 takes the second conjunct of the first conjunct, and
  # the first conjunct of the port's statement is not a
  # conjunction: `hd' of the empty list
  ('semanticPrimitivesProps', 'pmatch_nsAppend_Match'):
    'cj 1 |> cj 2: the first conjunct is not a conjunction here',
  # the simplifier of HOL Light does not come back on the
  # statement of ptree_Expr, which is the biggest of the port
  ('cmlPtreeConversion', "ptree_Expr_def'"):
    'SRULE [] of ptree_Expr_def does not come back',
  # the read_while of the port is one equation with a match in
  # it, where HOL4's is two clauses: there is no first conjunct
  ('lexer_fun', 'read_while_EMPTY'):
    'CONJUNCT1 of a definition the port writes as a match',
}

# THM_MAP: the HOL Light name of a theorem that HOL4 names in an
# expression which computes a theorem, where the two systems have
# the theorem under different names.  A name that the two share is
# not here: tools/hl-idents.txt says which those are.
THM_MAP = {
  'LET_THM': 'LET_DEF',
  'FORALL_PROD': 'FORALL_PAIR_THM',
  'EXISTS_PROD': 'EXISTS_PAIR_THM',
  'pairTheory.FORALL_PROD': 'FORALL_PAIR_THM',
  'pairTheory.EXISTS_PROD': 'EXISTS_PAIR_THM',
  'combinTheory.o_DEF': 'o_DEF',
  'combinTheory.K_THM': 'K_DEF',
  'o_THM': 'o_THM',
  'K_THM': 'K_DEF',
  'ETA_THM': 'ETA_AX',
  'ETA_AX': 'ETA_AX',
  'IN_DEF': 'IN',
  'AND_IMP_INTRO': 'IMP_IMP',
  'pred_setTheory.IN_DEF': 'IN',
  'SPECIFICATION': 'IN',
}

THM_VALUE = {
  # compile_exp_def |> SRULE [compile_sing]: the compiled singleton
  # is a singleton, so the match of compile_exp reduces to its head
  ('bvi_let', 'compile_exp_eq'):
    '!x. compile_exp x = compile_sing [] 0 x',
  # evaluate_env_rel |> Q.SPECL [`xs`,`env`,`s1`,`[]`,`env`,`res`,
  # `s2`,`ys`,`0`] |> GEN_ALL |> SIMP_RULE (srw_ss()) [env_rel_def]:
  # env_rel [] 0 env env is env = DROP 0 env, which is T, so the
  # antecedent that is left is the evaluation and the type error
  # compile_exp_def |> SRULE [compile_eq]: the same for bvl_const,
  # whose compile_exp has no depth to carry
  ('bvl_const', 'compile_exp_eq'):
    '!x. compile_exp x = compile_sing [] x',
  # the same for bvl_const, whose env_rel takes no depth: env_rel
  # [] env env is env = env, so the antecedent that is left is the
  # evaluation and the type error
  ('bvl_constProof', 'compile_thm'):
    '!xs env (s1:(\'c,\'ffi) bvlSem$state) res s2 ys.'
    ' (evaluate (xs,env,s1) = (res,s2)) /\\'
    ' res <> Rerr (Rabort Rtype_error) ==>'
    ' (evaluate (compile [] xs,env,s1) = (res,s2))',
  ('bvi_letProof', 'compile_thm'):
    '!xs env (s1:(\'c,\'ffi) bviSem$state) res s2 ys.'
    ' (evaluate (xs,env,s1) = (res,s2)) /\\'
    ' res <> Rerr (Rabort Rtype_error) ==>'
    ' (evaluate (compile [] 0 xs,env,s1) = (res,s2))',
}

THM_TYVARS = set([
  # the two states of these are one state in HOL4: the result of
  # the do_app of the one is compared with a value of the other
  ('bvlProps', 'do_app_Rval_swap'),
  ('bvlProps', 'do_app_Rerr_swap'),
])

THM_NO_TYVARS = set([
  # the state of this one is of 'a and the ffi_state that it is
  # updated with of 'b, which the update unifies in HOL4
  ('evaluateProps', 'evaluate_ffi_intro'),
  ('bvi_inlineProof', 'do_app_state_swap_Rval'),
  ('bvi_inlineProof', 'do_app_state_swap_Rerr'),
  ('bviProps', 'do_app_cfg_swap_Rval'),
  ('bviProps', 'do_app_cfg_swap_Rerr'),
  ('bviProps', 'do_install_adj_orac'),
  ('bviProps', 'evaluate_adj_orac_rel'),
  ('closProps', 'evaluate_adj_orac'),
  ('dataProps', 'cut_state_opt_cc_co_full'),
  ('dataProps', 'cut_cc_co'),
  ('dataProps', 'evaluate_cc_co_only_diff'),
  ('flatProps', 'pmatch_state'),
])

THM_INT_VARS = {
  ('bvlSem', 'do_int_app_eq_some'): ['n2'],
  # the maps of the beginnings and the ends of the intervals of
  # linear_scan hold integers, so the 0 of the the that reads one
  # of them is an integer (the type of get_intervals says it, and
  # the table of the integer arguments of a constant says which
  # arguments are integers themselves and not which hold a map of
  # them)
  ('linear_scanProof', 'get_intervals_beg_less_end'):
    ['beg_in', 'end_in', 'beg_out', 'end_out'],
  ('data_to_word_assignProof', 'INT_EQ_NUM_LEMMA'): ['i'],
  ('data_to_word_assignProof', 'NONNEG_INT'): ['i'],
  ('data_to_word_assignProof', 'do_app_RefByte_eq'): ['i'],
  ('data_to_word_assignProof', 'evaluate_LoadBignum'): ['i'],
  ('data_to_word_assignProof', 'small_int_INT_MIN_MAX'): ['i'],
  ('data_to_word_assignProof', 'state_rel_Number_IMP'): ['i1'],
  # the i of this one is an integer in the source (`0i`), and
  # nothing else of the statement says a type, so the port read
  # the comparison as one of reals and the statement was false
  ('data_to_word_memoryProof', 'exists_num'): ['i'],
  ('data_to_word_memoryProof', 'memory_rel_Number_bignum_IMP'): ['i'],
  ('data_to_word_memoryProof', 'small_int_IMP_MIN_MAX'): ['i'],
  ('data_to_word_memoryProof', 'w2i_i2w_IMP'): ['i'],
  # the nout of this one is the number that
  # get_intervals_ct_aux gives, which is an integer: the table of
  # the integer arguments says the arguments of a constant and not
  # the components of its result
  ('linear_scanProof', 'get_intervals_ct_monad_aux_correct'):
    ['n', 'nout'],
  ('linear_scanProof', 'numset_list_add_if_gt_monad_correct'): ['v'],
  ('linear_scanProof', 'numset_list_add_if_lt_monad_correct'): ['v'],
  ('mlint', 'fromString_toString_Num'): ['n'],
  ('source_evalProof', 'Num_11'): ['i'],
}

# the constants of HOL4's own libraries that HOL4 hides from its
# parser (relationTheory and hrealScript both say Parse.hide "C"
# of combinTheory's C), so that a source writes the name for a
# variable of its own: the statements of a file that uses one are
# read with that constant hidden (db.hidden_for), and a
# definition that means the constant writes it qualified
# (mips_target's mips_enc is a combin$C of LIST_BIND)
# a name that HOL4 reads as a variable and the port has as a
# constant of HOL Light: relationTheory hides combinTheory's C
# from the parser of HOL4 (Parse.hide "C"), and HOL4 cannot have a
# constant called val at all, because val is a keyword of SML,
# while HOL Light's words library has one (the number of a word).
# The statements that write these names are read with the constant
# of HOL Light hidden (tools/db.py's hidden_for).
# a name the port has a constant of and HOL4 reads as a variable.
# A bare name is hidden in every theory whose statements write it;
# a key that names the theory is for a constant of HOL Light that
# one theory alone writes for a variable -- holSyntax's rule for a
# type definition is about the abs and the rep of it, and HOL
# Light's abs is the absolute value of a real
HOL4_HIDDEN = set(['C', 'val', ('holSyntax', 'abs')])

# HOL4's Definition foo[schematic] has a free variable in its
# body, which HOL4 makes the first argument of the constant:
# NTproperties defines nullableML and firstSetML for a grammar G
# that the clauses do not take, and cmlNTProps applies them to
# cmlG.  The port adds the variables of the list below as the
# first arguments of the constant, which it has to do itself: the
# port reads a definition as it stands, and a free variable in one
# is a definition that it cannot make (ml/CHEATS.md).
SCHEMATIC = {
  ('NTproperties', 'nullableML_def'): ['G'],
  ('NTproperties', 'firstSetML_def'): ['G'],
}

# the arguments of a definition that hold an integer, where no
# clause of it says so and the clauses would get different types
# (multiword's int_op adds its two arguments in one clause and
# compares them with &1 in another)
INT_ARGS = {
  # the two integers that the bignum operation is applied to
  ('data_to_word_bignumProof', 'int_op_def'): ['i', 'j'],
  ('multiword', 'int_op_def'): ['i', 'j'],
  # n is the number of the instruction, an integer; only the
  # type of P, which is applied to n - 1, says so
  ('linear_scan', 'check_number_property_def'): ['n'],
  ('linear_scan', 'check_number_property_strong_def'): ['n'],
  # n1 and n are the integers that a let or a do notation binds,
  # which the annotation of the argument n does not reach
  ('linear_scan', 'get_intervals_ct_aux_def'): ['n1'],
  ('linear_scan', 'get_intervals_ct_def'): ['n'],
  ('linear_scan', 'get_intervals_ct_monad_aux_def'): ['n1'],
  ('linear_scan', 'get_intervals_ct_monad_def'): ['n'],
  # the beginnings and the ends of the live intervals are
  # integers, which only the array that they come from says
  ('linear_scan', 'numset_list_add_if_lt_monad_def'):
    ['begr', 'v'],
  ('linear_scan', 'numset_list_add_if_gt_monad_def'):
    ['begr', 'v'],
  ('linear_scan', 'linear_reg_alloc_step_pass1_def'):
    ['rbeg', 'rend'],
  ('linear_scan', 'linear_reg_alloc_step_pass2_def'):
    ['rbeg', 'rend'],
}

# definitions whose result is an integer, where no clause of it
# says so (multiword's int_op has a clause whose right hand side
# is the &1 of an integer, which HOL Light reads as a real)
# the type of an argument of a definition, where the definition
# itself says it nowhere and the overloaded names in it are
# resolved by it
# FILE_PATCH: what a whole file of the port says wrong, which no
# rule of the resolution settles and a patch of every block of it
# would say over and over.  The key is the theory, the pattern is
# a regular expression over the text as the port lays it out
# (\s+ stands for the break of a line as well as for a space) and
# every spot that matches is patched.  An entry that matches
# nowhere in the file is reported in tools/warnings.txt
# the overloads of holSyntax that HOL4 declares more than once,
# which every theory that uses them inherits: HOL4 resolves
# which of them a place means by the type, and the port writes
# one of them everywhere, so what the overload is applied to is
# what says which it is.  266 places in nine files of Candle
HOLSYNTAX_SIGS = [
    (r'\(\\ctxt\.\s+alist_to_fmap\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+types_of_'
     r'upd\s+ctxt\)\)\s+ctxt\)\)\s+sig',
     r'FST sig'),
    (r'\(\\ctxt\.\s+alist_to_fmap\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+consts_of'
     r'_upd\s+ctxt\)\)\s+ctxt\)\)\s+sig',
     r'SND sig'),
    (r'\(\\ctxt\.\s+alist_to_fmap\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+types_of_'
     r'upd\s+ctxt\)\)\s+ctxt\)\)\s+thy',
     r'FST (FST thy)'),
    (r'\(\\ctxt\.\s+alist_to_fmap\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+consts_of'
     r'_upd\s+ctxt\)\)\s+ctxt\)\)\s+thy',
     r'SND (FST thy)'),
    (r'\(\\\(ctxt:holSyntax_update\s+list\)\.\s+\(\(\\ctxt\.\s+alist_to_fma'
     r'p\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+types_of_upd\s+ctxt\)\)\s+ctxt\)\)'
     r'\s+ctxt,\(\\ctxt\.\s+alist_to_fmap\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+c'
     r'onsts_of_upd\s+ctxt\)\)\s+ctxt\)\)\s+ctxt\)\)\s+thy',
     r'FST thy'),
    (r'\(\\ctxt\.\s+set_of_list\s+\(\(\\ctxt\.\s+FLAT\s+\(MAP\s+\(\\upd\.\s'
     r'+APPEND\s+\(axexts_of_upd\s+upd\)\s+\(conexts_of_upd\s+upd\)\)\s+ctx'
     r't\)\)\s+ctxt\)\)\s+thy',
     r'SND thy'),
]

FILE_PATCH = {
  'holSyntax': HOLSYNTAX_SIGS,
  'holSyntaxExtra': HOLSYNTAX_SIGS,
  'holSemantics': HOLSYNTAX_SIGS,
  'holSemanticsExtra': HOLSYNTAX_SIGS,
  'holBool': HOLSYNTAX_SIGS,
  'holBoolSyntax': HOLSYNTAX_SIGS,
  'holSoundness': HOLSYNTAX_SIGS,
  'holLightConsistency': HOLSYNTAX_SIGS,
  'compute_syntaxProof': HOLSYNTAX_SIGS,
  'compute_evalProof': HOLSYNTAX_SIGS,
  'word_to_stackProof': [
    (r'stackSem_set_var\s+0\s+c1\s*\(\s*stackSem_set_var\s+r\s+c\s+s\s*\)',
     r'wordSem_set_var 0 c1 (wordSem_set_var r c s)'),
    (r'\(\s*stackSem_set_var\s+r\s+c\s+s\s*\)',
     r'(wordSem_set_var r c s)'),
    (r'stackSem_word_exp\s+\(s:', r'wordSem_word_exp (s:'),
    (r'stackSem_get_var\s+\(THE\s+\(ALOOKUP\s+moves',
     r'wordSem_get_var (THE (ALOOKUP moves'),
    # stackLang's Overload const_inst is a lambda, which the port
    # expands where it is used and resolves in the scope of the
    # file that uses it: the Inst of it is stackLang's, which this
    # file (about wordLang and stackLang both) does not say
    (r'(\(\\r w\.\s+)word_Inst(\s+\(asm_Const r w\)\))',
     r'\1stack_Inst\2'),
    # and the clock that this writes is the one of a stackSem
    # state, which the bare t does not say
    (r'\bstate_clock_fupd\b', r'stackSem_state_clock_fupd'),
  ],
  # the get_var of dataSem takes the locals and the one of wordSem
  # takes the state, so a get_var of the locals of a dataSem state
  # is dataSem's wherever these two files write one (the arity of
  # the two is the same, and nothing else tells them apart)
  'data_to_word_gcProof': [
    (r'wordSem_(get_vars?)(\s+\S+\s+\(dataSem_state_locals)',
     r'dataSem_\1\2'),
  ],
  'data_to_word_assignProof': [
    # the state that these read the code of is a wordSem one: the
    # left hand side of each says so and the right hand side,
    # which is the bare s, does not
    (r'(wordSem_state_code\s+\((?:wordSem_set_var r v s'
     r'|wordSem_push_env x y s)\)\s*=\s*)dataSem_state_code',
     r'\1wordSem_state_code'),
    (r'wordSem_(get_vars?)(\s+\S+\s+\(dataSem_state_locals)',
     r'dataSem_\1\2'),
    # and the cut_env of a single set of names is dataSem's, where
    # wordSem's takes the pair of them that cut_envs takes
    (r'wordSem_cut_env(\s+kept_names\s+s_locals)', r'dataSem_cut_env\1'),
  ],
}

ARG_TYPES = {
  # the second state is one of stackSem as well, which the
  # accessors that the two are compared with do not say
  ('stack_removeProof', 'state_rel_def'):
    {'s2': "('a,'c,'ffi)stackSem_state"},
  # the state that this makes the initial one of is stackSem's,
  # which the overloaded accessors in it do not say
  ('stack_allocProof', 'make_init_def'):
    {'s': "('a,'c,'ffi)stackSem_state"},
  # the compiler of orac_rel_inner takes the v of
  # semanticPrimitives, where the v of this theory is flatSem's
  ('source_to_flatProof', 'orac_rel_inner_def'):
    {'s_compiler': 'compiler_fun'},
}

# definitions whose clauses HOL4 writes with <=>, although what
# they give is not a truth value: HOL4's <=> is its = at any
# type, HOL Light's is the one of the booleans
IFF_EQ = set([
  # word_mem_eq gives a bool option
  ('data_to_word_memoryProof', 'word_mem_eq_def'),
])

INT_RESULT = set([
  ('multiword', 'int_op_def'),
  # the size of a clash tree is an integer, which only the
  # numerals of the first two clauses say
  ('linear_scan', 'size_of_clash_tree_def'),
])

# definitions whose <=> is plain equality, not the equality of two
# propositions: HOL4's <=> is its = with another precedence, and a
# source may write it where the two sides are not of type bool,
# which HOL Light's <=> does not allow
IFF_IS_EQ = set([
  # the two sides are of type (α wordLang$prog) option
  ('word_alloc', 'oracle_colour_ok_def'),
  # ordav compares two variables of a term of the Candle kernel
  # and gives an ordering, which HOL4 may write its iff at because
  # the iff of HOL4 is its equality with another precedence and no
  # type of its own.  The alpha_lt beside it does give a boolean,
  # and so do the four comparisons of mlstring and toto's TotOrd,
  # which are the only other definitions of the scope that write
  # the iff with an ordering anywhere in them
  ('holSyntax', 'ordav_def'),
  # and extends is a relation between two contexts, which HOL4
  # writes its iff at the same way: `extends ⇔ RTC (...)`
  ('holSyntax', 'extends_def'),
])

# definitions in which a ~ without an argument ($~) is the negation
# of an integer, which HOL Light writes --
INT_NEG = set([
  ('mlint', 'fromString_def'),
])

# definitions in which a prefix ~ is the complement of a word, not
# the negation of a proposition
# definitions where ++ is the append of two lists, which the
# source overloads with the choice of a monad: the port writes
# APPEND there, because nothing says the type of the two sides
# a block in which ++ is the append of lists although the source
# overloads ++ with something of its own: True where every ++ of
# the block is, and the texts of the left operands that are
# where only some of them are (bvl_to_bvi's compile_exps appends
# two lists of expressions and two app_lists in one clause,
# c1 ++ c2 and aux1 ++ aux2)
# LightCake's proof kit is HOL4's tactic style, and this port does
# not take it: a name of that kit never counts as one this port has
# (tools/lightcake.py), so a proof that uses one is left out.  The
# ones below are the exception -- where this port, or HOL Light
# itself, has a tactic that does the same work, the import writes
# that one and the proof comes across.  The value is OCaml text, so
# it can be a tactic built out of several.
#
# What is deliberately NOT here: HOL4's stateful simpset (rw, fs,
# simp, gvs), which this port writes out instead (PORTING-GUIDE
# entry 7), and the case constants (pair_CASE, option_CASE,
# case_eq and the rest), which are a way of writing a case split
# that HOL Light does not share -- it writes `match` (entry 117).
KIT_MAP = {
  # this port has one of its own under the same name
  'EVERY_CASE_TAC': 'EVERY_CASE_TAC',
  'PAIRARG_TAC': 'PAIRARG_TAC',
  # HOL4's Cases_on, which this port spells out
  'CASES_ON': 'CASES_ON_TAC',
  # rveq is HOL4's "reverse the variable equations", and this
  # port's VAR_EQ_TAC does one of them
  'RVEQ_TAC': '(REPEAT VAR_EQ_TAC)',
  # HOL4's imp_res_tac and res_tac, which LightCake rebinds to
  # swallow a failure.  HOL Light has neither name: what it has
  # is IMP_RES_THEN, and these are what the two say with it
  'IMP_RES_TAC': 'RES_ASSUME',
  'RES_TAC': 'RES_ASSUME_ALL',
}


# the files that enable the option monad and write its choice as
# ++: there the port writes OPTION_CHOICE, and PLAIN_APPEND below
# names the blocks of them whose ++ is the append of two lists
# after all.  Every other file that enables a monad uses ++ for
# the append only (reg_alloc, inferScript, the two proof theories
# of the register allocators), so there the append is what ++ is.
MONAD_CHOICE = set([
  'cmlPtreeConversion',
  'fromSexp',
])


PLAIN_APPEND = {
  # the bindings that the two patterns of a pattern list bind
  ('infer', 'infer_p_def'): True,
  # a hex digit is a list of characters, and so is what is put
  # in front of the escape
  ('jsonLang', 'n_rev_hex_digs'): True,
  ('jsonLang', 'encode_str_def'): True,
  # the code of a clause is a list of expressions; only the
  # auxiliary code beside it is an app_list
  ('bvl_to_bvi', 'compile_exps_def'): set(['c1']),
  # this one stands in front of the Overload that makes ++ the
  # SmartAppend of an app_list, so its one ++ is the list append
  # (HOL4 bvl_to_bviScript.sml:298 against 323)
  ('bvl_to_bvi', 'compile_op_def'): True,
  # stubs gives a list and append turns the app_list of the code
  # into one, so this ++ joins two lists where every other ++
  # after the Overload joins two app_lists
  # (HOL4 bvl_to_bviScript.sml:517)
  ('bvl_to_bvi', 'compile_prog_def'): True,
  # the file enables the option monad, so its ++ is the choice of
  # two parses; these five are the append of two lists
  # (HOL4 cmlPtreeConversionScript.sml:184, 595, 811, 816, 1100)
  ('cmlPtreeConversion', 'ptree_linfix_def'): set(['front']),
  # the key is the name of the OCaml binding, so Papply_def
  # is papply_def (HOL Light's parser takes no binding that
  # starts with a capital and has no other)
  ('cmlPtreeConversion', 'papply_def'): set(['args']),
  ('cmlPtreeConversion', 'mkAst_App_def'): set(['args']),
  ('cmlPtreeConversion', 'ptree_Expr_def'): set(['fdecs']),
  # the alist of a namespace, which the monad of the file does not
  # touch (HOL4 inferScript.sml:1256)
  ('infer', 'ns_to_alist_def'): True,
  # the two ++ of this one are the escape in front of the rest of
  # the string; every other ++ of fromSexp is the choice of two
  # parses (HOL4 fromSexpScript.sml:138-139)
  ('fromSexp', 'encode_control_def'): True,
}

WORD_NOT = set([
  ('arm7Prog', 'notw'),
  ('arm8Prog', 'notw'),
  ('riscvProg', 'notw2w'),
  ('binary_ieee', 'float_negate_def'),
  ('wordLang', 'word_op_def'),
  # these state the word of all ones as ~0w
  ('word_inst', 'op_consts_def'),
  ('data_to_word', 'tag_mask_def'),
  ('data_to_word', 'all_ones_def'),
  ('data_to_word', 'assign_WordFromInt_def'),
  ('data_to_word', 'comp_def'),
  ('word_bignum', 'SeqTempImmNot_def'),
  # the statement about that definition says Word (~w) of a word
  # as well
  ('word_bignumProof', 'evaluate_SeqTempImmNot'),
])

# definitions in which the same variable name has different types in
# different clauses, which HOL4 allows (it typechecks every clause on
# its own) and one HOL Light quotation does not; the port writes the
# clauses as separate quotations
# CLAUSE_BY_FUNCTION: the clauses of each member of a family in a
# quotation of its own.  What clashes is a variable that stands
# in the clauses of one member and of another, which the model of
# tools/port.py's clause_clash does not see; a clause of its own
# for each (CLAUSE_FORM) would be a quotation for every line of
# the biggest definition of the port.
CLAUSE_BY_FUNCTION = set([
  # the args of closSem's evaluate is the argument list of an App
  # in its own clauses and the list of values that evaluate_app
  # takes in the clauses of that one
  ('closSem', 'evaluate_def'),
])


CLAUSE_FORM = set([
  # the w of StoreGlob is a 5 word and the one of a handler an 'a word
  ('pan_passes', 'crep_prog_to_display_def'),
  ('ast', 'every_exp_def'),
  # compile_pat reads an ast pattern and builds a flatLang one,
  # and the two have the same constructor names: the clause form
  # is what lets CON_BODY say that the right hand side is the
  # flatLang one
  ('source_to_flat', 'compile_pat_def'),
  # a variable of these has one type in the clauses of one of the
  # functions and another in those of the next, which only shows
  # in the right hand sides, where clause_clash does not look.
  ('bvi_tmc', 'bvi_to_cb_aux_def'),
  # every clause of this says the arguments of a constructor as
  # a0, a1, a2 and a3, which is a dozen types for one name over
  # the definition; a clause of its own for each is what it
  # takes, and flatSem's exp_alt_size reads the same way
  ('closSem', 'exp_alt_size_def'),
  ('flatSem', 'exp_alt_size_def'),
  # the t of this one is the tra of a Raise and the varN of a
  # Fun, which the model of the clash does not see because the
  # constructors of the clauses are of two theories
  ('flatProps', 'set_globals_def'),
  # and its vs is the value list of a Conv and the environment
  # of a Closure
  ('flatProps', 'v_container_xs_def'),
  # and the es of this is a list of expressions in one clause and
  # a list of pairs in another, which only a MAP of a body says
  ('presLang', 'exp_to_display_def'),
  ('presLang', 'flat_to_display_def'),
  ('source_to_flat', 'compile_exp_def'),
  # the first argument of this is the name of a nonterminal in one
  # clause and the label of a parse tree node in another, which
  # only the INL of a right hand side says
  ('cmlPtreeConversion', 'ptree_Type_def'),
  # the n of this one is the value of a successful parse in one
  # clause and the error message in the other, so one quotation
  # makes the constant take a mlstring + mlstring where the
  # source gives it an 'a + mlstring
  ('compiler', 'get_err_str_def'),
  # the v of this one is the register the first clause deletes
  # and the word the second one writes, so the two clauses do not
  # typecheck together
  ('word_bignumProof', 'reg_write_def'),
])

# definitions whose clauses overlap, so that they depend on HOL4's
# first match semantics; they are ported as one clause with a
# `match', which has the same semantics in HOL Light
MATCH_FORM = set([
  ('mergesort', 'mergesortN_def'),
  ('mergesort', 'mergesortN_tail_def'),
  ('mergesort', 'merge_def'),
  ('mergesort', 'merge_tail_def'),
])

# definitions of a family whose clauses overlap in one of the
# functions only: a match is one clause, so it cannot define a
# family (the two functions would share the variables that HOL
# Light's pattern matching makes, and their types clash), and what
# the port writes is the list of clauses of the definition with the
# clauses of the named constants written as one clause with a match
# each.  The text is the comment that goes over the definition.
# how a definition is made, where the way that a run harvested
# (tools/strategies.py) does not work when a file says it: the
# relation that the run found is printed and read back, and a
# name of it may mean something else in the file's own scope
# than it did in the session of a run, where every theory is.
# (theory, constant) -> (strategy, whether the termination is
# assumed, the relation), as tools/strategies.py has them; the
# empty relation leaves the way to find its own.
WAY = {
}


MATCH_CLAUSES = {
  # the mutual vb_eq_size/vb_eq_size_list of
  # data_to_word_memoryProof, which is the same shape as the do_eq
  # above: the last clause of each catches what the earlier ones
  # have already given a value, and as a list of clauses that is
  # inconsistent (`vb_eq_size refs (Number n1) (Number n2)` is
  # both `SOME (1,n1 = n2)` and `NONE`)
  ('data_to_word_memoryProof', 'vb_eq_size_def'):
    (['vb_eq_size', 'vb_eq_size_list'], """
(* the clauses of the source overlap -- the last one says NONE of a
   pair that an earlier one has already given a value -- and HOL4
   takes the first that matches, so the port writes them as a
   match, which takes the first arm (see ml/lib/define.ml, "A
   definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
(* The two functions are mutual, so define_mutual is the strategy
   that makes them (define_prim_rec and define_match each want one
   function, and define_match a scrutinee that is an argument and
   not a pair of two), and two things stood in its way.  The
   measure that the machinery guesses reads the components of the
   tuple with FST and SND, and the match of such a measure does
   not reduce, which leaves TERM_TAC with `dataSem_v_size v1' <
   list_size dataSem_v_size x2`; the measure above says the
   components by their patterns instead, and then TERM_TAC
   discharges the nine conditions of the mutual encoding.  And the
   OPTION_MAP of the first clause has a paired lambda, which
   define_mutual's last step depaired on the clause as it was
   given while the specification of the mutual function kept it,
   so the two sides of the clause differed by that one lambda
   (ml/lib/define.ml, "the depairing above was applied to the
   clause as it was given"). *)
"""),
  # the mutual do_eq/do_eq_list of the five semantics: the last
  # clause of each catches the pairs that the earlier ones have
  # already given a value, and the port did not see it (the
  # clauses are written out one by one and the overlap is between
  # two of them, not between a clause and a catch-all of the same
  # shape), so a list of clauses would be inconsistent
  # vs_depth of dataSem: the second clause catches every value,
  # the Block of the first one among them, so a list of clauses
  # would be inconsistent (`vs_depth (Block ts t ls)` is both
  # `vs_depth_list ls` and 0)
  ('dataSem', 'vs_depth_def'): (['vs_depth'], """
(* the clauses of the source overlap -- the second one says 0 of
   every value, the Block of the first one among them -- and HOL4
   takes the first that matches, so the port writes them as a
   match, which takes the first arm (see ml/lib/define.ml, "A
   definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
"""),
  ('dataSem', 'do_eq_def'): (['do_eq', 'do_eq_list'], """
(* the clauses of the source overlap -- a later one says
   Eq_type_error of a pair that an earlier one has already given a
   value -- and HOL4 takes the first that matches, so the port
   writes them as a match, which takes the first arm (see
   ml/lib/define.ml, "A definition whose clauses overlap").  As a
   list of clauses they would be inconsistent. *)
"""),
  ('bvlSem', 'do_eq_def'): (['do_eq', 'do_eq_list'], """
(* the clauses of the source overlap -- a later one says
   Eq_type_error of a pair that an earlier one has already given a
   value -- and HOL4 takes the first that matches, so the port
   writes them as a match, which takes the first arm (see
   ml/lib/define.ml, "A definition whose clauses overlap").  As a
   list of clauses they would be inconsistent. *)
"""),
  ('closSem', 'do_eq_def'): (['do_eq_list'], """
(* the clauses of do_eq_list overlap -- the last one says Eq_val F
   of the two lists that the first two have already given a value
   -- and HOL4 takes the first that matches, so the port writes
   them as a match, which takes the first arm (see ml/lib/define.ml,
   "A definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
"""),
  ('flatSem', 'do_eq_def'): (['do_eq_list'], """
(* the clauses of do_eq_list overlap -- the last one says Eq_val F
   of the two lists that the first two have already given a value
   -- and HOL4 takes the first that matches, so the port writes
   them as a match, which takes the first arm (see ml/lib/define.ml,
   "A definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
"""),
  ('semanticPrimitives', 'do_eq_def'): (['do_eq_list'], """
(* the clauses of do_eq_list overlap -- the last one says Eq_val F
   of the two lists that the first two have already given a value
   -- and HOL4 takes the first that matches, so the port writes
   them as a match, which takes the first arm (see ml/lib/define.ml,
   "A definition whose clauses overlap").  As a list of clauses they
   would be inconsistent. *)
"""),
}

# an explicit termination relation, where HOL Light cannot guess one
# and the HOL4 source does not give one either
# TERMINATION: the tactic that proves the termination condition of
# a definition, written by hand (phase three).  It goes where the
# CHEAT_TAC of the first pass goes; the definition is then made for
# real, and the next run says so, because the cheat list comes out
# of ml/CHEATS.md, which a run writes.
TERMINATION = {
  # the mutual definition of compile_sing and compile_list: the
  # relation that HOL4 gives discharges its conditions once the two
  # size facts of EXTRA_BEFORE are in cake_term_facts, so nothing
  # is left over -- and what the port writes here is the tactic it
  # would prove a leftover with, not a cheat
  ('bvi_let', 'compile_sing_def'): 'TERM_TAC',
  # the four loops over the words of the memory: their measure is
  # the counter, which every step takes down by a constant, and
  # what the condition then asks for is the word arithmetic of
  # VAL_WORD_SUB_1_LT and VAL_WORD_SUB_4_LT (ml/lib/lemmas.ml, in
  # cake_term_lemmas) and of VAL_WORD_SUB_2_LT (EXTRA_BEFORE of
  # word_xor_bytes_def below, because it is about good_dimindex,
  # which the library layer does not have).  With those among the
  # lemmas TERM_TAC discharges the conditions itself, and the
  # admissibility of the three whose call is under an OPTION_BIND
  # as well (AGREE_TAC proves the step of the measure with
  # TERM_TAC again)
  # v_same_type recurses under a LIST_REL, whose admissibility the
  # library layer has no proforma of: with the one of EXTRA_BEFORE
  # registered, the measure of the source leaves nothing over
  ('data_to_word_memoryProof', 'v_same_type_def'): 'TERM_TAC',
  ('data_to_word_memoryProof', 'word_cmp_loop_def'): 'TERM_TAC',
  ('data_to_word_memoryProof', 'word_copy_fwd_def'): 'TERM_TAC',
  ('data_to_word_memoryProof', 'word_copy_bwd_def'): 'TERM_TAC',
  ('data_to_word_memoryProof', 'word_xor_bytes_def'): 'TERM_TAC',
  # the loop that compares two values: the measure of HOL4 is the
  # limit, which a step takes down by one -- but the limit that the
  # step gives back is the one the nested call gives, and that one
  # is no greater than the limit it was given (fix_clock_IMP, which
  # EXTRA_BEFORE puts among cake_term_facts, as the semantics files
  # do with theirs).  With that fact TERM_TAC discharges the
  # conditions, which is HOL4's `imp_res_tac fix_clock_IMP`
  ('data_to_word_memoryProof', 'word_eq_def'): 'TERM_TAC',
}

# the definitions whose termination the port proves with the
# relation that HOL4 gives, handed straight to define_single.  This
# was the way round a fault of the chain of strategies that the
# port no longer has: a strategy it tried before the relation
# declared the constant and then failed, after which nothing more
# was tried and the definition was assumed.  A file says the way
# it is made now (define_wf), so the entries here only hold: with
# the relation
# first there is no cheat and no axiom.
DEFINE_REL = set([
  # the Let clause compiles the body in an environment that the
  # result of the first recursive call builds, and the measure of
  # HOL4's relation is on the third argument alone, so the nested
  # call's condition does not mention the environment at all.  What
  # the conditions need besides the size theorems is the two facts
  # that EXTRA_BEFORE adds to cake_term_facts below.
  ('bvi_let', 'compile_def'),
  # and the same definition one language down: the Let clause of
  # bvl_const's compile builds the environment of its nested call
  # out of the result of the first one, and the measure of the
  # relation is on the list it compiles, which that does not touch
  ('bvl_const', 'compile_def'),
])

MEASURE = {
  # the counter of the loop that compares the words of two bignums.
  # HOL4's Definition guesses the measure of this one (its source
  # gives no Termination), and the port gives it here, with the
  # lemmas of ml/lib/lemmas.ml for the word arithmetic of the
  # condition (VAL_WORD_SUB_1_LT)
  ('data_to_word_memoryProof', 'word_cmp_loop_def'):
    'MEASURE (w2n o FST)',
  # the elements of the vector that are left, which HOL4 gives in
  # the Termination of the definition
  ('mlvector', 'toList_aux_def'): 'MEASURE (\\(vec,n). length vec - n)',
  # the measure is the size of the expression; without it the port
  # searches through the candidates, which takes minutes here
  ('mergesort', 'mergesortN_def'): 'MEASURE (\\(R,n,l). n)',
  ('mergesort', 'mergesortN_tail_def'):
    'MEASURE (\\(negate,R,n,l). n)',
  # the size function of a list of the expressions of a language,
  # which HOL4 writes as the auxiliary size function of the
  # family (exp1_size of bvl, exp2_size of bvi, exp3_size of
  # closLang, exp6_size of flatLang) and the port with list_size
  ('bvi_let', 'compile_def'):
    'MEASURE (list_size bvi_exp_size o SND o SND)',
  ('bvl_const', 'compile_def'):
    'MEASURE (list_size bvl_exp_size o SND)',
  # the mutual vb_eq_size/vb_eq_size_list, which recurses on the
  # first value and on the first list of values.  HOL4's Definition
  # guesses it (its source gives no Termination); the port gives it
  # here, because the candidate that the machinery guesses reads
  # the components with FST and SND and the match of the measure
  # then does not reduce, which leaves TERM_TAC with
  # `dataSem_v_size v1' < list_size dataSem_v_size x2`
  ('data_to_word_memoryProof', 'vb_eq_size_def'):
    'MEASURE (\\x. match x with'
    ' INL (refs,v1,v2) -> dataSem_v_size v1'
    ' | INR (refs,l1,l2) -> list_size dataSem_v_size l1)',
  ('bvl_to_bvi', 'global_count_sing_def'):
    'MEASURE (\\x. match x with INL e -> bvl_exp_size e'
    ' | INR es -> list_size bvl_exp_size es)',
  ('clos_call', 'calls_def'):
    'MEASURE (list_size clos_exp_size o FST)',
  ('clos_op', 'lift_exps_def'):
    'MEASURE (\\(xs,n,binds). list_size clos_exp_size xs)',
  ('clos_to_bvl', 'compile_exps_def'):
    'MEASURE (list_size clos_exp_size o FST o SND)',
  ('clos_to_bvl', 'compile_exp_sing_def'):
    'MEASURE (\\x. match x with INL (_7,e,_8) -> bvl_exp_size e'
    ' | INR (_9,es,_10) -> list_size clos_exp_size es)',
  ('clos_to_bvl', 'get_src_names_def'):
    'MEASURE (list_size clos_exp_size o FST)',
  ('clos_to_bvl', 'get_src_names_sing_def'):
    'MEASURE (\\x. match x with INL (e,_70) -> clos_exp_size e'
    ' | INR (es,_71) -> list_size clos_exp_size es)',
  ('flat_to_clos', 'compile_def'):
    'MEASURE (list_size flat_exp_size o SND)',
  ('bvlProps', 'bVarBound_def'):
    'MEASURE (list_size bvl_exp_size o SND)',
  ('bvlProps', 'bEvery_def'):
    'MEASURE (list_size bvl_exp_size o SND)',
  ('bvl_handleProof', 'handle_ok_def'):
    'MEASURE (list_size bvl_exp_size)',
  # HOL4's exp2_size is the size function of a list of the
  # expressions of bvi
  ('bvi_inline', 'inline_exp_def'):
    'MEASURE (\\x. match x with INL (_2,e) -> bvi_exp_size e'
    ' | INR (_3,es) -> list_size bvi_exp_size es)',
  ('bvi_inline', 'remove_ticks_exp_def'):
    'MEASURE (\\x. match x with INL e -> bvi_exp_size e'
    ' | INR es -> list_size bvi_exp_size es)',
  # HOL4's exp1_size is the size function of a list of the
  # expressions of bvl, which the port writes with list_size (it
  # numbers the types of a family in another order than HOL4)
  ('bvl_to_bvi', 'compile_exps_def'):
    'MEASURE (list_size bvl_exp_size o SND)',
  ('bvl_to_bvi', 'compile_exps_sing_def'):
    'MEASURE (\\x. match x with INL (n,e) -> bvl_exp_size e'
    ' | INR (n,es) -> list_size bvl_exp_size es)',
  # HOL4's exp_size and pat_size here are the ones of ast (the
  # arguments are the expressions of the source language), which
  # the port resolves to flatLang's and pattern_semantics'
  ('source_to_flat', 'compile_exp_def'):
    'inv_image (<) (\\x. match x with'
    ' INL (t,x,e) -> ast_exp_size e'
    ' | INR (INL (t,x,es)) -> list_size ast_exp_size es'
    ' | INR (INR (INL (t,x,pes))) ->'
    ' list_size (pair_size ast_pat_size ast_exp_size) pes'
    ' | INR (INR (INR (t,x,funs))) ->'
    ' list_size (pair_size mlstring_size'
    ' (pair_size mlstring_size ast_exp_size)) funs)',
}

# definitions whose clauses are one quotation, not one each: the
# clauses only typecheck together, because one of them says what
# the type of the result is and the others have a constructor whose
# name several theories in scope have (bvl_to_bvi's compile_exps
# gives back a bvi expression, which only its Var clause says)
ONE_QUOTATION = set([
  # (bvl_to_bvi's compile_exps was here: the result is a bvi
  # expression, which only the Var clause said.  Now that every
  # constructor is written out, the clauses say it themselves and
  # CON_BODY can name the theory of the bodies)
  # the Var of the right hand side is the one of bvl, which only
  # the other clauses say (db_vars has a Var of its own, and it is
  # the one that HOL Light takes in a clause of its own)
  ('bvl_handle', 'handle_adj_vars_def'),
  # the Writes clause gives an integer, which is what says that
  # the + of the Branch clause is the one of the integers
  ('linear_scan', 'size_of_live_tree_def'),
  # the Seq of the last clause is wordLang's, which only the
  # clause of the empty list says (it gives wordLang's Skip)
  ('data_to_word', 'list_Seq_def'),
  # the clauses of these do not say the type of a variable or of
  # the result on their own, so HOL Light resolves an overloaded
  # name in one clause differently from another; typechecked
  # together they fit (asm's word_cmp compares machine words,
  # which only the clause with <+ in it says)
  ('asm', 'word_cmp_def'),
  ('linear_scan', 'check_startlive_prop_def'),
  # (displayLang's display_to_json was here, for the overload
  # resolution that the port no longer leaves to HOL Light: its
  # String is jsonLang's in the bodies and its own in the
  # patterns, which only the clause form can say)
  ('source_to_flat', 'compile_pat_def'),
  ('stack_remove', 'store_list_code_def'),
  ('word_to_stack', 'call_dest_def'),
  ('bvlSem', 'evaluate_def'),
  # the clauses that give LESS and EQUAL say nothing about the
  # type of the result, and asm has constructors of those names
  # as well (the clause with GREATER in it is the one that says
  # that the result is an ordering)
  ('word_cse', 'listCmp_def'),
  # the parts of a constant are closLang's const_part, which only
  # the Str clause says (the Int, the W64 and the Con of the other
  # clauses are the ones of dataLang's obj in this scope)
  ('clos_constantProof', 'parts_def'),
  ('clos_constantProof', 'to_parts_def'),
  # the value that this builds is closSem's, which the Number, the
  # ByteVector and the Block of the other clauses say and the
  # Word64 of the third one does not (dataSem has one as well)
  ('clos_constantProof', "build_part'_def"),
  # the memop that these give is asm's, which only the clauses of
  # the byte and of the halfword say (the Load and the Store of
  # the other two are the ones of wordLang in this scope)
  ('panLang', 'load_op_def'), ('panLang', 'store_op_def'),
  # the + of the Op Add clause adds machine words, which only the
  # Const clause says (it gives the word of the constant), and the
  # shifts of the Shift clauses then shift a word as well
  ('word_bignumProof', 'eval_exp_def'),
])

# the theory whose constructor a name means in one definition,
# where nothing in the definition says it and HOL4 resolves it by
# its scope (stack_remove's single_stack_free builds the Inst of
# stackLang, and the port is loaded in one namespace, where the
# Inst of wordLang comes later)
# the constructors of the opw of backend_common, which asm has
# three of the names of as binops
OPW = dict((c, 'backend_common') for c in
           ['Andw', 'Orw', 'Xor', 'Add', 'Sub'])

# the constructors of a bvi expression and of a bvl one, for the
# definitions that build nothing else
BVI_EXP = dict((c, 'bvi') for c in
               ['Var', 'If', 'Let', 'Raise', 'Tick', 'Call',
                'Force', 'Op', 'LetCall', 'Return'])
BVL_EXP = dict((c, 'bvl') for c in
               ['Var', 'If', 'Let', 'Raise', 'Handle', 'Tick',
                'Call', 'Force', 'Op'])

CON_OF = {
  ('repl_init', 'repl_rs_def'): {'Bool': 'repl_types', 'Str': 'repl_types',
                                 'Exn': 'repl_types'},
  # holSyntax and holKernel overload these two with a function
  ('candle_basis_evaluate', 'simple_dec_def'): {'Fun': 'ast'},
  ('candle_basis_evaluate', 'simple_dec_Dlet'): {'Fun': 'ast'},
  ('candle_kernel_vals', 'do_partial_app_clos'): {'Fun': 'ast'},
  ('ml_hol_kernel_funsProg', 'type_compare_def'):
    {'Equal': 'ternaryComparisons'},
  ('ml_hol_kernel_funsProg', 'term_compare_def'):
    {'Equal': 'ternaryComparisons'},
  # the word code that an assignment compiles to is a wordLang
  # program, and dataLang has an If as well
  ('data_to_word', 'assign_BoundsCheckByte_def'): {'If': 'wordLang'},
  ('data_to_word', 'force_thunk_def'): {'If': 'wordLang'},
  # the Skip in the return of a Call is a wordLang program, where
  # word_bignum has a Skip of its own and comes first in the order
  ('data_to_word_bignumProof', 'Replicate_code_alt_thm'):
    {'Skip': 'wordLang'},
  ('data_to_word_bignumProof', 'eval_Call_Arith_max_stack_NONE'):
    {'Skip': 'wordLang'},
  ('data_to_word_bignumProof', 'eval_Call_Arith'):
    {'Skip': 'wordLang'},
  # the code that Arith_code gives is a wordLang program, as the
  # Call of its second arm says; word_bignum has a Seq and an
  # Assign of its own
  ('data_to_word_bignumProof', 'arith_code_def'): WORDLANG_PROG,
  # the stubs that generated_bignum_stubs gives are wordLang
  # programs, so its Seq and its Return are wordLang's
  ('word_bignum', 'generated_bignum_stubs_def'): WORDLANG_PROG,
  # these put a register in a num_map and an instruction in a
  # balanced_map, and HOL4 calls both inserts insert: the one of a
  # num_map takes three arguments and the other four
  ('word_cse', 'add_to_data_aux_def'):
    {'insert': {3: 'sptree', 4: 'balanced_map'}},
  ('word_cse', 'add_to_data_const_def'):
    {'insert': {3: 'sptree', 4: 'balanced_map'}},
  ('word_cse', 'add_to_load_aux_def'):
    {'insert': {3: 'sptree', 4: 'balanced_map'}},
  # inst_find_name reads an asm instruction and gives one, so its
  # Skip is asm's where every other Skip of the file is the one of
  # a stackLang program
  ('stack_names', 'inst_find_name_def'): {'Skip': 'asm'},
  # bviSem declares a dest_thunk_ret of its own, and the values it
  # reads are bvlSem's (bviSem's v is a type abbreviation of them),
  # so the pattern is bvlSem and the result bviSem
  ('bviSem', 'dest_thunk_def'):
    {'BadRef': 'bviSem', 'NotThunk': 'bviSem',
     'IsThunk': 'bviSem'},
  # the refs of this one are a num_map of bvlSem refs over the
  # values of dataSem (bvlSem's own dest_thunk reads a finite map
  # and dataSem's a num_map), so the values it relates are
  # dataSem's: its Number, Word64, CodePtr and RefPtr, and the
  # NotThunk that its dest_thunk gives.  The Thunk and the
  # MutBlock beside them are the refs, which are bvlSem's, and
  # the Block is told apart by its timestamp
  ('data_to_word_memoryProof', 'v_inv_ck'):
    {'NotThunk': 'dataSem', 'Number': 'dataSem',
     'Word64': 'dataSem', 'CodePtr': 'dataSem',
     'RefPtr': 'dataSem'},
  # the semantics of dataSem takes the ffi, the code, the oracle,
  # the compiler, the limits, the stack size and the start, and
  # the one of wordSem takes a state and the start: the number of
  # arguments tells the two apart.  The Fail it is compared with
  # is the behaviour of ffi, where reg_alloc has a Fail of a
  # string and comes last in the order
  ('data_to_wordProof', 'compile_semantics_lemma'):
    {'semantics': {7: 'dataSem', 2: 'wordSem'}, 'Fail': 'ffi'},
  ('data_to_wordProof', 'compile_semantics'):
    {'semantics': {7: 'dataSem', 2: 'wordSem'}, 'Fail': 'ffi'},
  ('data_to_wordProof', 'compile_semantics_precise_lemma'):
    {'semantics': {7: 'dataSem', 2: 'wordSem'}, 'Fail': 'ffi'},
  ('data_to_wordProof', 'compile_semantics_precise'):
    {'semantics': {7: 'dataSem', 2: 'wordSem'}, 'Fail': 'ffi'},
  # the compile these name is the pass whose configuration they
  # are about, not the one of stack_alloc that the plain name
  # means in this file
  ('backendProof', 'known_compile_IS_SOME'):
    {'compile': 'clos_known'},
  ('backendProof', 'known_compile_static_conf'):
    {'compile': 'clos_known'},
  ('backendProof', 'source_compile_pattern_cfg'):
    {'compile': 'source_to_flat', 'inc_compile': 'source_to_flat'},
  ('backendProof', 'compile_to_word_conventions2'):
    {'compile': 'word_to_word'},
  ('backendProof', 'to_lab_good_code_lemma'):
    {'compile': {6: 'stack_to_lab', 3: 'word_to_stack',
                 4: 'data_to_word'}},
  # the Call that a dataSem evaluate reads is dataLang's, where
  # the one beside it in the same statement is wordLang's
  ('data_to_wordProof', 'compile_correct_lemma'):
    {'Call': 'dataLang', 'TimeOut': 'wordSem'},
  ('data_to_wordProof', 'compile_correct'): {'Call': 'dataLang'},
  # the compile that this one runs on the sections it builds is
  # lab_to_target's; backend has a compile of its own, which
  # takes a program of source and is what the name alone means
  ('backendProof', 'backend_from_data_tuple_cc_def'):
    {'compile': 'lab_to_target', 'compile_part': 'data_to_word'},
  # the compile_part that this one maps over the data programs
  # takes the configuration dc, so it is data_to_word's;
  # bvi_to_data's takes the triple alone
  ('backendProof', 'cake_orac_eqs'):
    {'compile_part': 'data_to_word'},
  # the check_type of these reads a value of semanticPrimitives,
  # which is what the first argument of v_rel is and what
  # flat_to_v gives; flatSem has a check_type of its own
  ('source_to_flatProof', 'check_type_IMP_v_rel'):
    {'check_type': 'semanticPrimitives'},
  ('source_to_flatProof', 'check_type_v_rel_flat_to_v'):
    {'check_type': 'semanticPrimitives'},
  ('source_to_flatProof', 'check_type_v_rel_MAP_flat_to_v'):
    {'check_type': 'semanticPrimitives'},
  ('source_to_flatProof', 'do_arith_INL'):
    {'check_type': 'semanticPrimitives',
     'div_exn_v': 'semanticPrimitives'},
  ('source_to_flatProof', 'do_arith_INR'):
    {'check_type': 'semanticPrimitives'},
  ('source_to_flatProof', 'do_conversion_INL'):
    {'check_type': 'semanticPrimitives',
     'chr_exn_v': 'semanticPrimitives'},
  ('source_to_flatProof', 'do_conversion_INR'):
    {'check_type': 'semanticPrimitives'},
  # cl_rel and add_args are about the values of closSem, and
  # closSem and bvlSem have Number, Word64, RefPtr and Block
  ('clos_to_bvlProof', 'cl_rel_F'):
    {'Number': 'closSem', 'Word64': 'closSem',
     'RefPtr': 'closSem', 'Block': 'closSem'},
  ('clos_to_bvlProof', 'add_args_F'):
    {'Number': 'closSem', 'Word64': 'closSem',
     'RefPtr': 'closSem', 'Block': 'closSem'},
  # state_ok is about a state of bvlSem (the source annotates
  # it), so the evaluate, the do_app, the dec_clock and the refs
  # of the theorems about it are bvlSem's
  ('bvl_to_bviProof', 'evaluate_ok'):
    {'evaluate': 'bvlSem', 'state_refs': 'bvlSem'},
  ('bvl_to_bviProof', 'do_app_ok'): {'do_app': 'bvlSem'},
  ('bvl_to_bviProof', 'do_app_ok_lemma'): {'do_app': 'bvlSem'},
  ('bvl_to_bviProof', 'evaluate_ok_lemma'):
    {'dec_clock': 'bvlSem', 'state_refs': 'bvlSem'},
  # destLet is bvl's, so the three get_code_labels of this one
  # are bvlProps'
  ('bvl_to_bviProof', 'destLet_code_labels'):
    {'get_code_labels': 'bvlProps'},
  # bvl_to_bviProof reads bvl and builds bvi, and the two have
  # Var, Op and Call: a Call of three arguments is bvl's and one
  # of four is bvi's, and everything these say is about the one
  # language or the other
  ('bvl_to_bviProof', 'compile_exps_Var_list'): {'Var': 'bvi'},
  ('bvl_to_bviProof', 'rewrite_catchall_no_mutcons'):
    {'Var': 'bvi'},
  ('bvl_to_bviProof', 'evaluate_REPLICATE_0'): {'Op': 'bvi'},
  ('bvl_to_bviProof', 'bvi_stubs_evaluate'): {'Call': 'bvi'},
  ('bvl_to_bviProof', 'compile_single_evaluate'):
    {'Call': {3: 'bvl', 4: 'bvi'}},
  ('bvl_to_bviProof', 'compile_prog_evaluate'):
    {'Call': {3: 'bvl', 4: 'bvi'}},
  # and the refs of a bviSem state hold the ByteArray of bvlSem
  ('bvl_to_bviProof', 'evaluate_SumListLength_code'):
    {'ByteArray': 'bvlSem'},
  ('bvl_to_bviProof', 'evaluate_ConcatByte_code'):
    {'ByteArray': 'bvlSem'},
  # result_view matches on the result of stackSem, so its TimeOut
  # is stackSem's; targetSem has a TimeOut of its own and the
  # machinery of the port reaches for that one
  ('stack_to_labProof', 'result_view_def'): {'TimeOut': 'stackSem'},
  # the extract_labels of these three is the one of labProps, on
  # the lines of a Section; everywhere else in the file it is the
  # one of stackProps, on a program of stackLang
  ('stack_to_labProof', 'labs_correct_hd'):
    {'extract_labels': 'labProps'},
  ('stack_to_labProof', 'labels_ok_def'):
    {'extract_labels': 'labProps'},
  ('stack_to_labProof', 'labels_ok_imp'):
    {'extract_labels': 'labProps'},
  # the seqs of a program give an app_list of misc, as the Append
  # of their other arm does
  ('presLang', 'data_seqs_def'): {'List': 'misc'},
  ('presLang', 'stack_seqs_def'): {'List': 'misc'},
  ('presLang', 'word_seqs_def'): {'List': 'misc'},
  # the Cons of om_tra is the one of a trace of backend_common,
  # and pattern_semantics has a Cons of its own
  ('source_to_flat', 'om_tra_def'): {'Cons': 'backend_common'},
  # the patterns of compile_pat are ast patterns, which the source
  # says of three of the seven clauses and leaves to the type of
  # the function in the other four (CON_BODY says the bodies)
  ('source_to_flat', 'compile_pat_def'):
    {'Pany': 'ast', 'Plit': 'ast', 'Pref': 'ast', 'Pas': 'ast'},
  # these match on an opw, whose constructors the port calls after
  # backend_common, and build wordLang programs whose Op takes the
  # binop of asm (CON_BODY says the bodies)
  ('data_to_word', 'lookup_word_op_def'): OPW,
  ('data_to_word', 'WordOp64_on_32_def'): OPW,
  # these build a wordLang program and not the mini language of
  # word_bignum, as the source says of SeqIndex (:'a wordLang$prog)
  # and of LoadRegs; the two share Seq, Assign, Var, Op, Const,
  # Skip, Call and If
  ('word_bignum', 'SeqTemp_def'): WORDLANG_PROG,
  ('word_bignum', 'SeqTempImm_def'): WORDLANG_PROG,
  ('word_bignum', 'SeqTempImmNot_def'): WORDLANG_PROG,
  ('word_bignum', 'SeqIndex_def'): WORDLANG_PROG,
  ('word_bignum', 'DivCode_def'): WORDLANG_PROG,
  # load_op gives the memop of asm that a pancake operation is,
  # and panLang has a Load and a Load32 of its own
  ('panLang', 'load_op_def'):
    {'Load': 'asm', 'Load8': 'asm', 'Load16': 'asm',
     'Load32': 'asm'},
  ('panLang', 'store_op_def'):
    {'Store': 'asm', 'Store8': 'asm', 'Store16': 'asm',
     'Store32': 'asm'},
  # compile_arith and compile_op match on an operation of ast or
  # flatLang and build a closLang expression
  ('flat_to_clos', 'compile_arith_def'):
    {'If': 'closLang', 'Raise': 'closLang', 'Let': 'closLang',
     'Op': 'closLang', 'Var': 'closLang'},
  ('flat_to_clos', 'compile_op_def'):
    {'If': 'closLang', 'Raise': 'closLang', 'Let': 'closLang',
     'Var': 'closLang'},
  # the code that bvl_to_bvi builds for the primitives is bvi and
  # nothing else: these definitions have no bvl pattern in them.
  # The names are written out rather than taken with a wildcard,
  # which only reaches a definition that is printed as clauses
  ('bvl_to_bvi', 'AllocGlobal_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'CopyGlobals_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'InitGlobals_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'ListLength_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'FromListByte_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'ToListByte_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'SumListLength_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'ConcatByte_code_def'): BVI_EXP,
  ('bvl_to_bvi', 'compile_op_def'): BVI_EXP,
  # the type that arg_ty gives is bvi_tailrec's own v_ty, and
  # closLang has an Int of a const_part
  ('bvi_tailrec', 'arg_ty_def'):
    {'Int': 'bvi_tailrec', 'List': 'bvi_tailrec'},
  ('bvi_tailrec', 'op_ty_def'):
    {'Int': 'bvi_tailrec', 'List': 'bvi_tailrec'},
  # flatten gives an app_list of lab programs, so its List and
  # its Append are misc's (the match is on a variable, so the
  # patterns of its arms have neither)
  ('stack_to_lab', 'flatten_def'):
    {'List': 'misc', 'Append': 'misc'},
  # the register names of a target are a num_map, so the insert
  # that builds them is sptree's and not balanced_map's
  ('x64_config', 'x64_names_def'): {'insert': 'sptree'},
  ('arm8_config', 'arm8_names_def'): {'insert': 'sptree'},
  ('arm7_config', 'arm7_names_def'): {'insert': 'sptree'},
  ('mips_config', 'mips_names_def'): {'insert': 'sptree'},
  ('riscv_config', 'riscv_names_def'): {'insert': 'sptree'},
  ('ag32_config', 'ag32_names_def'): {'insert': 'sptree'},
  ('stack_remove', 'single_stack_free_def'): {'Inst': 'stackLang'},
  # the Int of a Build is the const of closLang, not the assoc_op
  # that bvi_tailrec has of the name
  ('bvl_to_bvi', 'compile_int_def'): {'Int': 'closLang'},
  # the get_var of this one is dataSem's, which takes the map of
  # the locals itself (the get_var of wordSem and of stackSem take
  # a state, so the port gave var_corr a state as its third
  # argument and the statements about it did not typecheck)
  ('dataProps', 'var_corr_def'): {'get_var': 'dataSem'},
  # the Seq and the Skip of these two statements are the ones of
  # the language that the theory is about, which the evaluate in
  # them does not say: every intermediate language has both, and
  # the port read the Seq of the one as word_bignum's and of the
  # other as wordLang's
  ('data_simpProof', 'evaluate_Seq_Skip'):
    {'Seq': 'dataLang', 'Skip': 'dataLang'},
  ('dataProps', 'Seq_Skip'): {'Seq': 'dataLang', 'Skip': 'dataLang'},
  # the expressions that this one relates are bvi's, and the port
  # read its Var as the one of db_vars and annotated it with the
  # type of that one (the wildcard says the theory of every
  # constructor name of bvi that the port overloads)
  ('bvi_inlineProof', 'exp_rel_inv'): {'*': 'bvi'},
  # the ThunkOp that the do_app of dataSem takes is closLang's (ast
  # has one as well, and it is the closer theory of the two here),
  # which the port annotated the operation of the statement with
  ('data_to_word_assignProof', 'do_app_AllocThunk'):
    {'ThunkOp': 'closLang'},
  ('word_to_stackProof', 'evaluate_Seq_Skip'):
    {'Seq': 'stackLang', 'Skip': 'stackLang'},
  # the values of these are bvlSem's, which bviSem's evaluate
  # takes: dataSem has a RefPtr and a MutBlock of its own, and the
  # port read those, which made the extras of the definition a
  # list of dataSem's values (tools/bin/types found it)
  ('bvi_tmcProof', 'alloc_hole_has_val_def'):
    {'RefPtr': 'bvlSem', 'MutBlock': 'bvlSem'},
  ('bvi_tmcProof', 'evaluate_cb'): {'RefPtr': 'bvlSem'},
  # the refs that this one relates are closSem's on the left and
  # bvlSem's on the right (the ByteArray of the one takes a flag
  # and of the other does not), and the port wrote the left hand
  # ones out as bvlSem's
  ('clos_to_bvlProof', 'ref_rel_simp'):
    {'ValueArray': 'closSem', 'Thunk': 'closSem',
     'ByteArray': 'closSem'},
  # the right hand sides build flatLang expressions, where the
  # patterns are the constructors of ast, which has the same
  # names ('*' is every constructor name of that theory)
  ('source_to_flat', 'compile_exp_def'): {'*': 'flatLang'},
  # the values that these relations relate are the ones of bvl,
  # which the rules do not say (every intermediate language has
  # a Number and a Word64)
  ('bvi_tmcProof', 'v_rel'): {'*': 'bvlSem'},
  ('bvi_tmcProof', 'ref_rel'): {'*': 'bvlSem'},
  # the Var and the Const of the two clauses that evaluate a
  # wordLang expression are wordLang's (the ones of stackLang
  # and of every other language have the name as well)
  # the result that evaluate gives is stackSem's, which a clause
  # with a match in it does not say (the function that the clause
  # defines is a variable while it is parsed, so nothing fixes
  # the type of Error)
  # the Get and the Set that it evaluates are stackLang's (whose
  # second argument is a register, where wordLang's is an
  # expression), and the Var and the Const of the two clauses
  # that evaluate a wordLang expression are wordLang's
  # the prog_size of the measure is the one of stackLang as well
  # the Break and the Continue that it matches on are
  # stackLang's, where the ones it gives back are stackSem's
  # (CON_BODY), and wordLang has the name as well
  ('stackSem', 'evaluate_def'): {'Var': 'wordLang',
                                 'Const': 'wordLang',
                                 'Break': 'stackLang',
                                 'Continue': 'stackLang',
                                 'FFI': 'stackLang',
                                 'Get': 'stackLang',
                                 'Set': 'stackLang',
                                 'prog_size': 'stackLang',
                                 'CodeBufferWrite': 'stackLang',
                                 'DataBufferWrite': 'stackLang',
                                 'If': 'stackLang',
                                 'Inst': 'stackLang',
                                 'Install': 'stackLang',
                                 'OpCurrHeap': 'stackLang',
                                 'Raise': 'stackLang',
                                 'Seq': 'stackLang',
                                 'Tick': 'stackLang'},
  # these build wordLang programs, whose constructor names
  # linear_scan's live trees and word_bignum's language have too
  ('word_alloc', 'ssa_cc_trans_def'): {'*': 'wordLang'},
  # this gives back a clash tree of reg_alloc, whose constructor
  # names linear_scan's live trees have as well
  ('linear_scan', 'apply_bij_on_clash_tree_def'): {'*': 'reg_alloc'},
  ('word_alloc', 'apply_colour_def'): {'*': 'wordLang'},
  # this builds a clash tree of reg_alloc, whose Seq and Set
  # wordLang has as well
  ('word_alloc', 'get_clash_tree_def'): {'*': 'reg_alloc'},
  ('word_alloc', 'full_ssa_cc_trans_def'): {'*': 'wordLang'},
  # these compare a program with Skip, or give Skip back, where
  # nothing else in the definition says which language it is of
  # (word_bignum's mini and stackLang have a Skip as well)
  ('word_alloc', 'mk_prio_def'): {'Skip': 'wordLang'},
  ('data_to_word', 'StoreEach_def'): {'*': 'wordLang'},
  # the Const of Unit (and of the assign_* family below it) is
  # wordLang's: HOL4's Ancestors of data_to_word open wordLang and
  # word_bignum, and word_bignum has a Const of its own (of the
  # term of its deep embedding), which the port read.  Unit was
  # then a term and not an expression, and the first definition
  # that gives it to an Assign had no resolution at all -- the
  # ninety definitions of the file below that line were lost with
  # it (ISSUES.md)
  ('data_to_word', 'unit_def'): {'Const': 'wordLang'},
  # and the Load and the Shift of word_inst's pull_exp: the Op of
  # the clauses above them says wordLang, but these two clauses
  # have nothing else in them, and word_bignum's term has a Load
  # and a Shift of its own
  ('word_inst', 'pull_exp_def'): {'Load': 'wordLang',
                                  'Shift': 'wordLang'},
  # and the Const of op_consts, which is the only constructor of
  # that definition: op_consts was a term of word_bignum and not an
  # expression of wordLang, which the pull_exp below it then could
  # not typecheck at all
  ('word_inst', 'op_consts_def'): {'Const': 'wordLang'},
  # the Skip that data_simp's simp takes is dataLang's, and
  # word_bignum, wordLang and stackLang have one as well
  ('backend_passes', 'to_data_all_def'):
    {'Skip': 'dataLang', 'compile': {5: 'bvi_to_data'}},
  # the compile_part that takes the data configuration is
  # data_to_word's; bvi_to_data has one of a triple alone
  ('backend_passes', 'to_word_all_def'):
    {'compile_part': 'data_to_word'},
  ('backend_passes', 'from_data_all_def'):
    {'compile_part': 'data_to_word'},
  # the List and the Append that the pretty printer of a pass
  # builds are the app_list of misc, and displayLang has a List
  # of an sExp
  # (HOL4 writes the outer one with a $, which is an infix where
  # the arity is counted, so it stands under one argument there)
  ('backend_passes', 'pp_with_title_def'):
    {'List': 'misc', 'Append': {1: 'misc', 2: 'misc'}},
  # the operations of dataLang are closLang's, so the Install
  # that do_app compares its operation with is closLang's;
  # wordLang and stackLang have an Install of a program
  ('dataSem', 'do_app_def'): {'Install': 'closLang'},
  # the Halt that a LabAsm takes is labLang's and takes no
  # arguments; the Halt that evaluate gives is the machine_result
  # of targetSem, of the outcome of the machine
  ('labSem', 'evaluate_def'):
    {'Halt': {0: 'labLang', 1: 'targetSem'}},
  # the Halt of the machine that the semantics reads is
  # targetSem's, where labLang has the one a LabAsm takes
  ('labSem', 'semantics_def'): {'Halt': 'targetSem'},
  # the compile_part that takes the data configuration is
  # data_to_word's; bvi_to_data has one of a triple alone
  ('backend', 'compile_inc_progs_def'):
    {'compile_part': 'data_to_word'},
  ('backend', 'compile_inc_progs_for_eval_def'):
    {'compile_part': 'data_to_word'},
  ('backend', 'compile_inc_progs_for_eval_eq'):
    {'compile_part': 'data_to_word'},
  # the memory operation that a ShareInst and a Mem take is asm's
  # and takes no arguments, where the Load and the Store of a
  # wordLang expression and of a wordLang program take some
  ('word_inst', 'inst_select_pmatch'):
    {'Load': {0: 'asm'}, 'Store': {0: 'asm'},
     'Load8': {0: 'asm'}, 'Store8': {0: 'asm'}},
  # the stubs that these four build are stackLang programs, and
  # reg_alloc has a Seq of clash trees
  ('word_to_stackProof', 'PushHandler_F'): STACKLANG_PROG,
  ('word_to_stackProof', 'PopHandler_F'): STACKLANG_PROG,
  ('word_to_stackProof', 'copy_ret_F'): {'Seq': 'stackLang'},
  ('word_to_stackProof', 'raise_stub_F'): STACKLANG_PROG,
  # and these say what the compiler builds and nothing about
  # what it reads, so every constructor of a program in them is
  # stackLang's
  ('word_to_stackProof', 'wMoveAux_thm'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackLoad_clock'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackLoad_seq'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackStore_wReg1'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackStore_wReg1_strong'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackStore_wReg1_0'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wRegWrite1_seq'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wRegWrite2_seq'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_stack_move'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_stack_move_seq'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_stack_move_clock'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_PopHandler_clock'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_PopHandler_seq'): STACKLANG_PROG,
  ('word_to_stackProof', 'copy_ret_aux_thm'): STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_copy_ret_Seq'): STACKLANG_PROG,
  ('word_to_stackProof', "evaluate_copy_ret_Seq'"): STACKLANG_PROG,
  ('word_to_stackProof', 'extract_labels_wStackLoad_Skip'):
    STACKLANG_PROG,
  # the set_var and the set_store of these are wordSem's, which
  # the source says with a qualified name on the first of them
  ('word_to_stackProof', 'set_var_swap_word'):
    {'set_var': 'wordSem'},
  ('word_to_stackProof', 'set_var_cancel_word'):
    {'set_var': 'wordSem'},
  ('word_to_stackProof', 'push_env_set_store'):
    {'set_store': 'wordSem', 'push_env': 'wordSem'},
  # alloc_alt is about the alloc of wordSem, as the type of its
  # state says, so the gc, the push_env, the set_store and the
  # Error of it are wordSem's too
  ('word_to_stackProof', 'alloc_alt'):
    {'alloc': 'wordSem', 'set_store': 'wordSem',
     'push_env': 'wordSem', 'gc': 'wordSem', 'Error': 'wordSem',
     'has_space': 'wordSem'},
  # the enc_stack of stackSem takes the bitmaps and the stack,
  # the one of wordSem takes the stack frames: the number of
  # arguments tells the two apart
  ('word_to_stackProof', 'enc_stack_lemma'):
    {'enc_stack': {2: 'stackSem', 1: 'wordSem'}},
  ('word_to_stackProof', 'IMP_enc_stack'):
    {'enc_stack': {2: 'stackSem', 1: 'wordSem'}},
  ('word_to_stackProof', 'dec_stack_lemma'):
    {'enc_stack': {2: 'stackSem', 1: 'wordSem'}},
  # the get_var, the get_vars and the set_var of these are
  # wordSem's, on the state that the compiler reads
  ('word_to_stackProof', 'IS_SOME_get_vars_set_var'):
    {'get_vars': 'wordSem', 'set_var': 'wordSem'},
  ('word_to_stackProof', 'IS_SOME_get_vars_EVERY'):
    {'get_vars': 'wordSem', 'get_var': 'wordSem'},
  ('word_to_stackProof', 'state_rel_get_var_imp'):
    {'get_var': 'wordSem'},
  ('word_to_stackProof', 'state_rel_get_var_imp2'):
    {'get_var': 'wordSem'},
  ('word_to_stackProof', 'alist_insert_get_vars'):
    {'get_vars': 'wordSem'},
  ('word_to_stackProof', 'get_vars_fromList2_eq'):
    {'get_vars': 'wordSem'},
  ('word_to_stackProof', 'get_vars_fromList2_eq_cons'):
    {'get_vars': 'wordSem'},
  ('word_to_stackProof', 'word_exp_Op_Add_0'):
    {'word_exp': 'wordSem'},
  # the source states evaluate_SeqStackFree twice, and both are
  # about a program of stackLang
  ('word_to_stackProof', 'evaluate_SeqStackFree'): STACKLANG_PROG,
  # and the Skip and the Seq that these load and store round are
  # stackLang's
  ('word_to_stackProof', 'evaluate_wStackLoad_wReg1'):
    {'Skip': 'stackLang'},
  ('word_to_stackProof', 'evaluate_wStackLoad_wReg1_with_const'):
    {'Skip': 'stackLang'},
  ('word_to_stackProof', 'evaluate_wStackLoad_wReg2'):
    {'Skip': 'stackLang'},
  ('word_to_stackProof', 'evaluate_wStackStore_wReg1_new'):
    STACKLANG_PROG,
  ('word_to_stackProof', 'evaluate_wStackStore_wReg2_new'):
    STACKLANG_PROG,
  # and these are about the state of wordSem that the compiler
  # reads: its word_exp, its gc, its pop_env, its dec_stack and
  # its stack frames
  ('word_to_stackProof', 'word_exp_Op_SOME_Word'):
    {'word_exp': 'wordSem'},
  ('word_to_stackProof', 'word_gc_empty_frame'):
    {'gc': 'wordSem', 'pop_env': 'wordSem',
     'StackFrame': 'wordSem'},
  ('word_to_stackProof', 'dec_stack_stack_size'):
    {'dec_stack': 'wordSem', 'stack_size': 'wordSem'},
  ('word_to_stackProof', 'word_stack_dec_stack_shape'):
    {'dec_stack': 'wordSem'},
  ('word_to_stackProof', 'word_stack_dec_stack_sorted'):
    {'dec_stack': 'wordSem'},
  ('word_to_stackProof', 'get_vars_eq'): {'get_vars': 'wordSem'},
  ('word_to_stackProof', 'call_dest_lemma'):
    {'get_vars': 'wordSem', 'evaluate': 'stackSem'},
  # the Break and the Continue this one says the result is not
  # are the results of wordSem, where wordLang has a Break and a
  # Continue of its own in a program
  ('word_to_stackProof', 'word_Call_NONE_not_Break_Continue'):
    {'Break': 'wordSem', 'Continue': 'wordSem'},
  # the word_cmp of these is asm's, which compares two words,
  # and not wordSem's, which compares two word_locs
  ('data_to_word_assignProof', 'word_cmp_Less_word_cmp_res'):
    {'word_cmp': 'asm'},
  ('data_to_word_assignProof', 'word_cmp_NotLess_word_cmp_res'):
    {'word_cmp': 'asm'},
  ('data_to_word_assignProof', 'word_cmp_not_NotLess_word_cmp_res'):
    {'word_cmp': 'asm'},
  ('data_to_word_assignProof', 'not_word_cmp_Less_word_cmp_res'):
    {'word_cmp': 'asm'},
  ('data_to_word_bignumProof', 'word_cmp_Test_1'): {'word_cmp': 'asm'},
  ('stack_to_labProof', 'word_cmp_negate_alt'): {'word_cmp': 'asm'},
  # the Halt that this assumes the program gives back is the
  # result of a stackSem evaluate and not the one of the machine
  ('stack_to_labProof', 'halt_assum_def'): {'Halt': 'stackSem'},
  # the compile of a set of register names is stack_names', and
  # the prog_comp of a jump, an offset and a stack pointer is
  # stack_remove's; the compiles that this names with a theory
  # the arity dict leaves alone
  ('stack_to_labProof', 'full_make_init_def'):
    {'compile': {1: 'stack_names', 2: 'stack_names'},
     'prog_comp': {0: 'stack_alloc', 3: 'stack_remove'}},
  # the declaration that this counts the bindings of is the
  # source language's, so its pat_bindings is ast's
  ('source_to_flatProof', 'num_bindings_def'): {'pat_bindings': 'ast'},
  # LightCake states these too, and writes the result of an
  # evaluate where this port wrote the program of the language
  # (tools/lcstmt.py says which names the two ports resolve
  # differently)
  ('word_simpProof', 'evaluate_sf_gc_consts'):
    {'Break': 'wordSem', 'Continue': 'wordSem'},
  ('word_instProof', 'inst_select_thm'):
    {'Break': 'wordSem', 'Continue': 'wordSem'},
  ('word_instProof', 'inst_select_Loop_helper'):
    {'Break': 'wordSem', 'Continue': 'wordSem'},
  # and the state that these push, pop, cut or read a variable of
  # is the dataSem one that the pass reads, not the wordSem one it
  # writes
  ('data_to_word_gcProof', 'eval_push_env_T_Raise_IMP_stack_length'):
    {'evaluate': 'dataSem', 'call_env': 'dataSem',
     'push_env': 'dataSem', 'dec_clock': 'dataSem'},
  ('data_to_word_gcProof', 'eval_exc_stack_shorter'):
    {'evaluate': 'dataSem', 'call_env': 'dataSem',
     'push_env': 'dataSem', 'dec_clock': 'dataSem'},
  ('data_to_word_gcProof', 'size_of_heap_call_push_env'):
    {'call_env': 'dataSem', 'push_env': 'dataSem'},
  ('data_to_word_gcProof', 'get_vars_SOME_IFF_data'):
    {'get_vars': 'dataSem'},
  ('data_to_word_gcProof', 'get_vars_SOME_IFF_data_eq'):
    {'get_vars': 'dataSem'},
  ('data_to_word_assignProof', 'RefByte_thm'):
    {'get_vars': 'dataSem', 'pop_env': 'dataSem'},
  ('data_to_word_assignProof', 'FromList_thm'):
    {'get_vars': 'dataSem', 'pop_env': 'dataSem'},
  ('data_to_word_assignProof', 'AllocVar_thm_binary'):
    {'get_vars': 'dataSem'},
  ('data_to_word_assignProof', 'state_rel_cut_state_opt_set_var'):
    {'set_var': 'dataSem'},
  ('data_to_word_assignProof', 'push_env_tstamps'):
    {'push_env': 'dataSem'},
  ('data_to_word_assignProof', 'call_env_push_env_dec_clock_stack_max'):
    {'call_env': 'dataSem', 'push_env': 'dataSem'},
  # data_to_bvi_v takes a value of dataSem to one of bvlSem, so
  # the Boolv it is compared with is bvlSem's
  ('bvi_to_dataProof', 'data_to_bvi_v_Boolv_IMP'): {'Boolv': 'bvlSem'},
  # and the op that do_app takes is a closLang op
  ('bvi_to_dataProof', 'data_to_bvi_do_app'): {'Install': 'closLang'},
  # the result that the machine gives is targetSem's, where the
  # TimeOut of wordSem is the one the resolution would take
  # the mem_load of labSem's mem_op is labSem's own, applied to
  # two of its three arguments: wordSem's takes exactly two, so
  # the number of arguments picks the wrong one of the pair
  ('labSem', 'mem_op_def'): {'mem_load': 'labSem'},
  # the compile of a known_conf is clos_known's and the compile
  # of a do_mti and a max_app is clos_mti's; the compile of
  # clos_to_bvl, which the name of the file would take, is
  # neither
  ('clos_to_bvlProof', 'compile_inc_post_kcompile_def'):
    {'compile': {2: 'clos_known', 3: 'clos_mti'}},
  # the code that word_bignum's compile goes into is a wordLang
  # one, so the Seq that holds it is wordLang's and not the Seq
  # of word_bignum's own mini language
  ('word_bignumProof', 'code_rel_def'): {'Seq': 'wordLang'},
  ('labProps', 'evaluate_ADD_clock'): {'TimeOut': 'targetSem'},
  # the code that this relates is the deep embedding of the bignum
  # library, so its code_rel is word_bignumProof's
  ('data_to_word_bignumProof', 'IMP_bignum_code_rel'):
    {'code_rel': 'word_bignumProof'},
  # and the cut_env of this one takes a single set of names, which
  # is dataSem's (wordSem's takes a pair of them)
  ('data_to_word_bignumProof', 'cut_env_fromList_sing'):
    {'cut_env': 'dataSem'},
  # the get_vars of this takes a map of variables and not a
  # state, so it is dataSem's
  ('data_to_word_assignProof', 'get_vars_IMP_domain'):
    {'get_vars': 'dataSem'},
  # and the clock this takes down is the one of a dataSem state
  ('data_to_word_assignProof', 'dec_clock_tstamps'):
    {'dec_clock': 'dataSem'},
  # the res of these is what the wordSem evaluate of a ShareInst
  # gives back
  ('word_to_stackProof', 'evaluate_ShareInst_Load'):
    {'FinalFFI': 'wordSem'},
  ('word_to_stackProof', 'evaluate_ShareInst_Store'):
    {'FinalFFI': 'wordSem'},
  ('word_to_stackProof', 'evaluate_ShareInst_correct_lemma'):
    {'FinalFFI': 'wordSem'},
  # and the res of this one is the result of a stackSem evaluate,
  # where the theorem beside it is about a wordSem one
  ('word_to_stackProof', 'stack_Call_NONE_not_Break_Continue'):
    {'Break': 'stackSem', 'Continue': 'stackSem'},
  # the values that this checks the type of are the ones that
  # flat_to_v gives, which are semanticPrimitives'
  ('flatProps', 'check_type_LIST_REL_same'):
    {'check_type': 'semanticPrimitives'},
  # the dest_thunk of this is bvlSem's, so the NotThunk it gives
  # back is bvlSem's too
  ('bvi_tmcProof', 'dest_thunk_not_thunk_rel'): {'NotThunk': 'bvlSem'},
  # and the op that the do_app of bviSem takes is closLang's
  ('bvi_tmcProof', 'do_app_op_err_rel'): {'FFI': 'closLang'},
  # the Fail that a semantics is not is the one of the semantics
  # result, where reg_alloc and pattern_semantics have a Fail of
  # their own
  ('flat_patternProof', 'compile_decs_semantics'): {'Fail': 'ffi'},
  ('word_to_wordProof', 'word_to_word_compile_semantics'):
    {'Fail': 'ffi'},
  # the free variables that this is about are the ones of a
  # closLang expression
  ('clos_annotateProof', 'alt_fv'): {'*': 'closLang'},
  # the Equal that the If of a wordLang program takes is the
  # comparison of asm, and an ordering has an Equal as well
  ('word_simp', 'drop_consts_def'): {'*': 'wordLang'},
  ('word_cse', 'seqs_def'): {'*': 'wordLang'},
  # the Shift and the Div that this canonicalises are asm's
  ('word_cse', 'canonicalArith_def'): {'*': 'asm'},
  # the Fail that a decision tree matches on is its own, where
  # ffi has a Fail too
  ('pattern_semantics', 'dt_eval_def'): {'Fail': 'pattern_semantics'},
  # the garbage collector that this picks is stackLang code, and
  # nothing else in the definition says so
  ('stack_alloc', 'word_gc_partial_or_full_def'):
    {'Get': 'stackLang', 'Set': 'stackLang', 'If': 'stackLang',
     'Inst': 'stackLang'},
  # the comparison that this negates is asm's cmp, which the
  # clauses that give one back do not say (Less and Equal are
  # comparison's ordering as well)
  ('stack_to_lab', 'negate_def'): {'*': 'asm'},
  # the exp_size of the measure of these is the size function of
  # the expressions of the theory itself (the measure says
  # nothing about the type, and the port resolved the name to
  # flatLang's); vsgc_free measures closSem$v_size
  ('bvlSem', 'evaluate_def'): {'exp_size': 'bvl'},
  ('closProps', 'contains_App_SOME_def'): {'exp_size': 'closLang'},
  ('closProps', 'vsgc_free_def'): {'v_size': 'closSem'},
  # the stack of dataSem holds a sptree, so this is sptree's
  # toList, not the one of llist
  ('dataSem', 'extract_stack_def'): {'toList': 'sptree'},
  # the semantics of a program is a behaviour of ffi, so its
  # Fail is ffi's and not the one of a reg_alloc, and the
  # fromList that makes the lazy list of its io events is
  # llist's and not sptree's
  ('dataSem', 'semantics_def'): {'Fail': 'ffi', 'fromList': 'llist'},
  ('dataSem', 'stack_to_vs_def'): {'toList': 'sptree'},
  # the location that this puts in front of the arguments of a
  # call is a word_loc of wordLang
  ('wordSem', 'add_ret_loc_def'): {'Loc': 'wordLang'},
  # fv_max and the two beside it are about closLang expressions,
  # so their Raise is closLang's and not flatLang's
  ('clos_knownProof', 'fv_max_rw'): {'Raise': 'closLang'},
  ('clos_knownProof', 'unique_set_globals_subexps'):
    {'Raise': 'closLang'},
  ('clos_knownProof', 'mglobals_disjoint_rw'): {'Raise': 'closLang'},
  # memory_rel pairs a dataSem value with a word, so the Unit of
  # these is dataSem's value and not the Unit expression that
  # data_to_word builds
  ('data_to_word_memoryProof', 'memory_rel_Unit'): {'Unit': 'dataSem'},
  ('data_to_word_memoryProof', 'word_ml_inv_Unit'): {'Unit': 'dataSem'},
  # the code of a wordSem state holds wordLang programs, so the
  # Seq in it is wordLang's and not the one of word_bignum's own
  # little language
  ('word_bignumProof', 'has_compiled_lemma'): {'Seq': 'wordLang'},
  ('word_bignumProof', 'compile_thm'):
    {'Seq': 'wordLang'},
  # the first argument of wordLang's Op is a binop of asm, so the
  # Add and the Sub of these are asm's and not the Add of
  # word_bignum's little language or the opw Add of
  # backend_common
  ('data_to_word_assignProof', 'get_var_to_word_exp'): {'Add': 'asm'},
  ('data_to_word_assignProof', 'word_exp_set'):
    {'Add': 'asm', 'Sub': 'asm'},
  ('data_to_word_assignProof', 'assign_BoundsCheckByte'):
    {'Sub': 'asm', 'If': 'wordLang'},
  # eval_ind_alt is the induction over bvlSem's evaluate and not
  # bviSem's: its clauses name Handle, which bvl's expression has
  # and bvi's has not.  The port reads eight of its nine
  # constructors as bvl's already and only Var and evaluate go
  # the other way, because bvi has a Var too
  ('bvl_to_bviProof', 'eval_ind_alt'):
    {'evaluate': 'bvlSem', 'Var': 'bvl', 'dec_clock': 'bvlSem'},
  # the get_code_labels of a recc_Lets is bvlProps', not
  # closProps': recc_Lets builds a bvl expression
  ('clos_to_bvlProof', 'recc_Lets_code_labels'):
    {'get_code_labels': 'bvlProps'},
  # the Int that known gives back is the one of clos_known's
  # val_approx, not the one of closLang's const_part
  ('clos_to_bvlProof', 'known_Op_Const'): {'Int': 'clos_known'},
  # the compile of a do_call flag is clos_call's, and the one of
  # an optional known configuration is clos_known's; the port
  # reads a bare compile in this file as clos_to_bvl's
  ('clos_to_bvlProof', 'ccompile_aux_subset'): {'compile': 'clos_call'},
  ('clos_to_bvlProof', 'ccompile_locs_subset'): {'compile': 'clos_call'},
  ('clos_to_bvlProof', 'known_co_facts'): {'compile': 'clos_known'},
  # the find_code of these two is closSem's, whose first argument
  # is the number itself where bvlSem's takes an option of one:
  # chain_installed fixes start as a number, which is how HOL4
  # tells them apart and HOL Light cannot
  ('clos_to_bvlProof', 'chain_installed_cons'): {'find_code': 'closSem'},
  ('clos_to_bvlProof', 'chain_installed_thm'): {'find_code': 'closSem'},
  # eleven theories of the backend define compile_inc, and the
  # bare one of these four statements is clos_to_bvl's: the
  # source writes clos_annotate's and clos_number's with the
  # theory in front and leaves this one bare, where the port
  # reads a bare one as clos_fvs'
  # init_code is clos_to_bvl's table of stubs; clos_to_bvlProof
  # has an init_code of its own, which is what the port reached
  # for
  ('clos_to_bvlProof', 'syntax_oracle_ok_to_oracle_inv'):
    {'compile_inc': 'clos_to_bvl', 'init_code': 'clos_to_bvl'},
  ('clos_to_bvlProof', 'compile_exps_code_labels'):
    {'init_code': 'clos_to_bvl'},
  ('clos_to_bvlProof', 'compile_prog_code_labels'):
    {'init_code': 'clos_to_bvl'},
  ('clos_to_bvlProof', 'compile_inc_monotonic'):
    {'compile_inc': 'clos_to_bvl'},
  ('clos_to_bvlProof', 'syntax_oracle_ok_bvl_FST_monotonic'):
    {'compile_inc': 'clos_to_bvl'},
  ('clos_to_bvlProof', 'compile_semantics'):
    {'compile_inc': 'clos_to_bvl'},
  # the cut_env of these three is wordSem's: their proofs rewrite
  # with wordSemTheory.cut_env_def, and the file names dataSem's
  # one in full where it means that (LightCake writes wordSem in
  # all three as well, tools/lcstmt.py)
  ('data_to_word_gcProof', 'cut_env_adjust_sets_ODD'):
    {'cut_env': 'wordSem'},
  ('data_to_word_gcProof', 'cut_env_adjust_sets_insert_ODD'):
    {'cut_env': 'wordSem'},
  ('data_to_word_gcProof', 'cut_env_insert_1'):
    {'cut_env': 'wordSem'},
  # loc_ok says of a word_loc of wordLang that it is a code
  # pointer with the offset zero (the theorems about it filter a
  # list of word_locs with isWord)
  ('data_to_word_gcProof', 'loc_ok_def'): {'Loc': 'wordLang'},
  # mk_loc gives the word_loc of wordLang that a handler of
  # wordSem jumps to, which nothing in its clause says
  ('data_to_word_gcProof', 'mk_loc_def'): {'Loc': 'wordLang'},
  # the program that this takes apart is stackLang's, which only
  # the annotation on the second component says
  ('stackSem', 'dest_Seq_def'): {'Seq': 'stackLang'},
  # word_exp reads a wordLang expression, so its Const is
  # wordLang's and not the Const of an asm instruction
  ('stackSem', 'word_exp_def'): {'Const': 'wordLang'},
  # the Const of an asm instruction takes a register and a word,
  # the Const of a wordLang expression the word alone
  ('stackSem', 'inst_def'):
    {'Const': {2: 'asm', 1: 'wordLang'}},
  # the memory operation of a ShareInst is asm's and takes no
  # arguments, where the Load and the Store of a wordLang
  # expression take some
  ('wordConvs', 'full_inst_ok_less_def'):
    {'Load': {0: 'asm'}, 'Store': {0: 'asm'}},
  ('stackProps', 'addr_ok_def'):
    {'Load': {0: 'asm'}, 'Store': {0: 'asm'}},
  # every Jump of line_ok is the asm instruction that the line
  # encodes to, not the LabAsm of a labLang line
  ('lab_to_targetProof', 'line_ok_def'): {'Jump': 'asm'},
  ('lab_to_targetProof', 'line_encd_def'): {'Jump': 'asm'},
  ('lab_to_targetProof', 'line_encd0_def'): {'Jump': 'asm'},
  # the memory operation that a ShareInst takes is asm's and
  # takes no arguments, as it is in addr_ok beside this one
  ('stackProps', 'addr_name_def'):
    {'Load': {0: 'asm'}, 'Store': {0: 'asm'}},
  # the compile_inc that takes the limit, the split and the cut
  # is bvl_inline's; the one that state_cc takes on its own is
  # bvl_to_bvi's, of a number and a program
  ('bvl_to_bviProof', 'full_cc_def'):
    {'compile_inc': {3: 'bvl_inline', 0: 'bvl_to_bvi'}},
  ('bvl_to_bviProof', 'full_co_def'):
    {'compile_inc': {3: 'bvl_inline', 0: 'bvl_to_bvi'}},
  # the prog_comp with three arguments in front of the program is
  # stack_remove's, the one without arguments stack_alloc's
  ('stack_to_lab', 'compile_no_stubs_def'):
    {'prog_comp': {3: 'stack_remove', 0: 'stack_alloc'}},
  # these are about the programs of stackLang and of bvl, which
  # the patterns alone do not say
  ('stackProps', 'extract_labels_def'): {'*': 'stackLang'},
  ('bvl_inlineProof', 'exp_rel'): {'*': 'bvl'},
  # these pass from one language to another one that has the same
  # constructor names: the body is of the second one
  ('flat_to_clos', 'compile_def'): {'*': 'closLang'},
  ('word_to_stackProof', 'compile_result_def'): {'*': 'stackSem'},
  ('bvi_tailrecProof', 'op_id_val_def'): {'*': 'bvlSem'},
  ('bvl_to_bviProof', 'adjust_bv_def'): {'*': 'bvlSem'},
  # the term that this encodes an inferencer type as is the one
  # of the unification library
  ('unify', 'encode_infer_t_def'): {'Var': 'term'},
  # this gives back a wordLang program, whose Seq, Set and If
  # word_alloc's live_tree and word_bignum's mini have as well
  ('word_cse', 'word_cse_def'): {'*': 'wordLang'},
  # the comp that this is about is the one of stack_remove
  ('stack_removeProof', 'code_rel_def'): {'comp': 'stack_remove'},
  # the values of the semantics of bvi are bvlSem's
  ('bvi_tailrecProof', 'env_rel_def'): {'*': 'bvlSem'},
  # the op whose size this adds is closLang's
  ('closSem', 'exp_alt_size_def'): {'op_size': 'closLang'},
  # the values that these relations are about are flatSem's
  ('flat_patternProof', 'v_rel'): {'*': 'flatSem'},
  # the program comparison of stack_alloc, whose pass this is
  ('stack_allocProof', 'make_init_def'): {'prog_comp': 'stack_alloc'},
  # the Halt of these is the result of a semantics and not the
  # program of stackLang: a StackAlloc that runs out of stack
  # gives back Halt (Word 2w)
  ('stack_removeProof', 'evaluate_single_stack_alloc'):
    {'Halt': 'stackSem'},
  ('stack_removeProof', 'evaluate_stack_alloc'): {'Halt': 'stackSem'},
  ('stack_removeProof', 'comp_correct'): {'Halt': 'stackSem'},
  # the evaluate of these is the one of the target machine, which
  # takes a configuration, an oracle, a clock and a machine state
  ('lab_to_targetProof', 'evaluate_ignore_clocks'):
    {'evaluate': 'targetSem'},
  ('lab_to_targetProof', 'evaluate_nop_steps'):
    {'evaluate': 'targetSem', 'upd_pc': 'asmSem'},
  ('lab_to_targetProof', 'asm_step_IMP_evaluate_step_nop'):
    {'evaluate': 'targetSem'},
  # the state whose pc this writes back is an asm_state
  ('lab_to_targetProof', 'upd_pc_with_pc'): {'upd_pc': 'asmSem'},
  # what the memory of a labSem state holds is a word_loc, so the
  # Loc it is not is wordLang's and not the instruction of asm
  ('lab_to_targetProof', 'write_bytearray_NOT_Loc'):
    {'Loc': 'wordLang'},
}

# NB: the key of an override is (theory, name of the OCaml
# binding), and the name of the binding lowercases a name that
# starts with a capital and has no other capital in it: the
# override of word_cse's Seqs_def is keyed ('word_cse',
# 'seqs_def').

# definitions whose patterns need the type of their constructor on
# them: the name is one that several theories in scope have, and
# the definition does not say which one it is anywhere else
ANNOTATE = set([
])

# the ML code of a source that the port has in OCaml: the key is a
# string of the first ML block of the run that the OCaml replaces,
# the value is (a string of the last block of the run, the OCaml).
# The port writes the OCaml where the source has its ML and drops
# the blocks in between -- they are ported, so there is no reason
# to keep them in a comment
ML_PORTED = {
  # the body of CopyByteStr and of CopyByteAw8 is built by the ML
  # of the source from the term of the copy and a function that
  # gives the variable of an argument
  ('flat_to_clos', 'fun var_fun'):
    ('val checkF',
     open(os.path.dirname(os.path.abspath(__file__)) +
          '/flat_to_clos_check.ml').read()),
  ('word_bignum', 'val Skip_tm'):
    ('val def = mc_use_fac_def',
     open(os.path.dirname(os.path.abspath(__file__)) +
          '/word_bignum_todeep.ml').read()),
}

# definitions that are ported by hand (the text replaces the whole
# translation of the Definition block)
REPLACE = {
  # programs that HOL4 computes with the ML code of its translator (the
  # basis is 0.9 MB in print and the program of the REPL 1.7 MB): a
  # constant of the port without a value
  ('basisProg', 'basis_def'): '''
(* basis: the declarations that the ML code of the source has collected;
   the value is a program that the port leaves out *)
cake_declare "basis" `:dec list`;;
''',
  ('repl_moduleProg', 'repl_prog_def'): '''
(* repl_prog: the declarations that the ML code of the source has collected;
   the value is a program that the port leaves out *)
cake_declare "repl_prog" `:dec list`;;
''',
  # and the two that the source writes as a quotation of CakeML
  ('compiler64Prog', 'report_exn_dec_def'): '''
(* HOL4 compiler64ProgScript.sml:498-506: the declaration that prints the
   exception of the REPL, which the source parses as CakeML *)
cake_declare "report_exn_dec" `:dec list`;;
''',
  ('compiler64Prog', 'report_error_dec_def'): '''
(* HOL4 compiler64ProgScript.sml:518-524: the declaration that prints the
   error message of the REPL, which the source parses as CakeML *)
cake_declare "report_error_dec" `:dec list`;;
''',
  # the value that cv_eval computes is the one that this says
  ('repl_init_types', 'repl_prog_types_def'): '''
(* repl_prog_types: the value that the evaluation of this term gives *)
let repl_prog_types_thm = new_specification ["repl_prog_types"] (prove
 (`?types. infertype_prog_inc (init_config,start_type_id) repl_prog =
           M_success types`,
  CHEAT_TAC));;
''',
  ('repl_init_types', 'repl_prog_env_def'): '''
(* repl_prog_env: the environment after the program of the REPL, which HOL4
   reads off a theorem that ML code of the source makes *)
cake_declare "repl_init_types_repl_prog_env"
  `:semanticPrimitives_v sem_env`;;
''',
  # the state and the environment after the program of the REPL, which
  # HOL4 reads off the theorem that ML code of it makes
  ('repl_init', 'repl_prog_st_def'): r"""
(* repl_prog_st: HOL4 takes the state after the whole program of the REPL
   from a theorem that ML code of the source makes; its value is a program
   that the port leaves out *)
cake_declare "repl_prog_st"
  (let args,res = splitlist dest_fun_ty (type_of `basis_ffi`) in
   itlist mk_fun_ty args
     (mk_type("semanticPrimitives_state",snd(dest_type res))));;
""",
  # a value of semanticPrimitives and a value of flatSem have the
  # same constructor names, and one clause of these uses both: the
  # comparison is of the value it reads and the result is of the
  # one it builds, so neither a rule for the definition nor one
  # for the clause can say it
  ('flatSem', 'v_to_flat_def'): r"""
let v_to_flat_def = new_definition
  `v_to_flat x1 =
      match x1 with
        semanticPrimitives_Litv v -> flatSem_Litv v
      | (semanticPrimitives_Conv x y) ->
     (if semanticPrimitives_Conv x y = semanticPrimitives_Boolv T then
       flatSem_Boolv T else
      if semanticPrimitives_Conv x y = semanticPrimitives_Boolv F then
        flatSem_Boolv F else flatSem_Vectorv [])
      | _67 -> flatSem_Vectorv []`;;
""",
  ('flatSem', 'flat_to_v_def'): r"""
let flat_to_v_def = new_definition
  `flat_to_v x1 =
      match x1 with
        flatSem_Litv v -> semanticPrimitives_Litv v
      | (flatSem_Conv x y) ->
     (if flatSem_Conv x y = flatSem_Boolv T then
       semanticPrimitives_Boolv T else
      if flatSem_Conv x y = flatSem_Boolv F then
        semanticPrimitives_Boolv F else
          semanticPrimitives_Vectorv [])
      | _68 -> semanticPrimitives_Vectorv []`;;
""",
  ('compiler', 'help_string_def'): help_string(),
  # HOL4 states the string that EVAL computes from the git commit
  # of CakeML, the one of HOL4, the version of PolyML and the time
  # of the build; a source level port cannot have any of the four,
  # so it states the expression that HOL4 evaluates, with the
  # three versions absent and the date the empty string
  ('compiler', 'current_build_info_str_def'): r"""
let current_build_info_str_def = new_definition
  `current_build_info_str =
     (let commit = print_option (implode "CakeML:")
                     (NONE:mlstring option) in
     let hol = print_option (implode "HOL4:  ")
                 (NONE:mlstring option) in
     let poly = print_option (implode "PolyML:")
                  (NONE:mlstring option) in
       mlstring_concat
         [implode "The CakeML compiler\n\n";
          implode "Version details:\n"; implode "";
          implode "\n"; commit; hol; poly])`;;
""",
  # HOL4 builds the bodies of these two with the ML function
  # check1 of the source file, which takes the term of the copy
  # and a function that gives the variable of an argument: the
  # port writes out what check1 computes (the variable of the
  # argument n of CopyByteStr is Var t (2 - n) and the one of
  # CopyByteAw8 is Var t (4 - n))
  ('flat_to_clos', 'CopyByteStr_def'): r"""
let CopyByteStr_def = new_definition
  (mk_eq (`(CopyByteStr (t:tra)):clos_exp`,checkT));;
""",
  ('flat_to_clos', 'CopyByteAw8_def'): r"""
let CopyByteAw8_def = new_definition
  (mk_eq (`(CopyByteAw8 (t:tra)):clos_exp`,checkF));;
""",
  # the compiler that the oracle relation takes is a compiler_fun,
  # whose v is the one of semanticPrimitives; the port expands the
  # abbreviation in the theory that uses it, where v is flatSem's
  ('source_to_flatProof', 'orac_rel_inner_def'): r'''
let orac_rel_inner_def = new_definition
  `orac_rel_inner dec s (s_compiler:compiler_fun) (g:dec list->dec
  list) c <=>
     (!k env_id state_v decs. eval_oracle_state_oracle s k =
       (env_id,state_v,decs) ==>
         (let x = THE (dec state_v) in
         let f_decs = SND (inc_compile_prog env_id (FST x) (g decs))
           in install_config_compile_oracle
         c k = (SND x,f_decs) /\
         (~(s_compiler (env_id,state_v,decs) = NONE) ==>
             (?bytes words f_st st_v2. install_config_compile
             c (SND x) f_decs = SOME (bytes,words,f_st) /\
             s_compiler (env_id,state_v,decs) = SOME
               (st_v2,bytes,words) /\
             (!x2. dec st_v2 = SOME x2 ==> SND x2 = f_st)))))`;;
''',
  # the int_beg and int_end arrays of the state hold integers and
  # the others natural numbers, which the port cannot tell from
  # the numerals of the record that gives the initial values
  ('linear_scan', 'run_linear_reg_alloc_intervals_def'): r'''
let run_linear_reg_alloc_intervals_def = new_definition
  `run_linear_reg_alloc_intervals ct k forced moves
     reglist_unsorted invbij nmax =
     run_i_linear_scan_hidden_state
       (linear_reg_alloc_and_extract_coloration ct k forced moves
         reglist_unsorted invbij nmax)
       (mk_i_linear_scan_hidden_state (nmax + 1,0)
         ((nmax + 1,&1):num#int) ((nmax + 1,&1):num#int)
         (nmax + 1,0) (LENGTH moves,(0,(0,0))))`;;
''',
  # the word of the immediate is the one of the state, which
  # nothing in the clauses says: the types are written out, as the
  # pre version of the source writes them
  ('word_bignumProof', 'eval_ri_def'): r'''
let eval_ri_def = define_cases
  `(eval_ri (s:'a word_bignumProof_state) (Reg r) =
      eval_exp s (word_Var r)) /\
   (eval_ri (s:'a word_bignumProof_state) (Imm (w:'a word)) = w)`;;
''',
  # the ~ of HOL4 is the complement of a word as well as the
  # negation of a truth value, which the port can only tell from
  # the type: here it is the word one (word_1comp)
  ('multiword', 'single_sub_def'): r'''
let single_sub_def = new_definition
  `single_sub (x:'a word) (y:'a word) c =
     single_add x (word_1comp y) c`;;
''',
  # HOL4 states the list that EVAL computes for the expression
  # below, in which the type and the configuration are free (the
  # names of the stubs depend on neither, or EVAL could not have
  # computed the list); the port states the expression, with the
  # two of them instantiated, which is the same list
  ('data_to_wordProof', 'stubs_fst_def'): r'''
let stubs_fst_def = new_definition
  `stubs_fst = MAP FST (data_to_word_stubs (:1)
                 (ARB:data_to_word_config))`;;
''',
  # HOL4 states the call tree that EVAL computes for the
  # expression below, in which the type and the fields of the
  # configuration other than the two that are given are free
  # (the value does not depend on them, or EVAL could not have
  # computed it); the port states the expression, with the type
  # and the configuration instantiated, which is the same tree
  ('data_to_word', 'AnyArith_call_tree_def'): r'''
let AnyArith_call_tree_def = new_definition
  `AnyArith_call_tree =
     full_call_graph AnyArith_location
       (fromAList (data_to_word_stubs (:1)
          (data_to_word_config_has_longdiv_fupd (K F)
             (data_to_word_config_call_empty_ffi_fupd (K F) ARB))))`;;
''',
  # HOL4 proves the termination with the induction principle
  # of llistTheory's eventually; the port proves the
  # existence of the function with the number of steps to
  # the first tail that satisfies P as the witness (the
  # lemmas that it needs are in ml/lib/llist.ml)
  ('misc', 'lnext_def'): r'''
let lnext_def =
  let th = prove
   (`?Lnext. !P (ll:A llist).
       Lnext P ll = if eventually P ll then
                      if P ll then 0
                      else SUC (Lnext P (THE (LTL ll)))
                    else ARB`,
    EXISTS_TAC
     `\P (ll:A llist).
        if eventually P ll
        then minimal n. ?u. LDROP n ll = SOME u /\ P u
        else ARB` THEN
    REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC MINIMAL_UNIQUE THEN BETA_TAC THEN CONJ_TAC THENL
       [EXISTS_TAC `ll:A llist` THEN ASM_REWRITE_TAC[LDROP_0];
        REWRITE_TAC[LT]];
      MP_TAC(SPECL [`P:A llist->bool`; `ll:A llist`]
                   eventually_LTL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A llist` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[THE] THEN
      MP_TAC(SPEC `\n. ?u. LDROP n (ll:A llist) = SOME u /\ P u`
                  MINIMAL_SUC) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `eventually (P:A llist->bool) ll` THEN
          REWRITE_TAC[eventually] THEN MESON_TAC[];
          REWRITE_TAC[LDROP_0; injectivity "option"] THEN
          ASM_MESON_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      ASM_MESON_TAC[LDROP_SUC]]) in
  new_specification ["Lnext"] th;;
''',
  # HOL4 computes the value with EVAL (of the expression below) and
  # states the numeral; the port states the expression, which is the
  # same number
  ('infer', 'start_type_id_def'): '''
let start_type_id_def = new_definition
  `start_type_id =
     ITLIST MAX (CONS Tlist_num (CONS Tbool_num prim_type_nums)) 0 +
       1`;;
''',
  # HOL4 overloads * with the separating conjunction (and ~ with
  # SEP_HIDE, which the port does not need)
  ('set_sep', 'STAR_def'): '''
let STAR_def = new_definition
  `STAR p q = (\\s. ?u v. SPLIT s (u,v) /\\ p u /\\ q v)`;;

overload_interface("*",
  `STAR:((A->bool)->bool)->((A->bool)->bool)->(A->bool)->bool`);;
''',
  # HOL4 matches the number of elements with overlapping patterns and
  # a catch-all clause; the port uses nested conditionals, so that the
  # termination conditions have the guards that they need
  ('mergesort', 'mergesortN_def'): '''
let mergesortN_def,mergesortN_ind = define_wf
  `MEASURE (\\(R,n,l). n)`
  `(mergesortN R n l =
     if n = 0 then [] else
     if n = 1 then (match l with [] -> [] | CONS x l -> [x]) else
     if n = 2 then
       (match l with
          [] -> []
        | [x] -> [x]
        | CONS x (CONS y l) -> sort2 R x y) else
     if n = 3 then
       (match l with
          [] -> []
        | [x] -> [x]
        | [x; y] -> sort2 R x y
        | CONS x (CONS y (CONS z l)) -> sort3 R x y z) else
     let len1 = DIV2 n in
       mergesort_merge R
         (mergesortN R (DIV2 n) l)
         (mergesortN R (n - len1) (DROP len1 l)))`;;
''',
  ('mergesort', 'mergesortN_tail_def'): '''
let mergesortN_tail_def,mergesortN_tail_ind = define_wf
  `MEASURE (\\(negate,R,n,l). n)`
  `(mergesortN_tail negate R n l =
     if n = 0 then [] else
     if n = 1 then (match l with [] -> [] | CONS x l -> [x]) else
     if n = 2 then
       (match l with
          [] -> []
        | [x] -> [x]
        | CONS x (CONS y l) -> sort2_tail negate R x y) else
     if n = 3 then
       (match l with
          [] -> []
        | [x] -> [x]
        | [x; y] -> sort2_tail negate R x y
        | CONS x (CONS y (CONS z l)) -> sort3_tail negate R x y z) else
     let len1 = DIV2 n in
     let neg = ~negate in
       merge_tail neg R (mergesortN_tail neg R (DIV2 n) l)
                        (mergesortN_tail neg R (n - len1)
                                         (DROP len1 l))
                        [])`;;
''',
}

# definitions that the port does not have yet, with the reason; the
# port writes the HOL4 text in a comment, so that the gap is visible
# in the file (PENDING.md lists them all)
# the ML values that a source antiquotes into a definition and
# that ML code computes: the port writes the expression that HOL4
# evaluates, which is provably the same value (see PENDING.md)
# Phase three has not started.  The proof store (proofs/**.prf)
# and the blocks that were only built to carry a proof -- the
# tactics and the lemmas of the port's own, which are in
# proofs/extra/<theory>.prf -- are kept in the repository and
# are not written into ml/: every theorem is a CHEAT_TAC, which
# is what phase two leaves.  A block that introduces a constant
# is not proof material and stays, because a statement may name
# what it defines (gram's cmlG, the configurations of the
# targets).
#
# Set this to True to bring the proofs back.
PHASE_THREE = False

# what makes a block of the overrides a definition and not a
# proof: it introduces a constant, so the port needs it whether
# there are proofs or not
INTRODUCES = (
  'new_definition', 'new_specification', 'new_type_abbrev',
  'define_cases', 'define_rec', 'define_wf', 'define_general',
  'define_shaped_rec', 'define_datatype', 'define_record',
  'define_cases_clauses', 'define_wf_tac', 'cake_inductive',
  'cake_declare', 'assume_definition', 'make_size', 'new_axiom',
)


# and what makes it a proof: it proves something, or it is a
# tactic or a rule to be used in one
PROVES = (
  ' prove', '=prove', '_TAC', 'THEN', 'MATCH_MP', 'CONJUNCT',
  'SPEC_ALL', 'GEN_ALL', 'REWRITE_RULE', 'SIMP_RULE', 'W(fun',
  'UNDISCH', 'ASSUME ',
)


def code_only(text):
  """the text of a block with its comments taken out: a word in a
     comment does not say what the block is.  The comment of
     data_to_word_memoryProof\'s word_eq names TERM_TAC, where the
     block itself only puts a fact where TERM_TAC reads it, and
     without this the block went for a proof and the definition
     lost the fact its termination goes by"""
  out, depth, i = [], 0, 0
  while i < len(text):
    if text.startswith('(*', i): depth += 1; i += 2; continue
    if depth and text.startswith('*)', i): depth -= 1; i += 2; continue
    if not depth: out.append(text[i])
    i += 1
  return ''.join(out)


def proof_only(text):
  """is this block of the overrides there for a proof alone?  It
     has to say so (it proves something, or it is a tactic), and
     it must introduce no constant: a block that is neither --
     a `needs' line, say -- is not proof material"""
  text = code_only(text)
  # a block that writes into one of the stores the definition
  # machinery reads (cake_term_facts, cake_term_lemmas,
  # admissible_extra, cake_cheat_budget) is what makes a
  # definition of the file go through, whatever else is in it
  if ':=' in text: return False
  return (any(k in text for k in PROVES)
          and not any(k in text for k in INTRODUCES))
# the conjuncts of the induction theorem of wordSem's evaluate that
# two statements of wordProps pick out by the constructor they are
# about, each the goal at one pattern of evaluate
def word_clock_goals(vs, goal):
  pats = ['Skip', 'Alloc n names',
          'StoreConsts t1 t2 addr offset words', 'Move pri moves',
          'Inst i', 'Assign v exp', 'Get v name', 'Set v exp',
          'OpCurrHeap b dst src', 'Store exp v', 'Return n ms',
          'Raise n', 'wordLang$Break k', 'wordLang$Continue k',
          'LocValue r l1', 'Install ptr len dptr dlen names',
          'CodeBufferWrite r1 r2', 'DataBufferWrite r1 r2',
          'FFI ffi_index ptr1 len1 ptr2 len2 names',
          'ShareInst op v exp']
  return ' /\\ '.join(
    '(!%s. %s)' % (' '.join(p.split()[1:] + ['s'] + vs),
                   goal.replace('%s', '(' + p + ')'))
    for p in pats)


CONFIG_FIXED = [
  '%s.source_conf.pattern_cfg = %s.source_conf.pattern_cfg',
  '%s.clos_conf.max_app = %s.clos_conf.max_app',
  '%s.clos_conf.do_call = %s.clos_conf.do_call',
  'IS_SOME %s.clos_conf.known_conf = '
  'IS_SOME %s.clos_conf.known_conf',
  'known_static_conf %s.clos_conf.known_conf = '
  'known_static_conf %s.clos_conf.known_conf',
  '%s.clos_conf.do_mti = %s.clos_conf.do_mti',
  '%s.bvl_conf.inline_size_limit = %s.bvl_conf.inline_size_limit',
  '%s.bvl_conf.split_main_at_seq = %s.bvl_conf.split_main_at_seq',
  '%s.bvl_conf.exp_cut = %s.bvl_conf.exp_cut',
  '%s.bvl_conf.do_tailrec = %s.bvl_conf.do_tailrec',
  '%s.bvl_conf.do_tmc = %s.bvl_conf.do_tmc',
  '%s.data_conf = %s.data_conf',
  '%s.word_to_word_conf.reg_alg = %s.word_to_word_conf.reg_alg',
  '%s.stack_conf = %s.stack_conf',
]


# the programs of cfDiv,
#
#   fun tailrec f x = case f x of Inl x => tailrec f x | Inr y => y
#   fun repeat f x = repeat f (f x)
#
# as its process_topdecs parses and normalises them: what is not a
# variable gets a name, and the first name of cfNormaliseLib is " v0"
CFDIV_FX = 'Let (SOME « v0») (App Opapp [Var(Short «f»); Var(Short «x»)]) '
CFDIV_TAILREC = CFDIV_FX + (
  '(Mat (Var(Short « v0»)) '
  '[(Pcon (SOME(Short «Inl»)) [Pvar «x»], '
  'App Opapp [App Opapp [Var(Short «tailrec»); Var(Short «f»)]; '
  'Var(Short «x»)]); '
  '(Pcon (SOME(Short «Inr»)) [Pvar «y»], Var(Short «y»))])')
CFDIV_REPEAT = CFDIV_FX + (
  '(App Opapp [App Opapp [Var(Short «repeat»); Var(Short «f»)]; '
  'Var(Short « v0»)])')


def checked(pats):
  """what makes runtime_check's functions look at every constructor"""
  return lambda v: '(case %s of %s)' % (
    v, ' | '.join(p + ' => ()' for p in pats.split(' | ')))


check_type = checked('Tyvar v3 | Tyapp v4 v5')
check_term = checked('Var v8 v9 | Const v10 v11 | Comb v12 v13 | Abs v14 v15')

ANTIQUOTE = {
  # the order that word_alloc's canonize_moves sorts by, which the source
  # takes out of its definition
  ('backend_cv', 'tm'):
    '(\\(p1,x1,y1) (p2,x2,y2). if x1 = x2 then (if y1 = y2 then p1 < p2 '
    'else y1 < y2) else x1 < x2)',
  ('runtime_check', 't1'): check_type('t1'),
  ('runtime_check', 't2'): check_type('t2'),
  ('runtime_check', 'tm'): check_term('tm'),
  ('runtime_check', "tm'"): check_term("tm'"),
  ('runtime_check', 'th'): checked('Sequent v v1')('th'),
  ('cfDiv', 'tailrec_clos'):
    '[(«tailrec», «f», Fun «x» (' + CFDIV_TAILREC + '))]',
  ('cfDiv', 'tailrec_body'): '(' + CFDIV_TAILREC + ')',
  ('cfDiv', 'repeat_clos'):
    '[(«repeat», «f», Fun «x» (' + CFDIV_REPEAT + '))]',
  ('cfDiv', 'repeat_body'): '(' + CFDIV_REPEAT + ')',
  # instances of an induction theorem, at the goal that the source
  # writes just before it
  ('wordProps',
     'let fun sel s = first (can (find_term (can (match_term (Term '
     '[QUOTE s]))))) ind_goals in list_mk_conj (map sel ["Skip", '
     '"Alloc", "StoreConsts", "Move", "Inst", "Assign", "Get", '
     '"Set", "OpCurrHeap", "Store", "Return", "Raise", '
     '"wordLang$Break", "wordLang$Continue", "LocValue", "Install", '
     '"CodeBufferWrite", "DataBufferWrite", "FFI", "ShareInst"]) end'):
    word_clock_goals(["r", "s'"],
      "evaluate (%s, s) = (r, s') ==> s'.clock = s.clock"),
  ('wordProps',
     'let fun sel s = first (can (find_term (can (match_term (Term '
     '[QUOTE s]))))) ind_goals2 in list_mk_conj (map sel ["Skip", '
     '"Alloc", "StoreConsts", "Move", "Inst", "Assign", "Get", '
     '"Set", "OpCurrHeap", "Store", "Return", "Raise", '
     '"wordLang$Break", "wordLang$Continue", "LocValue", "Install", '
     '"CodeBufferWrite", "DataBufferWrite", "FFI", "ShareInst"]) end'):
    word_clock_goals(['k'],
      'evaluate (%s, s with clock := k) = '
      '(\\(r,s). (r,s with clock := k)) (evaluate (%s,s))'),
  ('bvi_to_dataProof', 'compile_exp_lemma |> concl |> dest_imp |> fst'):
    'evaluate ([exp],env,s1) = (res,s2) /\\ '
    'res <> Rerr (Rabort Rtype_error) /\\ '
    'var_corr env (GENLIST I n) (map data_to_bvi_v t1.locals) /\\ '
    '(!k. n <= k ==> lookup k t1.locals = NONE) /\\ '
    'state_rel s1 t1 /\\ '
    '(isException res ==> jump_exc t1 <> NONE)',
  # cake_configs_eq at the parts of a configuration that no
  # compilation changes
  ('backendProof', 'orac_eq_prop'):
    "compile asm_conf c prog = SOME (b,bm,c') ==> " +
    ' /\\ '.join(
      f % ("c'", 'c') for f in CONFIG_FIXED) + ' /\\ ' +
    ' /\\ '.join(
      f % ("(cake_configs asm_conf c' src x)", 'c')
      for f in CONFIG_FIXED),
  # the call of main that these two make with an ML function
  ('cfMain', 'main_call'):
    'Dlet unknown_loc (Pcon NONE []) '
    '(App Opapp [Var (Short fname); Con NONE []])',
  ('basis_ffi', 'main_call'):
    '(Dlet unknown_loc (Pcon NONE []) '
    '(App Opapp [Var (Short fname); Con NONE []]))',
  # the stamp of what EVAL makes of sub_exn_v
  ('ml_monad_translator', 'Stamp_Subscript'): 'ExnStamp 3',
  # the last argument of the last conjunct of is_std_interpretation
  ('holSemanticsExtra', 'Equalsem'):
    '(λl. (Abstract (HD l) (Funspace (HD l) boolset) '
    '(λx. Abstract (HD l) boolset (λy. Boolean (x = y)))))',
  # the stamps of the exceptions of the basis, in the order in which
  # the program declares them: the four that every program starts
  # with (bind_stamp and the three after it) are 0 to 3
  ('mlbasicsProg', 'Fail_'): 'ExnStamp 4',
  ('TextIOProg', 'BadFileName'): 'ExnStamp 5',
  ('TextIOProg', 'InvalidFD'): 'ExnStamp 6',
  ('TextIOProg', 'EndOfFile'): 'ExnStamp 7',
  ('TextIOProg', 'IllegalArgument'): 'ExnStamp 8',
  # and two of a type, whose number is how many types the program has
  # declared before it.  The ML of the translator declares those, so
  # the port has a number of which it says nothing (EXTRA_BEFORE)
  ('TextIOProg', 'instreambuffered_con_stamp'):
    'SOME (4,TypeStamp «InstreamBuffered» instreambuffered_type_num)',
  ('HashtableProg', 'hashtable_con_stamp'):
    'SOME (4,TypeStamp «Hashtable» hashtable_type_num)',
  # the smallest positive subnormal and the positive zero of the
  # double format, which HOL4 writes as the value of its EVAL of
  # fp64_to_float: that splits a 64 bit word into the sign (bit
  # 63), the exponent (bits 62 to 52) and the significand (bits 51
  # to 0), so 1w is a significand of one with everything else zero
  # and 0w is all three zero.  The record the port writes is the
  # mk_float of the three, as the neginf64 above them is
  ('DoubleProg', 'rhs $ concl $ EVAL \u201cfp64_to_float 1w\u201d'):
    '<| Sign := 0w; Exponent := 0w; Significand := 1w |>',
  ('DoubleProg', 'rhs $ concl $ EVAL \u201cfp64_to_float 0w\u201d'):
    '<| Sign := 0w; Exponent := 0w; Significand := 0w |>',

  # exp_tm is rhs (concl (EVAL ``10n ** exp_for_dec_enc``))
  ('mlint', 'exp_tm'): '10 EXP exp_for_dec_enc',
  # the state variables that ML code makes with a type that it
  # computes from the type of an evaluate: the state of the
  # semantics that the theorems of the file are about
  ('bvi_tailrecProof', 's'): "(s:(num#'c,'ffi) bviSem$state)",
  ('bvi_tailrecProof', 's1'): "(s:('c,'ffi) bviSem$state)",
  ('source_to_flatProof', 's'):
    "(s:'ffi semanticPrimitives$state)",
  # the value of closure_tag, which backend_common defines as 30
  # (HOL4 clos_to_bvlProofScript.sml:1446 antiquotes
  # closure_tag_def |> concl |> rand)
  ('clos_to_bvlProof', 'closure_tag_def |> concl |> rand'): '30',
  # the right-hand side of stack_alloc's prog_comp, which HOL4
  # antiquotes to say that the function is that lambda (HOL4
  # stack_allocProofScript.sml:6076)
  ('stack_allocProof', 'rhs (concl (SPEC_ALL prog_comp_def))'):
    '(n,FST (comp n (next_lab p 2) p))',
  # the goal that sixty of data_to_word_assignProof's theorems
  # are stated with (HOL4 data_to_word_assignProofScript.sml:
  # 1765-1778).  It relates a state of dataSem, which it calls s,
  # to one of wordSem, which it calls t, and the two semantics
  # have cut_state_opt, get_vars, set_var, do_app, ffi, locals,
  # stack_max and evaluate each: HOL4 reads them in the scope of
  # the file and the port cannot, so the names are qualified here
  # as HOL4 resolves them.  Nothing else of the goal is changed.
  ('data_to_word_assignProof', 'assign_thm_goal'): r'''
   state_rel c l1 l2 (s:('c,'ffi) dataSem$state)
     (t:('a,'c,'ffi) wordSem$state) NONE locs /\
   (op_requires_names op <> (names_opt = NONE)) /\
   dataSem$cut_state_opt names_opt s = SOME x /\
   dataSem$get_vars args s.locals = SOME vals /\
   t.termdep > 1 /\
   dataSem$do_app op vals x = Rval (v,s2) ==>
   ?q (r:('a,'c,'ffi) wordSem$state).
     wordSem$evaluate (FST (assign c n l dest op args names_opt),t)
       = (q,r) /\
     (q = SOME NotEnoughSpace ==>
      r.ffi = t.ffi /\ option_le r.stack_max s2.stack_max /\
      (c.gc_kind <> None ==> ~s2.safe_for_space)) /\
     (q <> SOME NotEnoughSpace ==>
      state_rel c l1 l2 (dataSem$set_var dest v s2) r NONE locs /\
      q = NONE)''',
}

NOT_YET = {
  # the step functions of the tail recursive versions of the
  # unification algorithm, which HOL4 makes with ML code
  # (tcallify_th of tcallUnifLib turns the equation of a function
  # into the step function of a TAILREC): the port cannot run that
  # code, so it declares the four constants (EXTRA_BEFORE below)
  # and ports the seven definitions that use them
  ('unify', 'cvwalk_code_def'): 'tcallify_th makes it with ML code',
  ('unify', 'kcocwl_code_def'): 'tcallify_th makes it with ML code',
  ('unify', 'kcwalkstarwl_code_def'):
    'tcallify_th makes it with ML code',
  ('unify', 'cunify_code_def'): 'tcallify_th makes it with ML code',
}

# Type blocks whose type HOL4 computes with ML code, with the type
# that it computes
TYPE_TEXT = {
  # type_of ``primTypes$prim_tenv.t``, the type of the t field of a
  # type_env, which typeSystem calls tenv_abbrev
  ('infer', 'err_var'): 'tenv_abbrev',
}

# definitions that HOL4 generates with ML code, so that there is no
# Definition block to translate; the port has them by hand, and they
# are put just after the needs of the file
# EXTRA_BEFORE: text that the port writes before a definition
EXTRA_BEFORE = {
  ('backend_arm8_cv', 'e_sf_word32_F'): '''
(* e_sf is a function of the machine model of ARMv8, which is outside the
   port *)
cake_declare "e_sf" `:(N)word->(1)word`;;
''',
  # the targets of the two machine models that are outside the port: the
  # state of the machine is a type that nothing is known of
  ('x64_targetProof', 'x64_encoder_correct'): '''
(* HOL4 x64_targetScript.sml:256-267: the target, a record with the
   functions of the machine model of x64, which is outside the port *)
new_type ("x64_state",0);;
new_type ("x64_proj",0);;
cake_declare "x64_target" `:(64,x64_state,x64_proj)target`;;
''',
  ('arm8_targetProof', 'arm8_encoder_correct'): '''
(* HOL4 arm8_targetScript.sml:349-360: the target, a record with the
   functions of the machine model of ARMv8, which is outside the port *)
new_type ("arm8_state",0);;
new_type ("arm8_proj",0);;
cake_declare "arm8_target" `:(64,arm8_state,arm8_proj)target`;;
''',
  # the values of the types of the compiler, as the translator makes them
  ('decProg', 'IsTypeRep_AST_DEC_v'): '''
cake_declare "AST_DEC_TYPE" `:ast_dec->semanticPrimitives_v->bool`;;
cake_declare "AST_DEC_v" `:ast_dec->semanticPrimitives_v`;;
''',
  ('decodeProg', 'IsTypeRep_BACKEND_CONFIG_v'): '''
cake_declare "BACKEND_CONFIG_TYPE"
  `:backend_config->semanticPrimitives_v->bool`;;
cake_declare "BACKEND_CONFIG_v" `:backend_config->semanticPrimitives_v`;;
''',
  ('compiler64Prog', 'semantics_compiler64_prog'): '''
(* the program that the ML code of the source has collected *)
cake_declare "compiler64_prog" `:dec list`;;
''',
  ('compiler32Prog', 'semantics_compiler32_prog'): '''
(* the program that the ML code of the source has collected *)
cake_declare "compiler32_prog" `:dec list`;;
''',
  ('cv_std', 'from_fmap_def'): '''
let from_sptree_sptree_spt_def,from_sptree_sptree_spt_ind = define_guess
  `(from_sptree_sptree_spt (f0:'a->cv) LN = cv_Num 0) /\\
   (from_sptree_sptree_spt f0 (LS v01) = cv_Pair (cv_Num 1) (f0 v01)) /\\
   (from_sptree_sptree_spt f0 (BN v0 v11) =
      cv_Pair (cv_Num 2) (cv_Pair (from_sptree_sptree_spt f0 v0)
        (from_sptree_sptree_spt f0 v11))) /\\
   (from_sptree_sptree_spt f0 (BS v0 v1 v2) =
      cv_Pair (cv_Num 3) (cv_Pair (from_sptree_sptree_spt f0 v0)
        (cv_Pair (f0 v1) (from_sptree_sptree_spt f0 v2))))`;;
''',
  ('x64Bootstrap', 'compiler64_compiled'): '''
(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "x64Bootstrap_code" `:word8 list`;;
cake_declare "x64Bootstrap_data" `:64 word list`;;
cake_declare "x64Bootstrap_conf" `:char list`;;

let compiler64_compiled = new_specification
  ["x64Bootstrap_oracle"; "x64Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile x64_config (set_oracle init_conf oracle)
       compiler64_prog = SOME (x64Bootstrap_code,x64Bootstrap_data,info) /\\
     prog_syntax_ok compiler64_prog /\\
     x64Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;
''',
  ('arm8Bootstrap', 'compiler64_compiled'): '''
(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "arm8Bootstrap_code" `:word8 list`;;
cake_declare "arm8Bootstrap_data" `:64 word list`;;
cake_declare "arm8Bootstrap_conf" `:char list`;;

let compiler64_compiled = new_specification
  ["arm8Bootstrap_oracle"; "arm8Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile arm8_config (set_oracle arm8_backend_config oracle)
       compiler64_prog = SOME (arm8Bootstrap_code,arm8Bootstrap_data,info) /\\
     prog_syntax_ok compiler64_prog /\\
     arm8Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;
''',
  ('x64_32Bootstrap', 'compiler32_compiled'): '''
(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "x64_32Bootstrap_code" `:word8 list`;;
cake_declare "x64_32Bootstrap_data" `:64 word list`;;
cake_declare "x64_32Bootstrap_conf" `:char list`;;

let compiler32_compiled = new_specification
  ["x64_32Bootstrap_oracle"; "x64_32Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile x64_config (set_oracle x64_backend_config oracle)
       compiler32_prog = SOME (x64_32Bootstrap_code,x64_32Bootstrap_data,info) /\\
     prog_syntax_ok compiler32_prog /\\
     x64_32Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;
''',
  ('ag32Bootstrap', 'compiler32_compiled'): '''
(* what HOL4 knows of the results of running the compiler in the logic:
   the source abbreviates the code, the data and the text of the
   configuration, and makes the register allocations (oracle) and the
   final configuration (info) from this theorem *)
cake_declare "ag32Bootstrap_code" `:word8 list`;;
cake_declare "ag32Bootstrap_data" `:32 word list`;;
cake_declare "ag32Bootstrap_conf" `:char list`;;

let compiler32_compiled = new_specification
  ["ag32Bootstrap_oracle"; "ag32Bootstrap_info"] (prove
 (`?oracle info.
     backend_compile ag32_config (set_oracle ag32_backend_config oracle)
       compiler32_prog = SOME (ag32Bootstrap_code,ag32Bootstrap_data,info) /\\
     prog_syntax_ok compiler32_prog /\\
     ag32Bootstrap_conf = encode_backend_config info`,
  CHEAT_TAC));;
''',
  ('repl_init', 'repl_rs_thm'):
    'cake_declare "repl_init_env" `:(semanticPrimitives_v)sem_env`;;',
  # the side conditions that the translator leaves to the user
  ('caml_parserProg', 'camlptreeconversion_partition_types_side'):
    'cake_declare "camlptreeconversion_partition_types_side"\n'
    '  (mk_fun_ty (type_of (rand (lhand (concl (SPEC_ALL\n'
    '     partition_types_def))))) bool_ty);;',
  ('compiler32Prog', 'backend_passes_to_bvi_all_side'):
    'cake_declare "backend_passes_to_bvi_all_side"\n'
    '  `:backend_config->ast_dec list->bool`;;',
  ('compiler64Prog', 'backend_passes_to_bvi_all_side'):
    'cake_declare "compiler64Prog_backend_passes_to_bvi_all_side"\n'
    '  `:backend_config->ast_dec list->bool`;;',
  # the constants that HOL4's translator makes for an induction
  # theorem that it cannot prove by itself (translate_no_ind)
  ('to_closProg', 'clos_known_get_size_sc_aux_ind'): 'let clos_known_get_size_sc_aux_ind_def = translator_ind "clos_known_get_size_sc_aux_ind"\n  [] get_size_sc_aux_ind;;',
  ('to_bvlProg', 'bvl_jump_jumplist_ind'): 'let bvl_jump_jumplist_ind_def = translator_ind "bvl_jump_jumplist_ind"\n  [] JumpList_ind;;',
  ('to_bvlProg', 'bvl_inline_is_small_aux_ind'): 'let bvl_inline_is_small_aux_ind_def = translator_ind "bvl_inline_is_small_aux_ind"\n  [] is_small_aux_ind;;',
  ('to_dataProg', 'bvi_to_data_compile_ind'): 'let bvi_to_data_compile_ind_def = translator_ind "bvi_to_data_compile_ind"\n  [] bvi_to_data_compile_ind;;',
  ('parserProg', 'ind_lemma'): 'let ptree_decl_ind_def = translator_ind "ptree_decl_ind"\n  [] ptree_Decl_ind;;',
  ('explorerProg', 'json_to_mlstring_ind'): 'let json_to_mlstring_ind_def = translator_ind "json_to_mlstring_ind"\n  [] json_to_mlstring_ind;;',
  ('sexp_parserProg', 'decode_control_ind'): 'let decode_control_ind_def = translator_ind "decode_control_ind"\n  [] decode_control_ind;;',
  ('to_word32Prog', 'word_cse_ind'): 'let word_cse_word_cse_ind_def = translator_ind "word_cse_word_cse_ind"\n  [`:32`] word_cse_ind;;',
  ('to_word32Prog', 'misc_anub_ind'): 'let misc_anub_ind_def = translator_ind "misc_anub_ind"\n  [] anub_ind;;',
  ('to_word32Prog', 'inst_select_exp_ind'): 'let word_inst_inst_select_exp_ind_def = translator_ind "word_inst_inst_select_exp_ind"\n  [`:32`] inst_select_exp_ind;;',
  ('from_pancake32Prog', 'pan_globals_compile_decs_ind'): 'let pan_globals_compile_decs_ind_def = translator_ind "pan_globals_compile_decs_ind"\n  [`:32`] pan_globals_compile_decs_ind;;',
  ('from_pancake32Prog', 'panptreeconversion_conv_arglist_ind'): 'let panptreeconversion_conv_arglist_ind_def = translator_ind "panptreeconversion_conv_arglist_ind"\n  [`:32`] conv_Exp_ind;;',
  ('from_pancake32Prog', 'conv_Prog_ind'): 'let panptreeconversion_conv_prog_ind_def = translator_ind "panptreeconversion_conv_prog_ind"\n  [`:32`] conv_Prog_ind;;',
  ('from_pancake32Prog', 'panptreeconversion_conv_topdeclist_ind'): 'let panptreeconversion_conv_topdeclist_ind_def = translator_ind "panptreeconversion_conv_topdeclist_ind"\n  [`:32`] conv_TopDecList_ind;;',
  ('from_pancake32Prog', 'panptreeconversion_localise_prog_ind'): 'let panptreeconversion_localise_prog_ind_def = translator_ind "panptreeconversion_localise_prog_ind"\n  [`:32`] localise_prog_ind;;',
  ('to_word64Prog', 'word_cse_ind'): 'let to_word64Prog_word_cse_word_cse_ind_def = translator_ind "to_word64Prog_word_cse_word_cse_ind"\n  [`:64`] word_cse_ind;;',
  ('to_word64Prog', 'misc_anub_ind'): 'let to_word64Prog_misc_anub_ind_def = translator_ind "to_word64Prog_misc_anub_ind"\n  [] anub_ind;;',
  ('to_word64Prog', 'inst_select_exp_ind'): 'let to_word64Prog_word_inst_inst_select_exp_ind_def = translator_ind "to_word64Prog_word_inst_inst_select_exp_ind"\n  [`:64`] inst_select_exp_ind;;',
  ('from_pancake64Prog', 'pan_globals_compile_decs_ind'): 'let from_pancake64Prog_pan_globals_compile_decs_ind_def = translator_ind "from_pancake64Prog_pan_globals_compile_decs_ind"\n  [`:64`] pan_globals_compile_decs_ind;;',
  ('from_pancake64Prog', 'panptreeconversion_conv_arglist_ind'): 'let from_pancake64Prog_panptreeconversion_conv_arglist_ind_def = translator_ind "from_pancake64Prog_panptreeconversion_conv_arglist_ind"\n  [`:64`] conv_Exp_ind;;',
  ('from_pancake64Prog', 'conv_Prog_ind'): 'let from_pancake64Prog_panptreeconversion_conv_prog_ind_def = translator_ind "from_pancake64Prog_panptreeconversion_conv_prog_ind"\n  [`:64`] conv_Prog_ind;;',
  ('from_pancake64Prog', 'panptreeconversion_conv_topdeclist_ind'): 'let from_pancake64Prog_panptreeconversion_conv_topdeclist_ind_def = translator_ind "from_pancake64Prog_panptreeconversion_conv_topdeclist_ind"\n  [`:64`] conv_TopDecList_ind;;',
  ('from_pancake64Prog', 'panptreeconversion_localise_prog_ind'): 'let from_pancake64Prog_panptreeconversion_localise_prog_ind_def = translator_ind "from_pancake64Prog_panptreeconversion_localise_prog_ind"\n  [`:64`] localise_prog_ind;;',
  ('decodeProg', "bvi_exp_dec'_ind"):
    'cake_declare "bvi_exp_dec\'_ind" `:bool`;;',
  ('decodeProg', "closlang_exp_dec'_ind"):
    'cake_declare "closlang_exp_dec\'_ind" `:bool`;;',
  ('fsFFI', 'fs_ffi_part_def'): """
let fsFFI_decode_encode = new_specification ["fsFFI_decode"]
  fsFFI_encode_decode_exists;;
""",
  ('clFFI', 'cl_ffi_part_def'): """
let clFFI_decode_encode = new_specification ["clFFI_decode"]
  encode_decode_exists;;
""",
  ('setModel', 'V_mem_def'): """
let is_V_def = new_specification ["is_V"] l_model_exists;;

let v_tyax = prove
 (`?x:'a+num. is_V x`,
  MP_TAC is_V_def THEN REWRITE_TAC[is_set_theory_pred_def] THEN
  DISCH_THEN(CHOOSE_THEN(ACCEPT_TAC o CONJUNCT1)));;

let v_bij = new_type_definition "V" ("mk_V","dest_V") v_tyax;;

let v_mem_rep_def = new_specification ["V_mem_rep"] is_V_def;;
""",
  ('setModel', 'is_model_V'): """
let v_choice_def = new_specification ["V_choice"] v_choice_exists;;

let v_indset_def = new_specification ["V_indset"] (prove
 (`?i:'a V. (?x:'a V. is_infinite V_mem x) ==> is_infinite V_mem i`,
  MESON_TAC[]));;
""",
  ('rat', 'div_gcd_def'): """
(* the numerator and the denominator of a rational, which HOL4 makes
   with a new_specification of this theorem *)
let RATND_THM = new_specification ["RATN"; "RATD"] (prove
 (`?(n:rat->int) (d:rat->num). !r.
     r = rat_div (rat_of_int (n r)) (rat_of_num (d r)) /\\ 0 < d r /\\
     (n r = &0 ==> d r = 1) /\\
     (!n' d'. r = rat_div (rat_of_int n') (rat_of_num d') /\\ 0 < d'
              ==> abs (n r) <= abs n')`,
  CHEAT_TAC));;
""",
  ('TextIOProg', 'instreambuffered_con_stamp_def'): r"""
cake_declare "instreambuffered_type_num" `:num`;;
""",
  ('HashtableProg', 'hashtable_con_stamp_def'): r"""
cake_declare "hashtable_type_num" `:num`;;
""",  # HOL4 builds the encoder and the decoder of each of these
  # six types with ML (enc_dec_for, backend_enc_decScript.sml:71)
  # and writes the Definition as ^e, so the port has the
  # constants and not their value -- declared, as the six
  # encoders of the targets are (PENDING.md).  The types are
  # the ones the ML gives them: <ty>_enc' takes the type to a
  # num_tree and <ty>_dec' brings it back
  ('backend_enc_dec', "backend_common_tra_enc'_def"):
    'cake_declare "backend_common_tra_enc\'" `:tra->num_tree`;;',
  ('backend_enc_dec', "backend_common_tra_dec'_def"):
    'cake_declare "backend_common_tra_dec\'" `:num_tree->tra`;;',
  ('backend_enc_dec', "closLang_const_enc'_def"):
    'cake_declare "closLang_const_enc\'" `:const->num_tree`;;',
  ('backend_enc_dec', "closLang_const_dec'_def"):
    'cake_declare "closLang_const_dec\'" `:num_tree->const`;;',
  ('backend_enc_dec', "closLang_exp_enc'_def"):
    'cake_declare "closLang_exp_enc\'" `:clos_exp->num_tree`;;',
  ('backend_enc_dec', "closLang_exp_dec'_def"):
    'cake_declare "closLang_exp_dec\'" `:num_tree->clos_exp`;;',
  ('backend_enc_dec', "bvl_exp_enc'_def"):
    'cake_declare "bvl_exp_enc\'" `:bvl_exp->num_tree`;;',
  ('backend_enc_dec', "bvl_exp_dec'_def"):
    'cake_declare "bvl_exp_dec\'" `:num_tree->bvl_exp`;;',
  ('backend_enc_dec', "bvi_exp_enc'_def"):
    'cake_declare "bvi_exp_enc\'" `:bvi_exp->num_tree`;;',
  ('backend_enc_dec', "bvi_exp_dec'_def"):
    'cake_declare "bvi_exp_dec\'" `:num_tree->bvi_exp`;;',
  ('backend_enc_dec', "clos_known_val_approx_enc'_def"):
    'cake_declare "clos_known_val_approx_enc\'" `:val_approx->num_tree`;;',
  ('backend_enc_dec', "clos_known_val_approx_dec'_def"):
    'cake_declare "clos_known_val_approx_dec\'" `:num_tree->val_approx`;;',

  ('data_to_word_memoryProof', 'v_same_type_def'): r"""

(* the port's own: the admissibility of a recursive call under a
   LIST_REL, which the library layer has the proformas of a MAP, of
   an ALL and of an EX of but not this one.  Two functions that
   agree on the members of the two lists give the same LIST_REL, so
   a call under it is admissible, and with the proforma registered
   define_wf makes the definition below with the measure that the
   source gives.  (The other proformas stand in ml/lib/fastdef.ml;
   this one stands here because the library layer is changed in
   batches, when a file is finished.) *)

let ALL2_EQ_MEM = prove
 (`!l1 l2 (f:A->B->bool) g.
     (!x y. MEM x l1 /\ MEM y l2 ==> (f x y <=> g x y))
     ==> (ALL2 f l1 l2 <=> ALL2 g l1 l2)`,
  (LIST_INDUCT_TAC THEN GEN_TAC THEN
   STRUCT_CASES_TAC (ISPEC `l2:(B)list` list_CASES) THEN
   REWRITE_TAC[ALL2_DEF; MEM; NOT_CONS_NIL; HD; TL] THEN
   REPEAT GEN_TAC THEN DISCH_TAC THEN
   BINOP_TAC THENL
    [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN
     REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[]]));;

let ADMISSIBLE_ALL2 = prove
 (`!(<<) p s (h:(A->B)->P->C->D->bool) l1 l2.
     admissible(<<) p s l1 /\ admissible(<<) p s l2 /\
     admissible (<<)
       (\f ((y,z),x). p f x /\ MEM y (l1 f x) /\ MEM z (l2 f x))
       (\((y,z),x). s x) (\f ((y,z),x). h f x y z)
     ==> admissible (<<) p s
           (\f:A->B x:P. ALL2 (h f x) (l1 f x) (l2 f x))`,
  (REWRITE_TAC[admissible; FORALL_PAIR_THM] THEN
   REPEAT STRIP_TAC THEN
   MATCH_MP_TAC(MESON[]
     `x = y /\ u = v /\ (ALL2 ff x u <=> ALL2 gg x u)
      ==> (ALL2 (ff:C->D->bool) x u <=> ALL2 gg y v)`) THEN
   REPEAT CONJ_TAC THENL
    [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
   MATCH_MP_TAC ALL2_EQ_MEM THEN
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
   ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_MESON_TAC[]));;

let _ = admissible_extra :=
  ("ALL2",ADMISSIBLE_ALL2) :: (!admissible_extra);;
""",
  ('data_to_word_memoryProof', 'word_eq_def'): r'''

(* what the termination of the loop below goes by: the limit and
   the clock that a step gives back are no greater than the ones it
   was given, which is the fact that HOL4's Termination uses
   (imp_res_tac fix_clock_IMP).  The semantics files put theirs
   among cake_term_facts in the same way, and that is where
   TERM_TAC reads it from *)
let _ = cake_term_facts :=
  data_to_word_memoryProof_fix_clock_IMP :: (!cake_term_facts);;

(* and the budget of the attempt: eight seconds is what a
   definition that the machinery can do takes, and this one takes
   four of them in a warm session and more in a cold one, so the
   cheat would be taken for want of time alone *)
let _ = cake_cheat_budget := 120;;
''',
  ('data_to_word_memoryProof', 'word_xor_bytes_def'): r"""

(* the port's own: the step of the loop over the words of two byte
   arrays takes the counter down by two, and the guard of the step
   says that the counter is not below two and that the word of the
   machine is of thirty-two bits or of sixty-four, so two is below
   the word size and the value of the counter goes down.  It stands
   here, and not with VAL_WORD_SUB_1_LT and VAL_WORD_SUB_4_LT in
   ml/lib/lemmas.ml, because good_dimindex is of the port's own
   sources; cake_term_lemmas is what the termination proof of the
   definition below reads it from *)
let VAL_WORD_SUB_2_LT = prove
 (`!(n:(N)word). ~(n <+ word 2 \/ ~good_dimindex (:N))
     ==> val (word_sub n (word 2)) < val n`,
  (let hd_is n t =
     (try fst(dest_const(fst(strip_comb t))) = n
      with Failure _ -> false) in
   GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
   MATCH_MP_TAC VAL_WORD_SUB_LT THEN
   ASM_REWRITE_TAC[] THEN
   FIRST_ASSUM (fun gd ->
     if not (hd_is "good_dimindex" (concl gd)) then NO_TAC else
     MP_TAC (REWRITE_RULE[good_dimindex_def] gd)) THEN
   REWRITE_TAC[dimword] THEN
   DISCH_THEN (DISJ_CASES_THEN SUBST1_TAC) THEN
   CONV_TAC NUM_REDUCE_CONV));;

let _ = cake_term_lemmas :=
  VAL_WORD_SUB_2_LT :: (!cake_term_lemmas);;
""",
  # the two facts about the size of a list that the termination of
  # bvi_let's compile needs: its Let clause recurses on the list
  # without its last expression and on that last expression, and
  # ml/lib/define.ml invites a ported file to add the lemmas that
  # its own definitions ask for.  They are taken back after
  # compile_sing, which is the other definition that needs them
  # (overrides.EXTRA_AFTER).
  ('bvi_let', 'compile_def'): r"""
(* the size facts that the termination of the two definitions of
   this file needs, which ml/lib/define.ml takes from here, and the
   budget that their recursion asks for: eight seconds is what a
   definition of the port is given before it is assumed instead,
   and these two take about twenty each *)

let bvi_let_term_facts = !cake_term_facts;;
let bvi_let_budget = !cake_cheat_budget;;
cake_term_facts := list_size_BUTLAST :: list_size_LAST ::
                   (!cake_term_facts);;
cake_cheat_budget := 300;;
""",
  # the step functions of the tail recursions of the unification
  # algorithm: HOL4 builds the body of each with the ML code of the
  # source (tcallify_th, which turns the equation of a function
  # into the step function of a TAILREC), so the port declares the
  # constant with the type that the TAILREC below uses it at and
  # says nothing about its value (see PENDING.md)
  ('unify', 'cvwalk_code_def'): r"""
cake_declare "cvwalk_code" `:infer_t spt -> num -> num + infer_t`;;
""",
  ('unify', 'kcocwl_code_def'): r"""
cake_declare "kcocwl_code"
  `:infer_t spt -> num -> kcockont -> kcockont + bool`;;
""",
  ('unify', 'kcwalkstarwl_code_def'): r"""
cake_declare "kcwalkstarwl_code"
  `:infer_t spt -> bool#infer_t list#kclkont list ->
    (bool#infer_t list#kclkont list) + infer_t list`;;
""",
  ('unify', 'cunify_code_def'): r"""
cake_declare "cunify_code"
  `:(infer_t spt)#kcunifkont ->
    ((infer_t spt)#kcunifkont) + (infer_t spt)option`;;
""",
  # the asm configuration of a target: the one field of it that
  # is not data is the encoder, which needs a machine model of
  # HOL4 (x64_step and the five others), and those are not part
  # of the CakeML sources, so these encoder theories are outside
  # the port (tools/excluded.txt).  The port declares the five
  # constants with the type that the command line of the
  # compiler uses them at and says nothing about their value.
  # (The configuration of the backend, `<target>_backend_config`,
  # is data, and is a definition of the port, in the file of the
  # target that HOL4 has it in.)
  ('compiler', 'parse_target_64_def'): r'''
(* HOL4 x64_targetScript.sml:226-248, arm8_targetScript.sml:298-341,
   mips_targetScript.sml:118-337, riscv_targetScript.sml:88-303 and
   arm7_targetScript.sml:263-293: the asm configuration of the
   targets but for ag32, which has a file of its own.  Every field
   of one of them is data, except the encoder -- and the valid_imm of arm8 and
   of arm7, which needs the model as well (arm8's is data but for
   the EncodeBitMask of it, arm7's is IS_SOME o EncodeARMImmediate).
   Those get an implicit definition, which says nothing about their
   value; the configurations themselves are definitions of the port.
   The fields of an asm_config, in the order in which the port
   declares them (compiler/encoders/asm/asm.ml), are ISA, encode,
   big_endian, code_alignment, link_reg, avoid_regs, reg_count,
   fp_reg_count, two_reg_arith, valid_imm, addr_offset, hw_offset,
   byte_offset, jump_offset, cjump_offset and loc_offset; the
   comments below name the ones of every line.  Where the source
   antiquotes a word that its ML computes, the port writes the
   expression that the ML evaluates, as it does everywhere else *)

cake_declare "x64_enc" `:(64)asm->word8 list`;;
cake_declare "arm8_enc" `:(64)asm->word8 list`;;
cake_declare "mips_enc" `:(64)asm->word8 list`;;
cake_declare "riscv_enc" `:(64)asm->word8 list`;;
cake_declare "arm7_enc" `:(32)asm->word8 list`;;
cake_declare "arm8_valid_immediate" `:binop+cmp->(64)word->bool`;;
cake_declare "arm7_valid_immediate" `:(32)word->bool`;;

let x64_config_def = new_definition
  `x64_config =
     mk_asm_config
       // ISA encode big_endian code_alignment link_reg avoid_regs
       x86_64 x64_enc F 0 NONE [4; 5]
       // reg_count fp_reg_count two_reg_arith
       16 8 T
       // valid_imm
       (\b i. sw2sw (INT_MINw:(32)word) <= i /\
              i <= sw2sw (INT_MAXw:(32)word))
       // addr_offset hw_offset byte_offset
       (sw2sw (INT_MINw:(32)word),sw2sw (INT_MAXw:(32)word))
       (sw2sw (INT_MINw:(32)word),sw2sw (INT_MAXw:(32)word))
       (sw2sw (INT_MINw:(32)word),sw2sw (INT_MAXw:(32)word))
       // jump_offset cjump_offset loc_offset
       (sw2sw (INT_MINw:(32)word) + n2w 13,
        sw2sw (INT_MAXw:(32)word) + n2w 5)
       (sw2sw (INT_MINw:(32)word) + n2w 13,
        sw2sw (INT_MAXw:(32)word) + n2w 5)
       (sw2sw (INT_MINw:(32)word) + n2w 7,
        sw2sw (INT_MAXw:(32)word) + n2w 7)`;;

let arm8_config_def = new_definition
  `arm8_config =
     mk_asm_config
       // ISA encode big_endian code_alignment link_reg
       ARMv8 arm8_enc F 2 (SOME 30)
       // avoid_regs: register x18 is reserved on some platforms,
       // e.g., Apple platforms
       [18; 26; 31]
       // reg_count fp_reg_count two_reg_arith valid_imm
       32 0 F arm8_valid_immediate
       // addr_offset hw_offset, each (-off_max12 + off_min9,
       // off_max12 + off_max9)
       (--(w2w (UINT_MAXw:(12)word)) + sw2sw (INT_MINw:(9)word),
        w2w (UINT_MAXw:(12)word) + sw2sw (INT_MAXw:(9)word))
       (--(w2w (UINT_MAXw:(12)word)) + sw2sw (INT_MINw:(9)word),
        w2w (UINT_MAXw:(12)word) + sw2sw (INT_MAXw:(9)word))
       // byte_offset
       (sw2sw (INT_MINw:(9)word),w2w (UINT_MAXw:(12)word))
       // jump_offset cjump_offset loc_offset
       (sw2sw (INT_MINw:(28)word),sw2sw (INT_MAXw:(28)word))
       (sw2sw (INT_MINw:(21)word) + n2w 4,
        sw2sw (INT_MAXw:(21)word) + n2w 4)
       (sw2sw (INT_MINw:(32)word),sw2sw (INT_MAXw:(32)word))`;;

let mips_config_def = new_definition
  `mips_config =
     mk_asm_config
       // ISA encode big_endian code_alignment link_reg avoid_regs
       MIPS mips_enc T 2 (SOME 31) [0; 1; 25; 26; 27; 28; 29; 30]
       // reg_count fp_reg_count two_reg_arith
       32
       // 32
       0 F
       // valid_imm
       (\b i. if b IN {INL asm_And,INL asm_Or,INL asm_Xor,
                       INR asm_Test,INR asm_NotTest}
              then n2w 0 <= i /\ i <= w2w (UINT_MAXw:(16)word)
              else (if b = INL asm_Sub then sw2sw (INT_MINw:(16)word) < i
                    else sw2sw (INT_MINw:(16)word) <= i) /\
                   i <= sw2sw (INT_MAXw:(16)word))
       // addr_offset hw_offset byte_offset
       (sw2sw (INT_MINw:(16)word),sw2sw (INT_MAXw:(16)word))
       (sw2sw (INT_MINw:(16)word),sw2sw (INT_MAXw:(16)word))
       (sw2sw (INT_MINw:(16)word),sw2sw (INT_MAXw:(16)word))
       // jump_offset cjump_offset loc_offset
       (sw2sw (INT_MINw:(32)word) + n2w 12,
        sw2sw (INT_MAXw:(32)word) + n2w 8)
       (sw2sw (INT_MINw:(18)word) + n2w 8,
        sw2sw (INT_MAXw:(18)word) + n2w 4)
       (sw2sw (INT_MINw:(32)word) + n2w 12,
        sw2sw (INT_MAXw:(32)word) + n2w 8)`;;

let riscv_config_def = new_definition
  `riscv_config =
     mk_asm_config
       // ISA encode big_endian code_alignment link_reg
       RISC_V riscv_enc F 2 (SOME 1)
       // avoid_regs: calling conventions:
       // https://riscv.org/specifications/, p109
       // 0 - hardwired zero
       // 2 - stack pointer
       // 3 - global pointer
       // 4 - thread pointer
       // 31 - used by encoder above
       [0; 2; 3; 4; 31]
       // reg_count fp_reg_count two_reg_arith
       32 0 F
       // valid_imm
       (\b i. (if b = INL asm_Sub then sw2sw (INT_MINw:(12)word) < i
               else sw2sw (INT_MINw:(12)word) <= i) /\
              i <= sw2sw (INT_MAXw:(12)word))
       // addr_offset hw_offset byte_offset
       (sw2sw (INT_MINw:(12)word),sw2sw (INT_MAXw:(12)word))
       (sw2sw (INT_MINw:(12)word),sw2sw (INT_MAXw:(12)word))
       (sw2sw (INT_MINw:(12)word),sw2sw (INT_MAXw:(12)word))
       // jump_offset cjump_offset loc_offset
       (sw2sw (INT_MINw:(32)word),n2w 2147481599)
       (sw2sw (INT_MINw:(21)word) + n2w 8,
        sw2sw (INT_MAXw:(21)word) + n2w 4)
       (sw2sw (INT_MINw:(32)word),n2w 2147481599)`;;

let arm7_config_def = new_definition
  `arm7_config =
     mk_asm_config
       // ISA encode big_endian code_alignment link_reg avoid_regs
       ARMv7 arm7_enc F 2 (SOME 14) [13; 15]
       // reg_count fp_reg_count two_reg_arith
       16 32 F
       // valid_imm
       (\c i. arm7_valid_immediate i)
       // addr_offset
       (--(w2w (UINT_MAXw:(12)word)),w2w (UINT_MAXw:(12)word))
       // hw_offset
       (--(w2w (UINT_MAXw:(8)word)),w2w (UINT_MAXw:(8)word))
       // byte_offset
       (--(w2w (UINT_MAXw:(12)word)),w2w (UINT_MAXw:(12)word))
       // jump_offset cjump_offset loc_offset
       (sw2sw (INT_MINw:(26)word) + n2w 8,
        sw2sw (INT_MAXw:(26)word) + n2w 8)
       (sw2sw (INT_MINw:(26)word) + n2w 12,
        sw2sw (INT_MAXw:(26)word) + n2w 12)
       (INT_MINw,INT_MAXw)`;;
''',
  # the termination of every evaluate: HOL4 proves it with
  ('wordSem', 'evaluate_def'): r'''
let wordSem_fix_clock_IMP =
  try prove
   (`!s x res s1. wordSem_fix_clock s x = (res,s1)
                  ==> wordSem_state_clock s1 <=
                      wordSem_state_clock s /\
                      wordSem_state_termdep s1 =
                      wordSem_state_termdep s`,
    REWRITE_TAC[FORALL_PAIR_THM; wordSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "wordSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "wordSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nwordSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl wordSem_fix_clock_IMP <> `T` then
  cake_term_facts := wordSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  ('flatSem', 'evaluate_def'): r'''
let flatSem_fix_clock_IMP =
  try prove
   (`!s x s1 res. flatSem_fix_clock s x = (s1,res)
                  ==> flatSem_state_clock s1 <= flatSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; flatSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "flatSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "flatSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nflatSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl flatSem_fix_clock_IMP <> `T` then
  cake_term_facts := flatSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  # imp_res_tac fix_clock_IMP
  ('bvlSem', 'evaluate_def'): r'''
let bvlSem_fix_clock_IMP =
  try prove
   (`!s x res s1. bvlSem_fix_clock s x = (res,s1)
                  ==> bvlSem_state_clock s1 <= bvlSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; bvlSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "bvlSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "bvlSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nbvlSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl bvlSem_fix_clock_IMP <> `T` then
  cake_term_facts := bvlSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  ('bviSem', 'evaluate_def'): r'''
let bviSem_fix_clock_IMP =
  try prove
   (`!s x res s1. bviSem_fix_clock s x = (res,s1)
                  ==> bviSem_state_clock s1 <= bviSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; bviSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "bviSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "bviSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nbviSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl bviSem_fix_clock_IMP <> `T` then
  cake_term_facts := bviSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  ('dataSem', 'evaluate_def'): r'''
let dataSem_fix_clock_IMP =
  try prove
   (`!s x res s1. dataSem_fix_clock s x = (res,s1)
                  ==> dataSem_state_clock s1 <= dataSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; dataSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "dataSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "dataSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\ndataSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl dataSem_fix_clock_IMP <> `T` then
  cake_term_facts := dataSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  ('closSem', 'evaluate_def'): r'''
let closSem_fix_clock_IMP =
  try prove
   (`!s x res s1. closSem_fix_clock s x = (res,s1)
                  ==> closSem_state_clock s1 <= closSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; closSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "closSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "closSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nclosSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl closSem_fix_clock_IMP <> `T` then
  cake_term_facts := closSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  ('stackSem', 'evaluate_def'): r'''
let stackSem_fix_clock_IMP =
  try prove
   (`!s x res s1. stackSem_fix_clock s x = (res,s1)
                  ==> stackSem_state_clock s1 <= stackSem_state_clock s`,
    REWRITE_TAC[FORALL_PAIR_THM; stackSem_fix_clock_def] THEN
    REWRITE_TAC(PAIR_EQ :: record_thms "stackSem_state") THEN
    REPEAT STRIP_TAC THEN SUBST_VAR_TAC THEN
    REWRITE_TAC(record_thms "stackSem_state") THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC)
  with Failure e ->
    (print_string ("\nstackSem_fix_clock_IMP: " ^ e ^ "\n"); TRUTH);;

(* a fallback TRUTH says nothing, and a fact that says nothing
   is of no use *)
if concl stackSem_fix_clock_IMP <> `T` then
  cake_term_facts := stackSem_fix_clock_IMP :: (!cake_term_facts);;
''',
  # the fact that HOL4's Termination of term_ok_int and
  # term_ok_any uses with imp_res_tac: the two arguments that
  # get_bin_args gives are smaller than the expression it took
  # them from
  ('bvi_tailrec', 'term_ok_int_def'): r'''
let _ = size_thms "bvi_exp";;

let exp_size_get_bin_args_term = prove
 (`!x x1 x2. get_bin_args x = SOME (x1,x2)
             ==> bvi_exp_size x1 + bvi_exp_size x2 < bvi_exp_size x`,
  GEN_TAC THEN
  STRUCT_CASES_TAC
    (ISPEC `x:bvi_exp` (CONJUNCT1 (cases "bvi_exp"))) THEN
  REWRITE_TAC[get_bin_args_def; distinctness "option"] THEN
  STRUCT_CASES_TAC (ISPEC `a1:bvi_exp list` list_CASES) THEN
  REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC (ISPEC `t:bvi_exp list` list_CASES) THEN
  REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC (ISPEC `t':bvi_exp list` list_CASES) THEN
  REWRITE_TAC[distinctness "option"; injectivity "option";
              PAIR_EQ] THEN
  REWRITE_TAC(all_size_thms()) THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

cake_term_facts := exp_size_get_bin_args_term ::
  (!cake_term_facts);;
''',
}

# a definition of the port that goes after the one of the source
# that it belongs behind
EXTRA_AFTER = {
  ('data_to_word_memoryProof', 'word_eq_def'): r'''

(* the budget of the attempt, as it was *)
let _ = cake_cheat_budget := 8;;
''',
  # HOL4's basicSizeTheory has a num_size of its own (the size
  # function of a numeral, which ml/lib/hol4.ml has), and
  # data_space's definition shadows it in every theory that has
  # data_spaceTheory as an ancestor, so the num_size of a later
  # statement is this one.  The port knows of only one num_size
  # (ml/lib/hol4.ml is hand written and no source of the port
  # declares it), so the overload is said here.
  ('data_space', 'num_size_def'): r"""
(* HOL4's basicSizeTheory has a num_size of its own (the size
   function of a numeral, which ml/lib/hol4.ml has), and this
   definition shadows it in every theory that has data_spaceTheory
   as an ancestor -- so the num_size of a later statement is this
   one.  Without the overload the port would read those statements
   as the size function, and two of
   compiler/backend/proofs/data_to_word_memoryProof.ml would say
   something false (see ISSUES.md). *)
hol4_overload "num_size" "data_space_num_size";;
""",
  # the size facts and the budget of bvi_let's two definitions are
  # taken back, so that the files after it see what they had
  ('bvi_let', 'compile_sing_def'): r"""
cake_term_facts := bvi_let_term_facts;;
cake_cheat_budget := bvi_let_budget;;
""",
  # HOL4's Datatype defines the case constant of every type it
  # makes (foo_CASE v f1 ... fn), which the statements of the
  # sources use; the port's define_datatype does not, so the four
  # types whose case constant a statement needs have it here.  The
  # ones of the types that HOL Light has are in ml/lib/hol4.ml
  # (list_CASE, option_CASE, sum_CASE, pair_CASE).
  ('term', 'pair_count_def'): r"""
(* HOL4 termScript.sml: the case constant that its Datatype makes *)

let term_CASE = new_recursive_definition term_RECURSION
  `(term_CASE (term_Var n) vf pf cf = vf n) /\
   (term_CASE (term_Pair t1 t2) vf pf cf = pf t1 t2) /\
   (term_CASE (term_Const c) vf pf cf = cf c)`;;
""",
  ('infer_t', 'id_to_string_def'): r"""
(* HOL4 infer_tScript.sml: the case constant that its Datatype
   makes *)

let infer_t_CASE = new_recursive_definition infer_t_RECURSION
  `(infer_t_CASE (Infer_Tvar_db n) dbf appf uvf = dbf n) /\
   (infer_t_CASE (Infer_Tapp its n) dbf appf uvf = appf its n) /\
   (infer_t_CASE (Infer_Tuvar n) dbf appf uvf = uvf n)`;;
""",
  ('reg_alloc', 'st_ex_FOREACH_def'): r"""
(* HOL4 reg_allocScript.sml: the case constant that its Datatype
   makes for the tag of a register *)

let reg_alloc_tag_CASE =
  new_recursive_definition reg_alloc_tag_RECURSION
  `(reg_alloc_tag_CASE (Fixed n) ff af sf = ff n) /\
   (reg_alloc_tag_CASE Atemp ff af sf = af) /\
   (reg_alloc_tag_CASE Stemp ff af sf = sf)`;;
""",
  ('unify', 'apply_kclkont_def'): r"""
(* HOL4 unifyScript.sml: the case constant that its Datatype makes
   for the continuation of the walk *)

let kclkont_CASE = new_recursive_definition kclkont_RECURSION
  `(kclkont_CASE (DBk n) dbf appf uvf consf = dbf n) /\
   (kclkont_CASE (APPk its n) dbf appf uvf consf = appf its n) /\
   (kclkont_CASE (UVk n) dbf appf uvf consf = uvf n) /\
   (kclkont_CASE (CONSk its n) dbf appf uvf consf = consf its n)`;;
""",
  # HOL4 has w2s and word_to_hex_string in its words theory, which
  # the port cannot: the hand written words layer of the port is
  # loaded before this theory and the two need its n2s.  The
  # statement of presLang$num_to_hex_eq is about this
  # word_to_hex_string, which was a free variable of it before
  ('ASCIInumbers', 'num_to_hex_string_def'): r'''
(* HOL4 wordsScript.sml:76,114: the definitions of w2s and of
   word_to_hex_string, which the port has here because they need
   the n2s of this theory, while the words layer of the port is
   loaded before it *)

let w2s_def = new_definition
  `w2s b f (w:'a word) = n2s b f (w2n w)`;;

let word_to_hex_string_def = new_definition
  `word_to_hex_string = w2s 16 HEX`;;
''',
  # HOL4 makes unify with new_specification, out of a theorem
  # that says that the tail recursive tunify satisfies the
  # equation for a wellfounded substitution.  The port cannot
  # prove that yet, so it takes the graph of the equation
  # (without the hypothesis, which only says that the recursion
  # stops) and defines the constant as a value of it; HOL4's
  # equation is then a theorem of the second pass.
  ('unifDef', 'ext_s_check_def'): r'''
let UNIFYR_RULES,UNIFYR_INDUCT,UNIFYR_CASES =
  new_inductive_definition
  `(!s t1 t2 v1 v2.
      walk s t1 = term_Var v1 /\ walk s t2 = term_Var v2
      ==> UNIFYR s t1 t2
            (SOME (if v1 = v2 then s
                   else s |+ (v1,term_Var v2)))) /\
   (!s t1 t2 v1.
      walk s t1 = term_Var v1 /\
      (!v2. ~(walk s t2 = term_Var v2))
      ==> UNIFYR s t1 t2 (ext_s_check s v1 (walk s t2))) /\
   (!s t1 t2 v2.
      (!v1. ~(walk s t1 = term_Var v1)) /\
      walk s t2 = term_Var v2
      ==> UNIFYR s t1 t2 (ext_s_check s v2 (walk s t1))) /\
   (!s t1 t2 t1a t1d t2a t2d sx r.
      walk s t1 = term_Pair t1a t1d /\
      walk s t2 = term_Pair t2a t2d /\
      UNIFYR s t1a t2a (SOME sx) /\ UNIFYR sx t1d t2d r
      ==> UNIFYR s t1 t2 r) /\
   (!s t1 t2 t1a t1d t2a t2d.
      walk s t1 = term_Pair t1a t1d /\
      walk s t2 = term_Pair t2a t2d /\
      UNIFYR s t1a t2a NONE
      ==> UNIFYR s t1 t2 NONE) /\
   (!s t1 t2 c1 c2.
      walk s t1 = term_Const c1 /\ walk s t2 = term_Const c2
      ==> UNIFYR s t1 t2 (if c1 = c2 then SOME s else NONE)) /\
   (!s t1 t2 t1a t1d c2.
      walk s t1 = term_Pair t1a t1d /\ walk s t2 = term_Const c2
      ==> UNIFYR s t1 t2 NONE) /\
   (!s t1 t2 c1 t2a t2d.
      walk s t1 = term_Const c1 /\ walk s t2 = term_Pair t2a t2d
      ==> UNIFYR s t1 t2 NONE)`;;

let unify_def = new_definition
  `unify s t1 t2 = @r. UNIFYR s t1 t2 r`;;
''',
}

EXTRA_HEAD = {
  # HOL4 builds a rational as a quotient of fracTheory's fractions,
  # and so does the port, which has of both theories what CakeML uses
  'rat': r"""
(* HOL4's fractions (fracScript.sml): an integer and a positive one *)
let frac_tybij = new_type_definition "frac" ("abs_frac","rep_frac") (prove
 (`?f:int#int. &0 < SND f`,
  EXISTS_TAC `(&0:int,&1:int)` THEN REWRITE_TAC[SND] THEN INT_ARITH_TAC));;

let frac_nmr_def = new_definition
  `frac_nmr f = FST (rep_frac f)`;;
let frac_dnm_def = new_definition
  `frac_dnm f = SND (rep_frac f)`;;
let frac_sgn_def = new_definition
  `frac_sgn f1 = int_sgn (frac_nmr f1)`;;
let frac_ainv_def = new_definition
  `frac_ainv f1 = abs_frac (--(frac_nmr f1),frac_dnm f1)`;;
let frac_minv_def = new_definition
  `frac_minv f1 = abs_frac (frac_sgn f1 * frac_dnm f1,abs (frac_nmr f1))`;;
let frac_add_def = new_definition
  `frac_add f1 f2 =
     abs_frac (frac_nmr f1 * frac_dnm f2 + frac_nmr f2 * frac_dnm f1,
               frac_dnm f1 * frac_dnm f2)`;;
let frac_sub_def = new_definition
  `frac_sub f1 f2 = frac_add f1 (frac_ainv f2)`;;
let frac_mul_def = new_definition
  `frac_mul f1 f2 = abs_frac (frac_nmr f1 * frac_nmr f2,
                              frac_dnm f1 * frac_dnm f2)`;;
let frac_div_def = new_definition
  `frac_div f1 f2 = frac_mul f1 (frac_minv f2)`;;

(* the rationals are the classes of the fractions that are equal *)
let rat_equiv_def = new_definition
  `rat_equiv f1 f2 <=>
     frac_nmr f1 * frac_dnm f2 = frac_nmr f2 * frac_dnm f1`;;
let rat_tybij = define_quotient_type "rat" ("rat_of_class","class_of_rat")
  `rat_equiv`;;
let abs_rat_def = new_definition
  `abs_rat f = rat_of_class (rat_equiv f)`;;
let rep_rat_def = new_definition
  `rep_rat r = @f. class_of_rat r f`;;

let rat_sgn_def = new_definition
  `rat_sgn r = frac_sgn (rep_rat r)`;;
let rat_ainv_def = new_definition
  `rat_ainv r1 = abs_rat (frac_ainv (rep_rat r1))`;;
let rat_add_def = new_definition
  `rat_add r1 r2 = abs_rat (frac_add (rep_rat r1) (rep_rat r2))`;;
let rat_sub_def = new_definition
  `rat_sub r1 r2 = abs_rat (frac_sub (rep_rat r1) (rep_rat r2))`;;
let rat_mul_def = new_definition
  `rat_mul r1 r2 = abs_rat (frac_mul (rep_rat r1) (rep_rat r2))`;;
let rat_div_def = new_definition
  `rat_div r1 r2 = abs_rat (frac_div (rep_rat r1) (rep_rat r2))`;;
let rat_les_def = new_definition
  `rat_les r1 r2 <=> rat_sgn (rat_sub r2 r1) = &1`;;
let rat_leq_def = new_definition
  `rat_leq r1 r2 <=> rat_les r1 r2 \/ r1 = r2`;;

(* (HOL4 adds 1 to the one before it, n times) *)
let rat_of_num_def = new_definition
  `rat_of_num n = abs_rat (abs_frac (&n,&1))`;;

(* the operations go at the back of the resolution order, so that
   the + of two numbers is still the one of numbers *)
let _ = do_list (fun (t,c) -> hol4_overload_last t c)
  ["+","rat_add"; "-","rat_sub"; "*","rat_mul"; "/","rat_div";
   "--","rat_ainv"; "<","rat_les"; "<=","rat_leq"];;
""",


  # the routines of the bignum library are defined from their step
  # function by ML code of HOL4 (mc_tailrecLib), which the port
  # has in OCaml
  'mc_multiword': r'''
needs "lib/mc_tailrec.ml";;
''',
  # HOL4 makes vwalk, walkstar and oc with a schema
  # (xDefineSchema, under the hypothesis wfs s that the
  # substitution is wellfounded), which HOL Light has no
  # counterpart for: the port takes the graph of the equation as
  # an inductive relation and defines the constant as a value of
  # it (HOL4's equation is then a theorem of the second pass).
  'walk': r'''
let VWALKR_RULES,VWALKR_INDUCT,VWALKR_CASES =
  new_inductive_definition
  `(!s v. FLOOKUP s v = NONE ==> VWALKR s v (term_Var v)) /\
   (!s v t. FLOOKUP s v = SOME t /\ (!u. ~(t = term_Var u))
      ==> VWALKR s v t) /\
   (!s v u r. FLOOKUP s v = SOME (term_Var u) /\ VWALKR s u r
      ==> VWALKR s v r)`;;

let vwalk_def = new_definition
  `vwalk s v = @r. VWALKR s v r`;;
''',
  'walkstar': r'''
let WALKSTARR_RULES,WALKSTARR_INDUCT,WALKSTARR_CASES =
  new_inductive_definition
  `(!s t t1 t2 r1 r2.
      walk s t = term_Pair t1 t2 /\ WALKSTARR s t1 r1 /\
      WALKSTARR s t2 r2
      ==> WALKSTARR s t (term_Pair r1 r2)) /\
   (!s t. (!t1 t2. ~(walk s t = term_Pair t1 t2))
      ==> WALKSTARR s t (walk s t))`;;

let walkstar = new_definition
  `walkstar s t = @r. WALKSTARR s t r`;;

(* the equations that HOL4 reads off its schema, under the
   hypothesis that the substitution is wellfounded: walkstar_def
   is its Theorem of that name and walkstar_thm the three clauses
   of it *)

let walkstar_def = prove
 (`wfs s ==> !t. walkstar s t =
     match walk s t with
       term_Var v4 -> term_Var v4
     | term_Pair t1 t2 -> term_Pair (walkstar s t1) (walkstar s t2)
     | term_Const v7 -> term_Const v7`,
  CHEAT_TAC);;

let walkstar_thm = prove
 (`wfs s ==>
   (walkstar s (term_Var v) =
      match vwalk s v with
        term_Var v4 -> term_Var v4
      | term_Pair t1 t2 -> term_Pair (walkstar s t1) (walkstar s t2)
      | term_Const v7 -> term_Const v7) /\
   (walkstar s (term_Pair t1 t2) =
      term_Pair (walkstar s t1) (walkstar s t2)) /\
   (walkstar s (term_Const c) = term_Const c)`,
  CHEAT_TAC);;

(* the occurs check, which HOL4 makes with Hol_reln in the same
   file (walkstarScript.sml) *)

let oc_RULES,oc_INDUCT,oc_CASES =
  new_inductive_definition
  `(!s t v. v IN term_vars t /\ ~(v IN FDOM s) ==> oc s t v) /\
   (!s t v u t'. u IN term_vars t /\ vwalk s u = t' /\ oc s t' v
      ==> oc s t v)`;;
''',
  'machine_ieee': r'''
(* HOL4 generates the definitions of the fp16, fp32 and fp64
   encodings of floating point numbers with ML code (the function
   mk_fp_encoding of machine_ieeeLib), so there is nothing to
   translate here; these are the fp64 definitions that the CakeML
   port needs, in the order in which HOL4 generates them  *)

let fp64_to_float_def = new_definition
  `fp64_to_float (w:word64) =
     (mk_float ((63 >< 63) w) ((62 >< 52) w)
               ((51 >< 0) w)):(52,11)float`;;

let float_to_fp64_def = new_definition
  `float_to_fp64 (x:(52,11)float) =
     (((float_Sign x @@ float_Exponent x):word12) @@
      float_Significand x):word64`;;

let real_to_fp64_def = new_definition
  `real_to_fp64 mode = float_to_fp64 o real_to_float mode`;;

let int_to_fp64_def = new_definition
  `int_to_fp64 mode a = real_to_fp64 mode (real_of_int a)`;;

let fp64_to_int_def = new_definition
  `fp64_to_int mode = float_to_int mode o fp64_to_float`;;

let fp64_abs_def = new_definition
  `fp64_abs = float_to_fp64 o float_abs o fp64_to_float`;;

let fp64_negate_def = new_definition
  `fp64_negate = float_to_fp64 o float_negate o fp64_to_float`;;

let fp64_isNan_def = new_definition
  `fp64_isNan = float_is_nan o fp64_to_float`;;

let fp64_sqrt_def = new_definition
  `fp64_sqrt mode =
     float_to_fp64 o SND o float_sqrt mode o fp64_to_float`;;

let fp64_add_def = new_definition
  `fp64_add mode a b =
     float_to_fp64 (SND (float_add mode (fp64_to_float a)
                                        (fp64_to_float b)))`;;

let fp64_sub_def = new_definition
  `fp64_sub mode a b =
     float_to_fp64 (SND (float_sub mode (fp64_to_float a)
                                        (fp64_to_float b)))`;;

let fp64_mul_def = new_definition
  `fp64_mul mode a b =
     float_to_fp64 (SND (float_mul mode (fp64_to_float a)
                                        (fp64_to_float b)))`;;

let fp64_div_def = new_definition
  `fp64_div mode a b =
     float_to_fp64 (SND (float_div mode (fp64_to_float a)
                                        (fp64_to_float b)))`;;

let fp64_compare_def = new_definition
  `fp64_compare a b =
     float_compare (fp64_to_float a) (fp64_to_float b)`;;

let fp64_equal_def = new_definition
  `fp64_equal a b = float_equal (fp64_to_float a) (fp64_to_float b)`;;

let fp64_lessThan_def = new_definition
  `fp64_lessThan a b =
     float_less_than (fp64_to_float a) (fp64_to_float b)`;;

let fp64_lessEqual_def = new_definition
  `fp64_lessEqual a b =
     float_less_equal (fp64_to_float a) (fp64_to_float b)`;;

let fp64_greaterThan_def = new_definition
  `fp64_greaterThan a b =
     float_greater_than (fp64_to_float a) (fp64_to_float b)`;;

let fp64_greaterEqual_def = new_definition
  `fp64_greaterEqual a b =
     float_greater_equal (fp64_to_float a) (fp64_to_float b)`;;

let fp64_mul_add_def = new_definition
  `fp64_mul_add mode a b c =
     float_to_fp64 (SND (float_mul_add mode (fp64_to_float a)
                                            (fp64_to_float b)
                                            (fp64_to_float c)))`;;
''',
}


# HOL4's auxiliary size functions of a datatype family (exp1_size,
# exp2_size, ...) number the types of the family in an order of
# HOL4's own, so a name of one says nothing about which type it is
# the size of.  What the statements of the source do with it says
# that, and this is the term HOL Light writes for it: the size of
# a list is list_size of the size of its elements, and the size of
# a pair is pair_size of the sizes of its halves (ml/lib/hol4.ml).
AUX_SIZE = {
  ('num_tree_enc_dec', 'num_tree1_size'): 'list_size num_tree_size',
  ('backend_enc_dec', 'exp3_size'): 'list_size clos_exp_size',
  ('backend_enc_dec', 'closLang$exp1_size'):
    'list_size (pair_size (\\x. x) clos_exp_size)',
  ('backend_enc_dec', 'bvl$exp1_size'): 'list_size bvl_exp_size',
  ('backend_enc_dec', 'bvi$exp2_size'): 'list_size bvi_exp_size',
  ('crepLang', 'exp1_size'): '(list_size o crep_exp_size)',
  ('loopLang', 'exp1_size'): '(list_size o loop_exp_size)',
  ('ml_translator', 'v1_size'): 'list_size semanticPrimitives_v_size',
  ('holSyntaxExtra', 'type1_size'): 'list_size type_size',
  # flatSem's v1_size is the size of the record of an environment,
  # and v2, v3 and v4 those of what is in one and of a v list
  ('flatProps', 'v1_size'):
    'flatSem_environment_size flatSem_v_size',
  ('flatProps', 'v2_size'):
    'list_size (pair_size mlstring_size flatSem_v_size)',
  ('flatProps', 'v3_size'): 'pair_size mlstring_size flatSem_v_size',
  ('flatProps', 'v4_size'): 'list_size flatSem_v_size',
  # closLang's exp1_size is the size of a (num # exp) list, which
  # the source itself writes out in the measure of pure_op
  # (closLangScript.sml:163)
  ('closLang', 'exp1_size'):
    'list_size (pair_size (\\x. x) clos_exp_size)',
  ('flatLang', 'exp1_size'):
    'list_size (pair_size mlstring_size\n'
    '             (pair_size mlstring_size flat_exp_size))',
  ('flatLang', 'exp2_size'):
    'pair_size mlstring_size (pair_size mlstring_size'
    ' flat_exp_size)',
  ('flatLang', 'exp3_size'):
    'list_size (pair_size flat_pat_size flat_exp_size)',
  ('flatLang', 'exp5_size'):
    'pair_size flat_pat_size flat_exp_size',
  ('flatLang', 'exp6_size'): 'list_size flat_exp_size',
  # and the files that use them name them too: an auxiliary size
  # function is a name of the theory that reads it, not of the
  # one whose datatype it is about
  ('flat_elim', 'exp6_size'): 'list_size flat_exp_size',
  ('flat_elim', 'exp3_size'):
    'list_size (pair_size flat_pat_size flat_exp_size)',
  ('flat_elim', 'exp1_size'):
    'list_size (pair_size mlstring_size\n'
    '             (pair_size mlstring_size flat_exp_size))',
  # closLang's exp3_size is the size of an exp list
  ('clos_mti', 'exp3_size'): 'list_size clos_exp_size',
  ('clos_call', 'exp3_size'): 'list_size clos_exp_size',
  ('clos_call', 'exp1_size'):
    'list_size (pair_size (\\x. x) clos_exp_size)',
  ('clos_knownProof', 'v1_size'): 'list_size closSem_v_size',
  # closProps is about closLang and closSem both: exp3_size is
  # the size of an exp list, exp1_size of a (num # exp) list,
  # exp2_size of one such pair, and v1_size of a v list
  ('closProps', 'exp3_size'): 'list_size clos_exp_size',
  ('closProps', 'exp1_size'):
    'list_size (pair_size (\\x. x) clos_exp_size)',
  ('closProps', 'exp2_size'):
    'pair_size (\\x. x) clos_exp_size',
  ('closProps', 'v1_size'): 'list_size closSem_v_size',
  # fromSexp says the size itself: dec1_size is list_size dec_size
  ('fromSexp', 'dec1_size'): 'list_size dec_size',
  # panLang's shape1_size is the size of a shape list, and its
  # exp1_size the size of a list of its expressions
  ('panLang', 'shape1_size'): 'list_size shape_size',
  ('panLang', 'exp3_size'): '(list_size o pan_exp_size)',
  ('panLang', 'exp1_size'):
    '(\\l. list_size (pair_size mlstring_size'
    ' (pan_exp_size l)))',
  ('clos_callProof', 'v1_size'): 'list_size closSem_v_size',
  ('flat_pattern', 'pat1_size'): 'list_size flat_pat_size',
  ('source_to_flat', 'pat1_size'): 'list_size ast_pat_size',
  # wordLang's exp_size takes the size of the type variable, so
  # the one of a list of them is the composition
  ('wordLang', 'exp1_size'): '(list_size o word_exp_size)',
  ('displayLang', 'sExp1_size'): 'list_size sExp_size',
  ('bvi_tailrec', 'exp2_size'): 'list_size bvi_exp_size',
  # v3_size is the size of one (mlstring # v) of flatSem
  ('flat_elimProof', 'v3_size'):
    'pair_size mlstring_size flatSem_v_size',
  ('data_to_word_memoryProof', 'v1_size'):
    'list_size dataSem_v_size',
}


# MAIN_THEORY: the language a file is about.  A pass of the
# compiler is named after the language it reads and builds terms
# of one language above all, and several theories in scope have
# the names Seq, Call, Move, Load and the rest.  Where the name
# of the file does not say which theory a constructor is of
# (word_alloc does not start with wordLang), this does.
MAIN_THEORY = {
  # the semantics of a language and the properties of it are
  # about that language above all
  'bvlSem': 'bvl', 'bvlProps': 'bvl',
  'bviSem': 'bvi', 'bviProps': 'bvi',
  'closSem': 'closLang', 'closProps': 'closLang',
  'dataSem': 'dataLang', 'dataProps': 'dataLang',
  'flatSem': 'flatLang', 'flatProps': 'flatLang',
  'labSem': 'labLang', 'labProps': 'labLang',
  'stackSem': 'stackLang', 'stackProps': 'stackLang',
  'wordSem': 'wordLang', 'wordProps': 'wordLang',
  'wordConvs': 'wordLang', 'wordConvsProof': 'wordLang',
  'word_allocProof': 'wordLang',
  'word_copyProof': 'wordLang',
  'word_cseProof': 'wordLang',
  'word_instProof': 'wordLang',
  'word_removeProof': 'wordLang',
  'word_simpProof': 'wordLang',
  'word_unreachProof': 'wordLang',
  'word_to_wordProof': 'wordLang',
  'word_elim': 'wordLang', 'word_elimProof': 'wordLang',
  'stack_allocProof': 'stackLang',
  'stack_namesProof': 'stackLang',
  'stack_rawcallProof': 'stackLang',
  'stack_removeProof': 'stackLang',
  'data_liveProof': 'dataLang',
  'data_simpProof': 'dataLang',
  'data_spaceProof': 'dataLang',
  'flat_elimProof': 'flatLang',
  'flat_patternProof': 'flatLang',
  # a pass reads one language and builds another: the patterns
  # are of the language it reads, which is the one here, and the
  # bodies say so themselves (CON_BODY)
  'data_to_word': 'wordLang',
  # and the proofs of data_to_word are about the wordLang
  # programs that it builds, so a constructor that wordLang has
  # is wordLang's there as well
  'data_to_word_assignProof': 'wordLang',
  'data_to_word_gcProof': 'wordLang',
  'data_to_word_bignumProof': 'wordLang',
  'data_to_wordProof': 'wordLang',
  'lab_to_target': 'labLang',
  'stack_to_lab': 'stackLang',
  'word_to_stack': 'stackLang',
  'word_alloc': 'wordLang',
  'word_copy': 'wordLang',
  'word_cse': 'wordLang',
  'word_inst': 'wordLang',
  'word_remove': 'wordLang',
  'word_simp': 'wordLang',
  'word_unreach': 'wordLang',
  'word_to_word': 'wordLang',
  'word_bignum': 'word_bignum',
  'word_depth': 'word_depth',
  'stack_alloc': 'stackLang',
  'stack_names': 'stackLang',
  'stack_rawcall': 'stackLang',
  'stack_remove': 'stackLang',
  'data_live': 'dataLang',
  'data_simp': 'dataLang',
  'data_space': 'dataLang',
  'flat_elim': 'flatLang',
  'flat_pattern': 'flatLang',
}


# CON_FILE: a name that means one theory's constant everywhere in
# a file.  MAIN_THEORY says which language a file is about, and
# this says the exceptions: a proof about bvl that names asm's Xor
# or backend_common's word_shift wants that one wherever it stands.
CON_FILE = {
  # the program that the repl evaluates is a term of ast, and what
  # it gives is a value of semanticPrimitives
  'replProof': {'App': 'ast', 'Var': 'ast', 'IntLit': 'ast',
                'Conv': 'semanticPrimitives',
                'Litv': 'semanticPrimitives',
                'Env': 'semanticPrimitives'},
  # the Inst of `<target>_enc (Inst (Const n c))' is asm's: what
  # the file builds is the assembly that the target's encoder
  # takes.  The port declares <target>_enc in compiler, which
  # loads after these files, so a resolution round has no type to
  # resolve the name by and takes the first candidate
  'ag32Prog': {'Inst': 'asm'},
  'arm7Prog': {'Inst': 'asm'},
  'arm8Prog': {'Inst': 'asm'},
  'mipsProg': {'Inst': 'asm'},
  'riscvProg': {'Inst': 'asm'},
  'x64Prog': {'Inst': 'asm'},
  # clos_knownProof defines a v_rel of its own, on a
  # configuration, a globals approximation and two values, and it
  # means that one everywhere; clos_ticksProof's, which comes
  # later in the order, takes two values and nothing else
  # the Halt of stack_allocProof is the result of stackSem,
  # which an evaluate gives; stackLang has a Halt of its own,
  # a program, and the file never writes that one
  'stack_allocProof': {'Halt': 'stackSem'},
  # the toList of these two is sptree's, on a num_map; the
  # one of llist, on a lazy list, comes later in the order
  # and the If and the Handle of clos_knownProof are
  # closLang's, where flatLang has one of each
  # a compile_inc that this file does not qualify is the one of
  # clos_known, which takes the configuration; the ones of
  # clos_fvs, clos_ticks and clos_letop it names with the theory
  'clos_knownProof': {'v_rel': 'clos_knownProof',
                      'ref_rel': 'clos_knownProof',
                      'If': 'closLang', 'Handle': 'closLang',
                      'compile_inc': 'clos_known'},
  # the Break and the Continue of word_allocProof are the
  # results that an evaluate of wordSem gives, where wordLang
  # has a Break and a Continue of its own, both programs
  'word_allocProof': {'Break': 'wordSem', 'Continue': 'wordSem'},
  # and so are the ones of wordProps and of word_to_wordProof:
  # the Break and the Continue that a statement of either names
  # are the results of an evaluate and never the programs
  'wordProps': {'Break': 'wordSem', 'Continue': 'wordSem'},
  'word_to_wordProof': {'Break': 'wordSem', 'Continue': 'wordSem'},
  # the Break and the Continue of stackProps are results as well
  'stackProps': {'Break': 'stackSem', 'Continue': 'stackSem'},
  # every Var of closProps is closLang's, where the Var of ast is
  # the one the resolution would take
  'closProps': {'Var': 'closLang'},
  # the patterns that source_to_flat reads are the source
  # language's, so the pat_bindings of its compile_pes and of its
  # compile_decs is ast's and not flatLang's
  'source_to_flat': {'pat_bindings': 'ast'},
  # the expressions that remove_ticks is about are closLang's
  'clos_ticksProof': {'If': 'closLang', 'Raise': 'closLang',
                      'Handle': 'closLang'},
  # the Halt of stack_rawcallProof is the result of an evaluate,
  # and the labels it reads off a program are the ones of
  # stackSem and not of a labLang section
  'stack_rawcallProof': {'Halt': 'stackSem',
                         'get_labels': 'stackSem'},
  # a cut_state_opt of these three is dataSem's: the state it cuts
  # is the one the pass reads, and wordSem has one of its own that
  # none of their statements names
  'data_to_word_bignumProof': {'cut_state_opt': 'dataSem'},
  # and the op that assign takes is a closLang op, so the Install,
  # the FFI and the thunk operations it is compared with are
  # closLang's and not ast's or labLang's
  'data_to_word_assignProof': {'cut_state_opt': 'dataSem',
                               'cut_state': 'dataSem',
                               'Install': 'closLang',
                               'FFI': 'closLang',
                               'ThunkOp': 'closLang',
                               'AllocThunk': 'closLang',
                               'UpdateThunk': 'closLang',
                               'compile_part': 'data_to_word'},
  # the assign of data_to_wordProof is the pass of
  # data_to_word, of seven arguments; wordSem has an assign
  # of its own, of three, and the file never writes that one
  # and its compile_part takes a configuration, so it is
  # data_to_word's; bvi_to_data's takes the triple alone
  # and the code_rel of data_to_wordProof is the one of
  # data_to_word_gcProof, which the source takes over by name
  'data_to_wordProof': {'assign': 'data_to_word',
                        'compile_part': 'data_to_word',
                        'code_rel': 'data_to_word_gcProof'},
  # the dec_clock of this proof is wordSem's, on the state the
  # compiler builds: word_bignumProof has a dec_clock of its own,
  # on its own state, and comes later in the order.  The one
  # theorem that means dataSem's writes dataSem$dec_clock, and a
  # qualified name beats this table
  # and a cut_state_opt, a cut_state or a cut_env of it is
  # dataSem's: the state it cuts is the one the pass reads, and
  # the cut_env of wordSem that it names it qualifies
  'data_to_word_gcProof': {'dec_clock': 'wordSem',
                           'cut_state_opt': 'dataSem',
                           'cut_state': 'dataSem',
                           'cut_env': 'dataSem'},
  # the op of dataProps is a closLang op, so its Install is
  # closLang's; wordLang has an Install of its own and comes
  # later in the order
  'dataProps': {'Install': 'closLang'},
  # the check_type of this proof is semanticPrimitives', on the
  # value that flat_to_v gives; flatSem has a check_type of its
  # own, on its own values, and the file never writes that one
  'flat_to_closProof': {'check_type': 'semanticPrimitives'},
  # the wf of this proof is sptree's, on the locals of a state
  # and on the trees that alist_insert and fromList2 build;
  # parmove has a wf of its own, on a parallel move
  'word_to_stackProof': {'wf': 'sptree'},
  # the Int of clos_known is the one of a val_approx, which is
  # what it indexes a tuple with; closLang has an Int of a
  # const_part and clos_known never writes that one
  'clos_known': {'Int': 'clos_known'},
  # the instructions that stack_alloc builds are asm's, which is
  # what the Inst of a stackLang program takes
  'stack_alloc': {'Const': 'asm', 'Load': 'asm', 'Store': 'asm',
                  'Load8': 'asm', 'Store8': 'asm',
                  'Add': 'asm', 'Sub': 'asm', 'And': 'asm',
                  'Or': 'asm', 'Xor': 'asm'},
  # the reference cells of bvlSem are its own
  'bvlSem': {'ByteArray': 'bvlSem', 'ValueArray': 'bvlSem'},
  # the Var of this proof is bvl's where it takes a number and
  # closLang's where it takes a trace and a number; db_vars has a
  # Var as well and this file never means that one
  # and its v_rel, which takes six arguments where
  # clos_knownProof's takes four
  'clos_to_bvlProof': {'Var': {0: 'bvl', 1: 'bvl',
                              2: 'closLang'},
                       'v_rel': 'clos_to_bvlProof'},
  # the word operations that data_to_word builds are the binops
  # of asm, which is what wordLang's Op takes
  'data_to_word': {'Xor': 'asm', 'And': 'asm', 'Or': 'asm'},
  # the deep embedding that clos_interp builds is closLang, and
  # the ML code of the source applies its constructors a part at
  # a time, so the number of arguments at a place says nothing
  'clos_interp': {'Var': 'closLang', 'If': 'closLang',
                  'Handle': 'closLang', 'Op': 'closLang',
                  'App': 'closLang', 'Let': 'closLang',
                  'Fn': 'closLang', 'Letrec': 'closLang',
                  'Raise': 'closLang', 'Tick': 'closLang',
                  'Call': 'closLang'},
  'bvi_inlineProof': {'Force': 'bvi'},
  'bvl_handleProof': {'Let': 'bvl', 'Var': 'bvl', 'Op': 'bvl'},
  'clos_opProof': {'If': 'closLang', 'Op': 'closLang',
                   'Var': 'closLang'},
  # and the Continue of this proof is the one of word_bignum's own
  # mini language, and the word_cmp of it compares the words that
  # an expression of that language evaluates to, which is asm's
  'word_bignumProof': {'Xor': 'asm', 'And': 'asm', 'Or': 'asm',
                       'Add': {0: 'asm', 5: 'word_bignum'},
                       'Sub': {0: 'asm', 5: 'word_bignum'},
                       'word_cmp': 'asm',
                       'Continue': 'word_bignum'},
  # and the None this proof compares a gc_kind with is the one of
  # data_to_word's gc_kind; backend_common's tra has a None too
  # and this file never writes that one
  'backendProof': {'Add': 'asm', 'Sub': 'asm',
                   'None': 'data_to_word'},
  'stackSem': {'Const': 'asm'},
  # and its toList is sptree's, on a num_map; the one of
  # llist, on a lazy list, comes later in the order
  # and the compile_inc that it names without a theory is
  # bvl_inline's, which takes the limit and the two switches
  'bvl_inlineProof': {'compile_oracle': 'bvl_inline',
                      'compile_inc': 'bvl_inline'},
}


# DEF_NAMES: a name that one definition means another constant by.
# HOL4 overloads toString on the type of its argument -- mlint's
# toString of an integer and num_to_str of a number -- and the
# port writes the constant, so the definition says which.
DEF_NAMES = {
  ('sexp_parserProg', 'print_sexp_alt_def'): {'toString': 'num_to_str'},
  # the canonical registers are a num_map, so the lookup of one is
  # sptree's and takes two arguments; balanced_map's takes three
  ('word_cse', 'keep_data_def'): {'lookup': 'sptree_lookup'},
  # to_canonical and to_latest are num_maps as well, so the
  # insert and the delete of them are sptree's
  ('word_cse', 'register_read_def'): {'insert': 'sptree_insert'},
  ('word_cse', 'map_insert_def'): {'insert': 'sptree_insert'},
  ('displayLang', 'trace_to_json_def'): {'toString': 'num_to_str'},
  ('presLang', 'attach_name_def'): {'toString': 'num_to_str'},
  ('presLang', 'num_set_to_display_def'): {'toString': 'num_to_str'},
  # the toString of the length of a list is of the injection of it
  # in most places, and so mlint's; where the source leaves the
  # injection out it is num_to_str
  ('infer', 'type_name_check_sub_def'): {'toString': 'num_to_str'},
  ('export', 'word_to_string_def'): {'toString': 'num_to_str'},
  # the label is the concat of a list of mlstrings and the
  # toString of a number
  ('export', 'get_sym_label_def'):
    {'concat': 'mlstring_concat', 'toString': 'num_to_str'},
  ('presLang', 'num_to_display_def'): {'toString': 'num_to_str'},
  # flatSem defines a check_type of its own values, but the two
  # places where do_app has one are after a flat_to_v, so the
  # values are semanticPrimitives' and so is the check_type
  ('flatSem', 'do_app_def'):
    {'check_type': 'semanticPrimitives_check_type'},
  # the stack offsets and the registers a stackLang program names
  # are numbers, so their toString is num_to_str
  ('presLang', 'stack_prog_to_display_def'):
    {'toString': 'num_to_str'},
  ('jsonLang', 'encode_str_def'): {'toString': 'num_to_str'},
  # the f_rel of clos_knownProof's v_rel is the one of its own
  # file, which defines one as clos_fvsProof does
  ('clos_knownProof', 'v_rel_def'):
    {'f_rel': 'clos_knownProof_f_rel'},
  # the compile_inc that the oracle of clos_to_bvlProof runs is
  # the one of clos_to_bvl, where the name on its own means the
  # compile_inc of clos_fvs
  ('clos_to_bvlProof', 'compile_oracle_inv_def'):
    {'compile_inc': 'clos_to_bvl_compile_inc'},
  # the Loc that a register of a stackSem state holds is the
  # word_loc of wordLang, not the one of an asm instruction
  ('stack_removeProof', 'init_prop_def'): {'Loc': 'word_Loc'},
  ('stack_removeProof', 'make_init_any_def'): {'Loc': 'word_Loc'},
  # the line a location is on is a number, so its toString is
  # num_to_str
  ('compiler', 'locs_to_string_def'): {'toString': 'num_to_str'},
  # the start and the length of a symbol are numbers: HOL4 reads
  # the toString of them as num_to_str (the last overload of the
  # name wins there), and the exporters of ag32 and of arm7 have
  # to take the same symbol table, which ag32's says is num
  ('export', 'emit_symbol_def'): {'toString': 'num_to_str'},
}


# THM_PATCH: the same for the statement of a theorem.  A theorem
# is not a definition, so it has a table of its own; what a patch
# is and what happens when one does not apply is the same.
THM_PATCH = {
  # a size of a word that only a constant has in its type
  ('DoubleProg', "w2w'_11"): [("w2w (w2w w)", "w2w (w2w w:11 word)")],
  ('DoubleProg', "w2w'_52"): [("w2w (w2w w)", "w2w (w2w w:52 word)")],
  ('DoubleProg', "w2w'_01"): [("w2w (w2w w)", "w2w (w2w w:1 word)")],
  ('backend_32_cv', 'bytes_in_word_def'): [
    ("bytes_in_word =", "(bytes_in_word:32 word) =")],
  ('backend_64_cv', 'bytes_in_word_def'): [
    ("bytes_in_word =", "(bytes_in_word:64 word) =")],
  # (an empty string is a list of no particular type for HOL Light, and a
  # < of two names can be that of strings)
  ('caml_lex', 'take_while_lemma'): [
    ('take_while_aux acc p xs', 'take_while_aux (acc:char list) p xs')],
  ('evaluate_skip', 'fmap_greatest'): [("!m. ?y", "!(m:('a,num)fmap). ?y")],
  ('computeProof', 'const_list_ok'): [
    ('(\\ctxt. FLAT (MAP consts_of_upd ctxt)) vs',
     'compute_const_list vs')],
  # the program defines tabulate twice, and each is what the theorem after
  # it is about
  ('ListProg', 'tabulate_aux_inv_spec'): [
    ('List_tabulate_v', 'tabulate_aux_v')],
  ('ListProg', 'tabulate_inv_spec'): [('List_tabulate_v', 'tabulate_1_v')],
  ('fromSexp', 'monad_bind_FAIL'): [('monad_bind m1', 'OPTION_BIND m1')],
  ('RatProg', 'int_divides_ABS'): [
    ('x int_divides y', 'x divides (y:int)'),
    ('x int_divides (abs y)', 'x divides (abs y)')],
  # the semantics of the program that the pass gives is flatSem's
  ('source_to_flatProof', 'compile_prog_semantics'): [
    ('semantics_semantics', 'flatSem_semantics'),],
  ('source_to_flatProof', 'compile_semantics'): [
    ('semantics_semantics', 'flatSem_semantics'),],
  ('source_to_flatProof', 'compile_flat_correct'): [
    ('semantics_semantics', 'flatSem_semantics'),
    ('semantics_semantics', 'flatSem_semantics'),
    ('semantics_semantics', 'flatSem_semantics'),],
  ('computeProof', 'check_consts_thm'): [
    ('((\\ctxt. FLAT (MAP consts_of_upd ctxt)) r)', '(compute_const_list r)')],
  ('computeProof', 'map_check_consts_thm'): [
    ('((\\ctxt. FLAT (MAP consts_of_upd ctxt)) cv)', '(compute_const_list cv)')],
  ('to_word32Prog', 'assign_rw'): [
    ('(i < 0 ==>', '(i < (&0) ==>'), ('(~(i < 0) ==>', '(~(i < (&0)) ==>')],
  ('to_word64Prog', 'assign_rw'): [
    ('(i < 0 ==>', '(i < (&0) ==>'), ('(~(i < 0) ==>', '(~(i < (&0)) ==>')],
  ('arm8Prog', 'Num_rw'): [
    ('len < 1', 'len < (&1)'), ('compute_syntax_Num', 'num_of_int'),
    ('len < 1', 'len < (&1)'), ('compute_syntax_Num', 'num_of_int')],
  ('reg_allocProg', 'reg_alloc_aux_trans_def'): [
    ("mk_ra_state", "mk_ira_state")],
  ('inferProg', 'ty_var_name_eq'): [
    ("mlint_toString (CHR", "chr_to_str (CHR")],
  ('inferProg', 'option_case_apply'): [
    ("oo option_CASE (x1 x2 x) = oo option_CASE ((x1 x) (\\y. x2 y x))",
     "(match oo with NONE -> x1 | SOME y -> x2 y) x ="
     " (match oo with NONE -> x1 x | SOME y -> x2 y x)")],
  ('sexp_parserProg', 'toString_toString_explode'): [
    ("integer_word_toString n = explode (integer_word_toString (n:num))",
     "num_to_dec_string n = explode (num_to_str (n:num))")],
  ('compute_evalProof', 'VSUBST_FOLDL_Comb_push'): [
    ("(holSyntax_Comb:holSyntax_term)", "holSyntax_Comb")],
  ('x64_targetProof', 'fp_to_int_lem'): [
    ("--2147483648 <= i", "-- &2147483648 <= i"),
    ("i <= 2147483647", "i <= &2147483647")],
  ('compiler64Prog', 'main_spec'): [
    ("&(UNIT_TYPE one uv)", "cond (UNIT_TYPE one uv)")],
  ('ag32BootstrapProof', 'cake_ag32_next'): [
    ("asm_Jump (fAdd,(n2w 0),asm_Imm (n2w 0))",
     "ag32_Jump (fAdd,(n2w 0),ag32_Imm (n2w 0))")],
  ('word_to_stackProof', 'evaluate_const_inst_clock'): [
    ("wordSem_evaluate", "stackSem_evaluate"),
    ("wordSem_evaluate", "stackSem_evaluate"),
    ("wordSem_state_clock_fupd", "stackSem_state_clock_fupd"),
    ("wordSem_state_clock_fupd", "stackSem_state_clock_fupd")],
  ('word_to_stackProof', 'word_to_stack_compile_lab_pres'): [
    ("ALL (\\(n,p). let labs = wordConvs_extract_labels p",
     "ALL (\\(n,p). let labs = stackProps_extract_labels p")],
  # the second comp is the one of stack_remove
  ('stack_to_labProof', 'get_code_labels_comp'): [
    ("data_to_word_comp a b c p", "stack_remove_comp a b c p")],
  ('stack_to_labProof', 'stack_to_labProof_get_code_labels_comp'): [
    ("data_to_word_comp a b c p", "stack_remove_comp a b c p")],
  ('wordProps', 'evaluate_clock_const'): [
    ("(!r l1 s r s'. wordSem_evaluate ((word_LocValue r l1)",
     "(!r1 l1 s r s'. wordSem_evaluate ((word_LocValue r1 l1)")],
  ('data_to_word_assignProof', 'state_rel_IMP_test_zero'): [
    ("dataSem_get_var (adjust_var i) t", "wordSem_get_var (adjust_var i) t")],
  ('evaluate_skip', 'do_arith_update'): [
    ("OPTREL (extend_dec_env", "OPTREL (SUM_REL")],
  # the Num of an integer, next to the one of cv
  ('basis_cv', 'Num_ABS'): [
    ('cv_Num (abs i) = cv_Num i', 'num_of_int (abs i) = num_of_int i')],
  ('backend_32_cv', 'lemma'): [
    ('cv_Num (abs i) = cv_Num i', 'num_of_int (abs i) = num_of_int i')],
  ('backend_64_cv', 'lemma'): [
    ('cv_Num (abs i) = cv_Num i', 'num_of_int (abs i) = num_of_int i')],
  ('setModel', 'is_model_V'): [
    ("(?(I':'a) V. is_infinite V_mem I')",
     "(?(I':'a V). is_infinite V_mem I')"),
  ],
  # HOL Light reads \\_. as a name
  ('ml_hol_kernel_funsProg', 'add_constants_alt'): [
    ("(\\_.", "(\\u."),
  ],
  # The combinators C and S of HOL4's combinTheory, which HOL
  # Light has no constant for: where a source applies one, the
  # port writes the lambda that says the same, which is what HOL
  # Light writes.  The name the port gives the combinator
  # (RENAME, RENAME_CONST) has no constant of the library layer
  # any more, so an occurrence that these patches do not reach is
  # caught by tools/nohol4.py and not read as a free variable.
  ('clos_callProof', 'calls_fv1_subset'): [
    ("(hol4_C fv1) y SUBSET (hol4_C fv1) x",
     "(\\v. fv1 v y) SUBSET (\\v. fv1 v x)"),
  ],
  ('clos_callProof', 'calls_acc_0'): [
    ("(hol4_C APPEND r)", "(\\l. APPEND l r)"),
  ],
  ('flatProps', 'pmatch_append'): [
    ("map_match (hol4_C APPEND tail_env) (flatSem_pmatch s p v env)",
     "map_match (\\l. APPEND l tail_env) (flatSem_pmatch s p v env)"),
    ("map_match (hol4_C APPEND tail_env) (flatSem_pmatch_list s ps vs"
     " env)",
     "map_match (\\l. APPEND l tail_env) (flatSem_pmatch_list s ps vs"
     " env)"),
  ],
  ('inferProps', 'build_ctor_tenv_FOLDR'): [
    ("ITLIST (hol4_C nsAppend)", "ITLIST (\\x a. nsAppend a x)"),
  ],
  ('misc', 'anub_eq_nil'): [
    ("ALL (hol4_C MEM y)", "ALL (\\z. MEM z y)"),
  ],
  ('word_allocProof', "LET_FORALL_ELIM'"): [
    ("(!) (hol4_S ((==>) o (=) v) f)", "(!) (\\x. v = x ==> f x)"),
  ],
  # HOL4's GSPEC takes a function to a pair of an element and a
  # condition where HOL Light has the set abstraction itself, so
  # the port writes the abstraction
  ('misc', 'GSPEC_o'): [
    ("hol4_GSPEC f o g", "{x | ?y. (x,T) = f y} o g"),
  ],
  ('cmlNTProps', 'IMAGE_GSPEC1'): [
    ("IMAGE f (hol4_GSPEC (\\a. (g a,P a))) = hol4_GSPEC (\\a. (f (g a),"
     "P a))",
     "IMAGE f {g a | P a} = {f (g a) | P a}"),
  ],
  ('cmlNTProps', 'BIGUNION_singletons'): [
    ("UNIONS (hol4_GSPEC (\\a. {f a},P a)) = hol4_GSPEC (\\a. f a,P a)",
     "UNIONS {{f a} | P a} = {f a | P a}"),
  ],
  ('gramProps', 'GSPEC_INTER'): [
    ("hol4_GSPEC f INTER Q = hol4_GSPEC (hol4_S ((,) o FST o f)"
     " (hol4_S ((/\\) o SND o f) (Q o FST o f)))",
     "{x | ?y. (x,T) = f y} INTER Q ="
     " {x | ?y. x = FST (f y) /\\ SND (f y) /\\ Q x}"),
  ],
  # the same CROSS of setSpec, in the one theorem that writes it
  ('setSpec', 'mem_product'): [
    ("a (x * y)", "a (setSpec_product mem x y)"),
  ],

  # data_to_word_gcProof relates a state of dataSem, which it
  # calls s, to one of wordSem, which it calls t, and the two
  # semantics have get_var, get_vars, pop_env, jump_exc, set_var,
  # call_env, dec_clock, find_code and state accessors each.
  # HOL4 reads a bare name by the type the rest of the statement
  # already fixes -- the locals of a dataSem state is a map of
  # dataSem values, so the get_var over it is dataSem's -- and
  # HOL Light has no such rule, so the place is said here.  Both
  # sides take the same number of arguments, so an arity dict
  # (CON_OF) cannot tell them apart.
  ('data_to_word_gcProof', 'word_ml_inv_get_var_IMP_lemma'): [
    ('wordSem_get_var n ll', 'dataSem_get_var n ll'),
  ],
  ('data_to_word_gcProof', 'word_ml_inv_get_vars_IMP_lemma'): [
    ('wordSem_get_vars n ll', 'dataSem_get_vars n ll'),
  ],
  ('data_to_word_gcProof', 'memory_rel_get_vars_IMP_lemma'): [
    ('wordSem_get_vars n ll', 'dataSem_get_vars n ll'),
  ],
  ('data_to_word_gcProof', 'state_rel_pop_env_IMP'): [
    ('wordSem_pop_env s1 = SOME s2', 'dataSem_pop_env s1 = SOME s2'),
  ],
  ('data_to_word_gcProof', 'state_rel_pop_env_set_var_IMP'): [
    ('wordSem_pop_env s1 = SOME s2', 'dataSem_pop_env s1 = SOME s2'),
    ('wordSem_set_var q1 a s2', 'dataSem_set_var q1 a s2'),
  ],
  ('data_to_word_gcProof', 'state_rel_jump_exc'): [
    ('wordSem_jump_exc s = SOME s1', 'dataSem_jump_exc s = SOME s1'),
    ('wordSem_state_stack s1', 'dataSem_state_stack s1'),
    ('wordSem_set_var i x s1', 'dataSem_set_var i x s1'),
  ],
  # the gc_move of the let is gen_gc's as well: HOL4 writes the
  # first one qualified and lets the type of gen_conf settle the
  # second, where gen_gc_partial's is the one in front
  ('data_to_word_gcProof', 'gc_move_with_NIL'): [
    ('gen_gc_partial_gc_move gen_conf', 'gen_gc_gc_move gen_conf'),
  ],
  ('data_to_word_gcProof', 'gc_move_list_with_NIL'): [
    ('gen_gc_partial_gc_move_list gen_conf',
     'gen_gc_gc_move_list gen_conf'),
  ],
  # clos_to_bvlProof relates closLang to bvl, and both have
  # v_to_bytes, v_to_words and get_code_labels.  The side is what
  # the argument says -- x is a closSem value and y a bvlSem one,
  # es2 and aux2 are the bvl that compile_exps gives back where
  # es1 and aux1 are the clos it took -- which HOL4 reads off the
  # types and HOL Light cannot
  # bvl_to_bviProof relates bvl to bvi and both have do_app,
  # evaluate, semantics and the state accessors.  The bvl side is
  # the one the unprimed prog and the state s1/s5 belong to,
  # which HOL4 reads off the types
  # the record this updates is the dataSem state s1, so its
  # field updates are dataSem's; the port reached for wordSem's
  # because the file relates the two
  ('data_to_word_assignProof', 'do_app_Ref'): [
    ('wordSem_state_stack_max_fupd', 'dataSem_state_stack_max_fupd'),
    ('wordSem_state_safe_for_space_fupd',
     'dataSem_state_safe_for_space_fupd'),
    ('wordSem_state_refs_fupd', 'dataSem_state_refs_fupd'),
  ],
  # xs is the list of bvi expressions that this pass compiles,
  # so the evaluate over it is bviSem's and s1 is a bviSem state
  # the arguments are mapped through data_to_bvi_v, so they are
  # bvi values and the do_app over them is bviSem's; the do_app_aux
  # beside it takes the dataSem values and stays dataSem's
  ('bvi_to_dataProof', 'data_to_bvi_do_app'): [
    ('dataSem_do_app op (MAP data_to_bvi_v z) r',
     'bviSem_do_app op (MAP data_to_bvi_v z) r'),
  ],
  ('bvi_to_dataProof', 'compile_correct'): [
    ('dataSem_evaluate (xs,env,s1)', 'bviSem_evaluate (xs,env,s1)'),
  ],
  # `free` is a variable of this statement, the word that
  # NextFree points at.  clos_known has a constant of that name
  # and the port reached for it, although clos_known is no
  # ancestor of this source and HOL4 reads a plain variable
  ('data_to_word_memoryProof', 'memory_rel_do_build_const'): [
    ('clos_known_free', 'free'),
    ('clos_known_free', 'free'),
  ],
  # env_rel relates a namespace of source closures, in a source
  # environment, to the flat closures of a flat one
  ('source_to_flatProof', 'do_app_rec_help'): [
    ('semanticPrimitives_Recclosure env_v_local\'',
     'flatSem_Recclosure env_v_local\''),
    ('flatSem_Recclosure (sem_env_v_fupd',
     'semanticPrimitives_Recclosure (sem_env_v_fupd'),
  ],
  # the first evaluate takes a list of bvi expressions and runs
  # in a bviSem state, and the second takes one dataLang program:
  # HOL4 tells them apart by the shape of the argument
  ('bvi_to_dataProof', 'compile_prog_evaluate'): [
    ('dataSem_evaluate ([bvi_Call 0 (SOME start) [] NONE],[]',
     'bviSem_evaluate ([bvi_Call 0 (SOME start) [] NONE],[]'),
    ('dataSem_evaluate (bvi_Call NONE (SOME start) [] NONE',
     'dataSem_evaluate (data_Call NONE (SOME start) [] NONE'),
  ],
  # s1 is the pair of refs and ffi that the source semantics
  # passes do_app, so the do_app is semanticPrimitives' and not
  # flatSem's
  ('source_to_flatProof', 'do_app'): [
    ('flatSem_do_app s1 op vs', 'semanticPrimitives_do_app s1 op vs'),
  ],
  # the Call that a wordSem evaluate runs is wordLang's, where
  # the dataSem evaluate above it runs dataLang's
  ('data_to_wordProof', 'compile_correct_lemma'): [
    ('wordSem_evaluate (data_Call NONE (SOME start\') [0] NONE',
     'wordSem_evaluate (word_Call NONE (SOME start\') [0] NONE'),
  ],
  ('data_to_wordProof', 'compile_correct'): [
    ('wordSem_evaluate (data_Call NONE (SOME start\') [0] NONE',
     'wordSem_evaluate (word_Call NONE (SOME start\') [0] NONE'),
  ],
  # `append cp` flattens an app_list of lines, so the
  # extract_labels over it is labProps', where the one over the
  # stackLang program p beside it stays stackProps'
  ('stack_to_labProof', 'stack_to_lab_lab_pres'): [
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
  ],
  ('stack_to_labProof', 'stack_to_lab_lab_pres_T'): [
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
    ('stackProps_extract_labels (append cp)',
     'labProps_extract_labels (append cp)'),
  ],
  # e is the stackLang program that flatten takes, so the
  # get_labels over it is stackSem's and not labProps'
  ('stack_to_labProof', 'code_installed_get_labels_IMP'): [
    ('labProps_get_labels e', 'stackSem_get_labels e'),
  ],
  # SmartCons builds a closLang expression, so the esgc_free over
  # it is closProps' and not flatProps'
  ('flat_to_closProof', 'esgc_free_SmartCons'): [
    ('flatProps_esgc_free (SmartCons t tag xs)',
     'closProps_esgc_free (SmartCons t tag xs)'),
    # and the xs it takes are closLang expressions as well
    ('ALL flatProps_esgc_free xs', 'ALL closProps_esgc_free xs'),
  ],
  # t1 is a state of the assembly semantics here, so the inst it
  # runs is asmSem's and not wordSem's
  ('lab_to_targetProof', 'Inst_lemma'): [
    ('wordSem_inst i t1', 'asmSem_inst i t1'),
    ('wordSem_inst i t1', 'asmSem_inst i t1'),
    ('wordSem_inst i t1', 'asmSem_inst i t1'),
    ('wordSem_inst i t1', 'asmSem_inst i t1'),
    # and the pc that is put on the result of that inst is the
    # one of the assembly state as well, in both places
    ('labSem_upd_pc (asm_state_pc t1',
     'asmSem_upd_pc (asm_state_pc t1'),
    ('labSem_upd_pc (asm_state_pc t1',
     'asmSem_upd_pc (asm_state_pc t1'),
    # a field of a term that is not a variable gets the bare name
    # of the field, which here is no constant of the port: the
    # failed and the mem of an asm state are asm_state's
    ('~(failed (asmSem_inst i t1))',
     '~(asm_state_failed (asmSem_inst i t1))'),
    ('mem (asmSem_inst i t1) a', 'asm_state_mem (asmSem_inst i t1) a'),
  ],
  # full_make_init gives back a state of stackSem, and the state
  # h that these two read the same field off is labSem's: the
  # field of a term that is not a variable takes the record of
  # the one that is, which is the wrong one of the two here
  ('stack_to_labProof', 'full_make_init_ffi'): [
    ('labSem_state_ffi (FST (full_make_init',
     'stackSem_state_ffi (FST (full_make_init'),
  ],
  ('stack_to_labProof', 'full_make_init_compile'): [
    ('labSem_state_compile (FST (full_make_init',
     'stackSem_state_compile (FST (full_make_init'),
  ],
  ('data_to_word_assignProof', 'memory_rel_lookup_var_IMP'): [
    ('wordSem_get_vars n ll', 'dataSem_get_vars n ll'),
  ],
  # the state that this takes the clock off is dataSem's, where
  # word_bignumProof has a dec_clock of its own
  ('data_to_word_assignProof',
   'call_env_push_env_dec_clock_stack_max'): [
    ('word_bignumProof_dec_clock (s:(\'c,\'ffi)dataSem_state)',
     'dataSem_dec_clock (s:(\'c,\'ffi)dataSem_state)'),
  ],
  ('bvl_to_bviProof', 'do_app_adjust'): [
    ('bviSem_do_app op (REVERSE a) s5',
     'bvlSem_do_app op (REVERSE a) s5'),
  ],
  ('bvl_to_bviProof', 'compile_exps_correct'): [
    ('bviSem_evaluate (xs,env,s1)', 'bvlSem_evaluate (xs,env,s1)'),
    ('bviSem_state_refs s1', 'bvlSem_state_refs s1'),
    ('bviSem_state_refs s1', 'bvlSem_state_refs s1'),
  ],
  ('bvl_to_bviProof', 'compile_prog_semantics'): [
    ('bviSem_semantics (ffi0:\'ffi ffi_state) (fromAList prog) co',
     'bvlSem_semantics (ffi0:\'ffi ffi_state) (fromAList prog) co'),
    ('bviSem_semantics ffi0 (fromAList prog) co',
     'bvlSem_semantics ffi0 (fromAList prog) co'),
  ],
  ('bvl_to_bviProof', 'compile_semantics'): [
    ('bviSem_semantics (ffi0:\'ffi ffi_state) (fromAList prog) co',
     'bvlSem_semantics (ffi0:\'ffi ffi_state) (fromAList prog) co'),
    ('bviSem_semantics ffi0 (fromAList prog) co',
     'bvlSem_semantics ffi0 (fromAList prog) co'),
  ],
  ('clos_to_bvlProof', 'compile_common_semantics'): [
    ('clos_to_bvl_compile (clos_to_bvl_config_do_call c)',
     'clos_call_compile (clos_to_bvl_config_do_call c)'),
  ],
  ('clos_to_bvlProof', 'do_app'): [
    ('bvlSem_do_app op xs s1', 'closSem_do_app op xs s1'),
  ],
  ('clos_to_bvlProof', 'do_app_err'): [
    ('bvlSem_do_app op xs s1', 'closSem_do_app op xs s1'),
  ],
  ('clos_to_bvlProof', 'compile_exps_correct'): [
    # s2 is what the closSem evaluate gives back, so the code
    # and the clock read off it are closSem's
    ('bvlSem_state_code s2', 'closSem_state_code s2'),
    ('bvlSem_state_code s2', 'closSem_state_code s2'),
    ('bvlSem_state_code s2', 'closSem_state_code s2'),
    ('bvlSem_state_code s2', 'closSem_state_code s2'),
    ('bvlSem_state_clock s2', 'closSem_state_clock s2'),
    ('bvlSem_state_clock s2', 'closSem_state_clock s2'),
    ('bvlSem_evaluate (xs,env,s1)', 'closSem_evaluate (xs,env,s1)'),
  ],
  ('clos_to_bvlProof', 'v_rel_IMP_v_to_bytes'): [
    ('bvlSem_v_to_bytes x', 'closSem_v_to_bytes x'),
  ],
  ('clos_to_bvlProof', 'v_rel_IMP_v_to_words'): [
    ('bvlSem_v_to_words x', 'closSem_v_to_words x'),
  ],
  # compile_exps takes the closLang expressions es1 and the
  # auxiliary closLang functions aux1 to the bvl es2 and aux2, so
  # the labels of the two on the left of the inclusion are bvl's
  # and the two on the right stay closLang's, which is what an
  # unqualified get_code_labels resolves to
  ('clos_to_bvlProof', 'compile_exps_code_labels'): [
    ('MAP closProps_get_code_labels es2',
     'MAP bvlProps_get_code_labels es2'),
    ('MAP (closProps_get_code_labels o SND o SND) aux2',
     'MAP (bvlProps_get_code_labels o SND o SND) aux2'),
  ],
  ('clos_to_bvlProof', 'compile_prog_code_labels'): [
    ('MAP (closProps_get_code_labels o SND o SND)\n'
     '                   (clos_to_bvl_compile_prog max_app prog)',
     'MAP (bvlProps_get_code_labels o SND o SND)\n'
     '                   (clos_to_bvl_compile_prog max_app prog)'),
  ],
  ('data_to_word_gcProof', 'word_ml_inv_get_var_IMP'): [
    ('wordSem_get_var n (wordSem_state_locals s)',
     'dataSem_get_var n (dataSem_state_locals s)'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
  ],
  ('data_to_word_gcProof', 'word_ml_inv_get_vars_IMP'): [
    ('wordSem_get_vars n (wordSem_state_locals s)',
     'dataSem_get_vars n (dataSem_state_locals s)'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
    ('wordSem_state_locals s', 'dataSem_state_locals s'),
  ],
  ('data_to_word_gcProof', 'state_rel_call_env_push_opt'): [
    ('wordSem_call_env xs ss (wordSem_push_env x (IS_SOME opt) '
     '(wordSem_dec_clock s))',
     'dataSem_call_env xs ss (dataSem_push_env x (IS_SOME opt) '
     '(dataSem_dec_clock s))'),
  ],
  ('data_to_word_gcProof', 'state_rel_call_env_push'): [
    ('wordSem_call_env xs ss (wordSem_push_env x F (wordSem_dec_clock s))',
     'dataSem_call_env xs ss (dataSem_push_env x F (dataSem_dec_clock s))'),
  ],
  ('data_to_word_gcProof', 'state_rel_call_env_push_env'): [
    ('wordSem_call_env xs ss (wordSem_push_env x (IS_SOME opt) '
     '(wordSem_dec_clock s))',
     'dataSem_call_env xs ss (dataSem_push_env x (IS_SOME opt) '
     '(dataSem_dec_clock s))'),
  ],
  ('data_to_word_gcProof', 'state_rel_IMP_Number_arg'): [
    ('wordSem_call_env xs ss s', 'dataSem_call_env xs ss s'),
    ('wordSem_call_env (APPEND xs [dataSem_Number (&n)]) ss s',
     'dataSem_call_env (APPEND xs [dataSem_Number (&n)]) ss s'),
  ],
  ('data_to_word_gcProof', 'find_code_thm'): [
    ('wordSem_find_code dest x (dataSem_state_code s) fs',
     'dataSem_find_code dest x (dataSem_state_code s) fs'),
    ('wordSem_call_env q ss (wordSem_dec_clock s)',
     'dataSem_call_env q ss (dataSem_dec_clock s)'),
  ],
  ('data_to_word_gcProof', 'find_code_thm_ret'): [
    ('wordSem_find_code dest xs (dataSem_state_code s) fs',
     'dataSem_find_code dest xs (dataSem_state_code s) fs'),
    ('wordSem_call_env ys ss (wordSem_push_env x F (wordSem_dec_clock s))',
     'dataSem_call_env ys ss (dataSem_push_env x F (dataSem_dec_clock s))'),
  ],
  ('data_to_word_gcProof', 'find_code_thm_handler'): [
    ('wordSem_find_code dest xs (dataSem_state_code s) fs',
     'dataSem_find_code dest xs (dataSem_state_code s) fs'),
    ('wordSem_call_env ys ss (wordSem_push_env x T (wordSem_dec_clock s))',
     'dataSem_call_env ys ss (dataSem_push_env x T (dataSem_dec_clock s))'),
  ],
  ('data_to_word_gcProof', 'state_rel_call_env'): [
    ('wordSem_call_env q ss (wordSem_dec_clock s)',
     'dataSem_call_env q ss (dataSem_dec_clock s)'),
  ],
  # the argument of a LabAsm is an asm_with_lab of labLang, and
  # the asm beside it in the same statement is an asm of asm: both
  # Jumps take one argument and both JumpCmps take four, so
  # nothing but the place says which is which
  # word_to_stackProof relates a state of wordSem, which it calls
  # s, to one of stackSem, which it calls t, and the two
  # semantics have set_var, get_var, mem_store, get_fp_var,
  # set_fp_var and dec_clock each: the place is what says which
  # of the two a statement means, and the port reads both as
  # stackSem's
  ('word_to_stackProof', 'state_rel_set_var'): [
    ('(stackSem_set_var (2 * x) v s)',
     '(wordSem_set_var (2 * x) v s)'),
  ],
  ('word_to_stackProof', "state_rel_set_var'"): [
    ('(stackSem_set_var y v s)', '(wordSem_set_var y v s)'),
  ],
  ('word_to_stackProof', 'state_rel_set_var2'): [
    ('(stackSem_set_var (2 * x) v s)',
     '(wordSem_set_var (2 * x) v s)'),
  ],
  ('word_to_stackProof', 'state_rel_mem_store'): [
    ('stackSem_mem_store a b s = SOME s',
     'wordSem_mem_store a b s = SOME s'),
  ],
  ('word_to_stackProof', 'state_rel_get_fp_var'): [
    ('stackSem_get_fp_var n s = stackSem_get_fp_var n t',
     'wordSem_get_fp_var n s = stackSem_get_fp_var n t'),
  ],
  ('word_to_stackProof', 'state_rel_set_fp_var'): [
    ('(stackSem_set_fp_var n v s)', '(wordSem_set_fp_var n v s)'),
  ],
  ('word_to_stackProof', 'state_rel_dec_clock'): [
    ('(stackSem_dec_clock s)', '(wordSem_dec_clock s)'),
  ],
  ('word_to_stackProof', "state_rel_get_var_imp'"): [
    ('stackSem_get_var n s = SOME v',
     'wordSem_get_var n s = SOME v'),
  ],
  ('word_to_stackProof', 'wRegWrite1_thm1'): [
    ('(stackSem_set_var (2 * m) v s)',
     '(wordSem_set_var (2 * m) v s)'),
  ],
  ('word_to_stackProof', 'wRegWrite1_thm1_weak'): [
    ('(stackSem_set_var (2 * m) v s)',
     '(wordSem_set_var (2 * m) v s)'),
  ],
  ('word_to_stackProof', 'wRegWrite1_thm2'): [
    ("(stackSem_set_var 0 v' (stackSem_set_var (2 * m) v s))",
     "(wordSem_set_var 0 v' (wordSem_set_var (2 * m) v s))"),
  ],
  ('word_to_stackProof', 'wRegWrite2_thm1'): [
    ('(stackSem_set_var (2 * m) v s)',
     '(wordSem_set_var (2 * m) v s)'),
  ],
  ('word_to_stackProof', 'state_rel_set_store'): [
    ('(stackSem_set_store v x s)', '(wordSem_set_store v x s)'),
  ],
  ('word_to_stackProof', 'gc_state_rel'): [
    ('stackSem_gc (s1:(' + chr(39) + 'a,num#' + chr(39) + 'c,' + chr(39) + 'ffi)wordSem_state)',
     'wordSem_gc (s1:(' + chr(39) + 'a,num#' + chr(39) + 'c,' + chr(39) + 'ffi)wordSem_state)'),
  ],
  # the first extract_labels of this one is on the program of
  # wordLang that the pass reads and the second on the one of
  # stackLang it builds; the same of get_code_labels below
  ('word_to_stackProof', 'word_to_stack_lab_pres'): [
    ('stackProps_extract_labels p = stackProps_extract_labels',
     'wordConvs_extract_labels p = stackProps_extract_labels'),
  ],
  ('word_to_stackProof', 'word_to_stack_comp_code_labels'): [
    ('(stackProps_get_code_labels prog)',
     '(wordConvs_get_code_labels prog)'),
  ],
  ('word_to_stackProof', 'state_rel_set_store_0'): [
    ('(stackSem_set_store AllocSize w s5)',
     '(wordSem_set_store AllocSize w s5)'),
  ],
  ('word_to_stackProof', 'alloc_IMP_alloc'): [
    ('~(res = SOME stackSem_Error)', '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'alloc_IMP_alloc2'): [
    ('~(res = SOME stackSem_Error)', '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'share_load_lemma1'): [
    ('(op = word_Load \\/ op = asm_Load8',
     '(op = asm_Load \\/ op = asm_Load8'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'share_load_lemma2'): [
    ('(op = word_Load \\/ op = asm_Load8',
     '(op = asm_Load \\/ op = asm_Load8'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'share_store_lemma1'): [
    ('(op = word_Store \\/ op = asm_Store8',
     '(op = asm_Store \\/ op = asm_Store8'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'share_store_lemma2'): [
    ('(op = word_Store \\/ op = asm_Store8',
     '(op = asm_Store \\/ op = asm_Store8'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
  ],
  ('word_to_stackProof', 'wMoveSingle_thm'): [
    ('stackSem_get_var (x * 2) s = SOME v',
     'wordSem_get_var (x * 2) s = SOME v'),
    ('stackSem_set_var (y * 2) v s', 'wordSem_set_var (y * 2) v s'),
  ],
  ('word_to_stackProof', 'evaluate_wMoveAux_seqsem'): [
    ('stackSem_get_var (2 * i) s = SOME v',
     'wordSem_get_var (2 * i) s = SOME v'),
    ('IS_SOME (stackSem_get_vars (MAP ((*) 2 o THE)',
     'IS_SOME (wordSem_get_vars (MAP ((*) 2 o THE)'),
  ],
  ('word_to_stackProof', 'evaluate_wStackLoad_wReg1'): [
    ("stackSem_get_var r (s:('a,num#'c,'ffi)wordSem_state)",
     "wordSem_get_var r (s:('a,num#'c,'ffi)wordSem_state)"),
  ],
  ('word_to_stackProof', 'evaluate_wStackLoad_wReg2'): [
    ("stackSem_get_var r (s:('a,num#'c,'ffi)wordSem_state)",
     "wordSem_get_var r (s:('a,num#'c,'ffi)wordSem_state)"),
  ],
  ('word_to_stackProof', 'evaluate_wStackStore_wReg1_new'): [
    ('(stackSem_set_var r c s)', '(wordSem_set_var r c s)'),
  ],
  ('word_to_stackProof', 'evaluate_wStackStore_wReg2_new'): [
    ('(stackSem_set_var r c s)', '(wordSem_set_var r c s)'),
  ],
  # the first extract_labels of these two is on the programs of
  # wordLang that the pass is given and the second on the ones
  # of stackLang it gives back
  ('word_to_stackProof', 'compile_word_to_stack_lab_pres'): [
    ('ALL (\\(l,m,e). ALL (\\(l1,l2). (l1 = l) /\\ (~(l2 = 0))'
     ' /\\ (~(l2 = 1))) (stackProps_extract_labels e)'
     ' /\\ ALL_DISTINCT (stackProps_extract_labels e)) p',
     'ALL (\\(l,m,e). ALL (\\(l1,l2). (l1 = l) /\\ (~(l2 = 0))'
     ' /\\ (~(l2 = 1))) (wordConvs_extract_labels e)'
     ' /\\ ALL_DISTINCT (wordConvs_extract_labels e)) p'),
  ],
  ('word_to_stackProof', 'compile_word_to_stack_code_labels'): [
    ('(stackProps_get_code_labels pp)',
     '(wordConvs_get_code_labels pp)'),
  ],
  # the get_var and the get_vars that read the locals of a
  # dataSem state are dataSem's; the ones beside them in the
  # same statement read a state of wordSem and are wordSem's,
  # and both take two arguments
  ('data_to_word_bignumProof', 'evaluate_AddNumSize'): [
    ('wordSem_get_var src (dataSem_state_locals s)',
     'dataSem_get_var src (dataSem_state_locals s)'),
  ],
  ('data_to_word_bignumProof', 'AnyHeader_thm'): [
    ('wordSem_get_var r (dataSem_state_locals s)',
     'dataSem_get_var r (dataSem_state_locals s)'),
  ],
  ('data_to_word_bignumProof', 'state_rel_IMP_num_size_limit'): [
    ('wordSem_get_var k (dataSem_state_locals s)',
     'dataSem_get_var k (dataSem_state_locals s)'),
  ],
  ('data_to_word_bignumProof', 'AnyArith_thm'): [
    ('wordSem_get_vars [0; 1; 2] (dataSem_state_locals s)',
     'dataSem_get_vars [0; 1; 2] (dataSem_state_locals s)'),
  ],
  ('data_to_word_bignumProof', 'eval_Call_Arith_max_stack_NONE'): [
    ('wordSem_get_vars [a1; a2] (dataSem_state_locals s)',
     'dataSem_get_vars [a1; a2] (dataSem_state_locals s)'),
  ],
  ('data_to_word_bignumProof', 'eval_Call_Arith'): [
    ('wordSem_get_vars [a1; a2] (dataSem_state_locals s)',
     'dataSem_get_vars [a1; a2] (dataSem_state_locals s)'),
  ],
  # the t that state_rel relates the stackSem state s to is a
  # labSem state, and the two semantics have dec_clock each
  ('stack_to_labProof', 'state_rel_dec_clock'): [
    ('(stackSem_dec_clock s) (stackSem_dec_clock t)',
     '(stackSem_dec_clock s) (labSem_dec_clock t)'),
  ],
  # and the evaluate and the dec_clock of compile_jump_correct
  # are labSem's, on the s of that statement
  # the evaluate of a labSem state is labSem's, and the result
  # that the stackSem evaluate of the program gives back is
  # stackSem's: this file is about the two semantics at once and
  # writes the name of each of them for both
  # the word_cmp of the result compares two words, which is asm's
  # and gives a bool; the one of the left hand side compares two
  # word_locs, which is wordSem's and gives an option
  # source_to_flatProof relates the source semantics to flatSem,
  # and writes one name for both: the first of each pair is
  # semanticPrimitives' (or evaluate's) and the second flatSem's
  ('source_to_flatProof', 'lookup_build_rec_env_lem'): [
    ('(fn,flatSem_Recclosure cl_env funs' + chr(39) + ' fn)',
     '(fn,semanticPrimitives_Recclosure cl_env funs' + chr(39) + ' fn)'),
  ],
  ('source_to_flatProof', 'invariant_dec_clock'): [
    ('(flatSem_dec_clock st1)', '(evaluate_dec_clock st1)'),
  ],
  ('source_to_flatProof', 'v_rel_Bool_eqn'): [
    ('genv (flatSem_Boolv b) v', 'genv (semanticPrimitives_Boolv b) v'),
  ],
  ('source_to_flatProof', 'do_eval'): [
    ('flatSem_do_eval vs (semanticPrimitives_state_eval_state s)',
     'semanticPrimitives_do_eval vs'
     ' (semanticPrimitives_state_eval_state s)'),
  ],
  # clos_to_bvlProof relates a value of closSem to one of bvlSem,
  # and writes one name for both: the first of each pair is
  # closSem's and the second bvlSem's
  ('clos_to_bvlProof', 'v_to_list'): [
    ('bvlSem_v_to_list v = SOME l', 'closSem_v_to_list v = SOME l'),
  ],
  ('clos_to_bvlProof', 'list_to_v_v_rel'): [
    ('code (bvlSem_list_to_v xs)', 'code (closSem_list_to_v xs)'),
  ],
  ('clos_to_bvlProof', 'v_rel_IMP_v_to_words_lemma'): [
    ('(bvlSem_v_to_list x = SOME (MAP bvlSem_Word64 ns))',
     '(closSem_v_to_list x = SOME (MAP closSem_Word64 ns))'),
  ],
  ('clos_to_bvlProof', 'v_rel_IMP_v_to_bytes_lemma'): [
    ('(bvlSem_v_to_list x = SOME (MAP (bvlSem_Number o (&) o'
     ' (w2n:word8->num)) ns))',
     '(closSem_v_to_list x = SOME (MAP (closSem_Number o (&) o'
     ' (w2n:word8->num)) ns))'),
  ],
  # and the thunk that the closSem refs hold is closSem's
  ('clos_to_bvlProof', 'rel_dest_thunk'): [
    ('bvlSem_dest_thunk [h] (closSem_state_refs s) = bvlSem_IsThunk m r1',
     'closSem_dest_thunk [h] (closSem_state_refs s) ='
     ' closSem_IsThunk m r1'),
  ],
  ('clos_to_bvlProof', 'rel_dest_thunk_NotThunk'): [
    ('bvlSem_dest_thunk [h] (closSem_state_refs s) = bvlSem_NotThunk',
     'closSem_dest_thunk [h] (closSem_state_refs s) ='
     ' closSem_NotThunk'),
  ],
  # flat_to_closProof relates a value of flatSem to one of
  # closSem, and writes one name for both: the first of each pair
  # is flatSem's and the second closSem's
  ('flat_to_closProof', 'IMP_v_rel_to_list'): [
    ('(flatSem_list_to_v xs) (flatSem_list_to_v ys)',
     '(flatSem_list_to_v xs) (closSem_list_to_v ys)'),
  ],
  ('flat_to_closProof', 'v_rel_Boolv'): [
    ('(v = flatSem_Boolv b)', '(v = closSem_Boolv b)'),
  ],
  ('flat_to_closProof', 'v_rel_v_to_char_list'): [
    ('flatSem_v_to_list y = SOME', 'closSem_v_to_list y = SOME'),
  ],
  ('flat_to_closProof', 'rel_update_thunk'): [
    ('flatSem_update_thunk [closSem_RefPtr v ptr]',
     'closSem_update_thunk [closSem_RefPtr v ptr]'),
  ],
  # the store of a flatSem state holds the store_v of
  # semanticPrimitives, where the refs of a closSem state hold
  # closSem's own ref
  ('flat_to_closProof', 'lookup_thunk'): [
    ('SOME (closSem_Thunk m v)', 'SOME (semanticPrimitives_Thunk m v)'),
  ],
  # SmartCons builds a closLang expression, so the globals it
  # sets are the ones closProps counts
  ('flat_to_closProof', 'set_globals_SmartCons'): [
    ('flatProps_set_globals (SmartCons t tag xs) ='
     ' flatProps_elist_globals xs',
     'closProps_set_globals (SmartCons t tag xs) ='
     ' closProps_elist_globals xs'),
  ],
  ('flat_to_closProof', 'elist_globals_empty'): [
    ('flatProps_set_globals e = EMPTY_BAG',
     'closProps_set_globals e = EMPTY_BAG'),
  ],
  # data_to_bvi_v takes a value of dataSem to one of bvlSem, so
  # what it is equal to is bvlSem's and what it is applied to is
  # dataSem's; the same for the refs and the states beside them
  ('bvi_to_dataProof', 'data_to_bvi_v_eq'): [
    ('data_to_bvi_v v = dataSem_Number i', 'data_to_bvi_v v = bvlSem_Number i'),
    ('data_to_bvi_v v = dataSem_Word64 w', 'data_to_bvi_v v = bvlSem_Word64 w'),
    ('data_to_bvi_v v = dataSem_CodePtr p',
     'data_to_bvi_v v = bvlSem_CodePtr p'),
    ('data_to_bvi_v v = dataSem_RefPtr b r',
     'data_to_bvi_v v = bvlSem_RefPtr b r'),
  ],
  ('bvi_to_dataProof', 'state_rel_dest_thunk'): [
    ('dataSem_dest_thunk (data_to_bvi_v z)',
     'bvlSem_dest_thunk (data_to_bvi_v z)'),
    ('= dataSem_IsThunk ev v ==>', '= bvlSem_IsThunk ev v ==>'),
  ],
  ('bvi_to_dataProof', 'data_to_bvi_do_eq'): [
    ('dataSem_do_eq r (data_to_bvi_v v1)',
     'bvlSem_do_eq r (data_to_bvi_v v1)'),
    ('dataSem_do_eq_list r (MAP data_to_bvi_v l1)',
     'bvlSem_do_eq_list r (MAP data_to_bvi_v l1)'),
  ],
  ('bvi_to_dataProof', 'state_rel_do_app_FFI_err'): [
    ('dataSem_do_app (clos_FFI i) (MAP data_to_bvi_v z) r',
     'bviSem_do_app (clos_FFI i) (MAP data_to_bvi_v z) r'),
  ],
  ('bvi_to_dataProof', 'compile_part_evaluate'): [
    ('dataSem_evaluate ([bvi_Call 0 (SOME start) [] NONE],[],s1)',
     'bviSem_evaluate ([bvi_Call 0 (SOME start) [] NONE],[],s1)'),
    ('dataSem_evaluate ((bvi_Call NONE (SOME start) [] NONE),t1)',
     'dataSem_evaluate ((data_Call NONE (SOME start) [] NONE),t1)'),
  ],
  # the labels of what the pass reads are bviProps' and of what it
  # writes dataProps'
  ('bvi_to_dataProof', 'get_code_labels_compile'): [
    ('MAP dataProps_get_code_labels e',
     'MAP bviProps_get_code_labels e'),
  ],
  ('bvi_to_dataProof', 'compile_prog_good_code_labels'): [
    ('dataProps_good_code_labels p elabs ==>',
     'bviProps_good_code_labels p elabs ==>'),
  ],
  # compile_pat gives a flatLang pattern and takes one of ast,
  # so the two pat_bindings of this are of different languages
  ('source_to_flatProof', 'pat_bindings_compile_pat'): [
    ('= flat_pat_bindings p', '= ast_pat_bindings p'),
  ],
  ('wordProps', 'word_cmp_Word_Word'): [
    ("SOME (wordSem_word_cmp cmp c c')",
     "SOME (asm_word_cmp cmp c c')"),
  ],
  ('stack_to_labProof', 'flatten_correct'): [
    ('~(r = SOME targetSem_Error)', '~(r = SOME stackSem_Error)'),
    ('stackSem_evaluate (labSem_state_clock_fupd',
     'labSem_evaluate (labSem_state_clock_fupd'),
    ('stackSem_evaluate (labSem_state_clock_fupd',
     'labSem_evaluate (labSem_state_clock_fupd'),
    ('stackSem_evaluate (labSem_state_clock_fupd',
     'labSem_evaluate (labSem_state_clock_fupd'),
  ],
  ('stack_to_labProof', 'flatten_call_correct'): [
    ('~(res = SOME targetSem_Error)',
     '~(res = SOME stackSem_Error)'),
    ('~(res = SOME targetSem_TimeOut) ==>',
     '~(res = SOME stackSem_TimeOut) ==>'),
    ('(?w. res = SOME (targetSem_Halt (word_Word w)))',
     '(?w. res = SOME (stackSem_Halt (word_Word w)))'),
    ('(SOME (targetSem_Halt (word_Word (n2w 0))),t)',
     '(SOME (stackSem_Halt (word_Word (n2w 0))),t)'),
    ('stackSem_evaluate (labSem_state_clock_fupd',
     'labSem_evaluate (labSem_state_clock_fupd'),
    ('(!w. res = SOME (targetSem_Halt w) ==>',
     '(!w. res = SOME (stackSem_Halt w) ==>'),
    ('(res = SOME targetSem_TimeOut ==> r2 = targetSem_TimeOut)',
     '(res = SOME stackSem_TimeOut ==> r2 = targetSem_TimeOut)'),
  ],
  ('stack_to_labProof', 'compile_jump_correct'): [
    ('stackSem_evaluate s = stackSem_evaluate (labSem_upd_pc pc'
     "' (stackSem_dec_clock s))",
     'labSem_evaluate s = labSem_evaluate (labSem_upd_pc pc'
     "' (labSem_dec_clock s))"),
  ],
  # s1 is a state of labSem and t1 one of asm, and the two have
  # arith_upd, fp_upd, regs and fp_regs each: the whole of
  # these two statements is the labSem side beside the asm one
  ('lab_to_targetProof', 'arith_upd_lemma'): [
    ('SOME (labSem_state_regs (labSem_arith_upd a t1) r)',
     'SOME (asm_state_regs (asmSem_arith_upd a t1) r)'),
  ],
  ('lab_to_targetProof', 'fp_upd_lemma'): [
    ('labSem_state_fp_regs (labSem_fp_upd f t1) r',
     'asm_state_fp_regs (asmSem_fp_upd f t1) r'),
    ('SOME (labSem_state_regs (labSem_fp_upd f t1) r)',
     'SOME (asm_state_regs (asmSem_fp_upd f t1) r)'),
  ],
  # the program that an evaluate of these reads is wordLang's,
  # where the one beside it in the same statement is the
  # stackLang program the pass builds; the res it says is not
  # an Error is wordSem's; the op of a ShareInst is an asm
  # memop; the semantics of the state the pass reads is
  # wordSem's, where stackSem's takes the start first; and the
  # Fail is the behaviour of ffi
  ('word_to_stackProof', 'evaluate_ShareInst_Load'): [
    ('stackSem_evaluate (word_',
     'wordSem_evaluate (word_'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
    ('(op = word_Load \\/ op = asm_Load8',
     '(op = asm_Load \\/ op = asm_Load8'),
    # s1 is what the wordSem evaluate gives back, so the
    # clock and the ffi read off it are wordSem's too
    ('stackSem_state_clock s1', 'wordSem_state_clock s1'),
    ('stackSem_state_ffi s1', 'wordSem_state_ffi s1'),
  ],
  ('word_to_stackProof', 'evaluate_ShareInst_Store'): [
    ('stackSem_evaluate (word_',
     'wordSem_evaluate (word_'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
    ('(op = word_Store \\/ op = asm_Store8',
     '(op = asm_Store \\/ op = asm_Store8'),
    # s1 is what the wordSem evaluate gives back, so the
    # clock and the ffi read off it are wordSem's too
    ('stackSem_state_clock s1', 'wordSem_state_clock s1'),
    ('stackSem_state_ffi s1', 'wordSem_state_ffi s1'),
  ],
  ('word_to_stackProof', 'evaluate_ShareInst_correct_lemma'): [
    ('stackSem_evaluate (word_',
     'wordSem_evaluate (word_'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
    # s1 is what the wordSem evaluate gives back, so the
    # clock and the ffi read off it are wordSem's too
    ('stackSem_state_clock s1', 'wordSem_state_clock s1'),
    ('stackSem_state_ffi s1', 'wordSem_state_ffi s1'),
  ],
  ('word_to_stackProof', 'evaluate_ShareInst_Var_eq_Op_Add'): [
    ('stackSem_evaluate (word_',
     'wordSem_evaluate (word_'),
  ],
  ('word_to_stackProof', 'evaluate_cont_loop_handler'): [
    ('stackSem_evaluate (c,s) = (res,s1) /\\ stackSem_cont_loop res',
     'wordSem_evaluate (c,s) = (res,s1) /\\ wordSem_cont_loop res'),
  ],
  ('word_to_stackProof', 'comp_Call'): [
    ('stackSem_evaluate (word_',
     'wordSem_evaluate (word_'),
    ('~(res = SOME stackSem_Error)',
     '~(res = SOME wordSem_Error)'),
    # s1 is what the wordSem evaluate gives back, so the
    # clock and the ffi read off it are wordSem's too
    ('stackSem_state_clock s1', 'wordSem_state_clock s1'),
    ('stackSem_state_ffi s1', 'wordSem_state_ffi s1'),
    ('stackSem_state_ffi s1', 'wordSem_state_ffi s1'),
  ],
  ('word_to_stackProof', 'evaluate_wInst'): [
    ('stackSem_inst i s = SOME s',
     'wordSem_inst i s = SOME s'),
  ],
  ('word_to_stackProof', 'state_rel_IMP_semantics'): [
    ('~(stackSem_semantics s (start:num) = ffi_Fail)',
     '~(wordSem_semantics s (start:num) = ffi_Fail)'),
    ('{stackSem_semantics s start}',
     '{wordSem_semantics s start}'),
  ],
  ("word_to_stackProof", "state_rel_IMP_semantics'"): [
    ('~(stackSem_semantics s (start:num) = ffi_Fail)',
     '~(wordSem_semantics s (start:num) = ffi_Fail)'),
    ('stackSem_semantics start t = stackSem_semantics s start',
     'stackSem_semantics start t = wordSem_semantics s start'),
  ],
  ('word_to_stackProof', 'compile_semantics'): [
    ('~(stackSem_semantics (word_to_stackProof_make_init asm_conf k t (fromAList code) coracle) start = ffi_Fail)',
     '~(wordSem_semantics (word_to_stackProof_make_init asm_conf k t (fromAList code) coracle) start = ffi_Fail)'),
    ('{stackSem_semantics (word_to_stackProof_make_init asm_conf k t (fromAList code) coracle) start}',
     '{wordSem_semantics (word_to_stackProof_make_init asm_conf k t (fromAList code) coracle) start}'),
  ],
  # a field read of an application takes its record from what
  # the constant gives, which tools/recres.txt says and does
  # not for these three
  ('clos_to_bvlProof', 'initial_state_with_clock'): [
    ('(state_clock_fupd (K (state_clock',
     '(closSem_state_clock_fupd (K (closSem_state_clock'),
  ],
  ('bviProps', 'evaluate_add_to_clock_io_events_mono'): [
    ('ffi_state_io_events (state_ffi (SND (bviSem_evaluate (exps,env,s))))',
     'ffi_state_io_events (bviSem_state_ffi (SND (bviSem_evaluate (exps,env,s))))'),
    ('ffi_state_io_events (state_ffi (SND (bviSem_evaluate (exps,env,bviProps_inc_clock extra s))))',
     'ffi_state_io_events (bviSem_state_ffi (SND (bviSem_evaluate (exps,env,bviProps_inc_clock extra s))))'),
  ],
  # data_to_bvi_v takes a value of dataSem to one of bvlSem,
  # and the two have Unit, Boolv, Number, Word64, v_to_list,
  # v_to_bytes and v_to_words: the side of the equation is
  # all that says which is which
  ('bvi_to_dataProof', 'data_to_bvi_v_Unit'): [
    ('data_to_bvi_v dataSem_Unit = dataSem_Unit',
     'data_to_bvi_v dataSem_Unit = bvlSem_Unit'),
  ],
  ('bvi_to_dataProof', 'data_to_bvi_v_Boolv'): [
    ('(dataSem_Boolv b) = (dataSem_Boolv b)',
     '(dataSem_Boolv b) = (bvlSem_Boolv b)'),
  ],
  ('bvi_to_dataProof', 'data_to_bvi_number_eq'): [
    ('= MAP (dataSem_Number o (&) o w2n) ns',
     '= MAP (bvlSem_Number o (&) o w2n) ns'),
  ],
  ('bvi_to_dataProof', 'data_to_bvi_word_eq'): [
    ('= MAP dataSem_Word64 ns',
     '= MAP bvlSem_Word64 ns'),
  ],
  ('bvi_to_dataProof', 'isBool_eq'): [
    ('(dataSem_Boolv b = data_to_bvi_v z)',
     '(bvlSem_Boolv b = data_to_bvi_v z)'),
  ],
  ('bvi_to_dataProof', 'v_to_list_eq'): [
    ('dataSem_v_to_list (data_to_bvi_v x)',
     'bvlSem_v_to_list (data_to_bvi_v x)'),
  ],
  ('bvi_to_dataProof', 'v_to_bytes_eq'): [
    ('dataSem_v_to_bytes (data_to_bvi_v x)',
     'bvlSem_v_to_bytes (data_to_bvi_v x)'),
  ],
  ('bvi_to_dataProof', 'v_to_words_eq'): [
    ('dataSem_v_to_words (data_to_bvi_v x)',
     'bvlSem_v_to_words (data_to_bvi_v x)'),
  ],
  # v_rel relates a value of semanticPrimitives to one of
  # flatSem, and the two have do_eq, v_to_list,
  # v_to_char_list, vs_to_string, list_to_v, check_type,
  # Boolv and the exception values each: the first of the
  # pair is semanticPrimitives' and the second flatSem's
  ('source_to_flatProof', 'do_eq'): [
    ('flatSem_do_eq v1 v2 = r',
     'semanticPrimitives_do_eq v1 v2 = r'),
    ('flatSem_do_eq_list vs1 vs2 = r',
     'semanticPrimitives_do_eq_list vs1 vs2 = r'),
  ],
  ('source_to_flatProof', 'v_to_char_list'): [
    ('flatSem_v_to_char_list v1 = SOME vs1',
     'semanticPrimitives_v_to_char_list v1 = SOME vs1'),
  ],
  ('source_to_flatProof', 'v_to_list'): [
    ('flatSem_v_to_list v1 = SOME vs1',
     'semanticPrimitives_v_to_list v1 = SOME vs1'),
  ],
  ('source_to_flatProof', 'vs_to_string'): [
    ('flatSem_vs_to_string v1 = SOME s',
     'semanticPrimitives_vs_to_string v1 = SOME s'),
  ],
  ('source_to_flatProof', 'v_rel_lems'): [
    ('(flatSem_Boolv b) (flatSem_Boolv b)',
     '(semanticPrimitives_Boolv b) (flatSem_Boolv b)'),
    ('genv flatSem_div_exn_v flatSem_div_exn_v',
     'genv semanticPrimitives_div_exn_v flatSem_div_exn_v'),
    ('genv flatSem_chr_exn_v flatSem_chr_exn_v',
     'genv semanticPrimitives_chr_exn_v flatSem_chr_exn_v'),
    ('genv flatSem_bind_exn_v flatSem_bind_exn_v',
     'genv semanticPrimitives_bind_exn_v flatSem_bind_exn_v'),
  ],
  ('source_to_flatProof', 'list_to_v_v_rel'): [
    ('(flatSem_list_to_v xs)',
     '(semanticPrimitives_list_to_v xs)'),
  ],
  ('source_to_flatProof', 'v_rel_check_type'): [
    ('flatSem_check_type ty v1',
     'semanticPrimitives_check_type ty v1'),
  ],
  # the first do_test of this one reads the values of
  # semanticPrimitives and the second the ones of flatSem
  ('source_to_flatProof', 'do_test_lemma'): [
    ('flatSem_do_test test ty v1 v2',
     'semanticPrimitives_do_test test ty v1 v2'),
  ],
  # the first evaluate of these two is bvlSem's, on the program
  # the pass reads, and the second bviSem's
  ('bvl_to_bviProof', 'compile_single_evaluate'): [
    ('bviSem_evaluate ([bvl_Call 0 (SOME start) []],[],s1)',
     'bvlSem_evaluate ([bvl_Call 0 (SOME start) []],[],s1)'),
  ],
  ('bvl_to_bviProof', 'compile_prog_evaluate'): [
    ('bviSem_evaluate ([bvl_Call 0 (SOME start) []],[],',
     'bvlSem_evaluate ([bvl_Call 0 (SOME start) []],[],'),
    # and the initial_state the bvlSem evaluate runs in is
    # bvlSem's too; the prog without the prime tells them apart
    ('bviSem_initial_state ffi0 (fromAList prog) co',
     'bvlSem_initial_state ffi0 (fromAList prog) co'),
  ],
  # the get_code_labels of the code the pass gives is bviProps',
  # the one of the program it is given bvlProps'
  ('bvl_to_bviProof', 'compile_exps_get_code_labels'): [
    ('IMAGE (\\k. bvl_num_stubs + (k * bvl_to_bvi_namespaces)) (UNIONS (set_of_list (MAP bviProps_get_code_labels xs)))',
     'IMAGE (\\k. bvl_num_stubs + (k * bvl_to_bvi_namespaces)) (UNIONS (set_of_list (MAP bvlProps_get_code_labels xs)))'),
  ],
  ('bvl_to_bviProof', 'compile_single_get_code_labels'): [
    ('(bviProps_get_code_labels (SND (SND p)))',
     '(bvlProps_get_code_labels (SND (SND p)))'),
  ],
  ('bvl_to_bviProof', 'compile_list_get_code_labels'): [
    ('(MAP (bviProps_get_code_labels o SND o SND) p)',
     '(MAP (bvlProps_get_code_labels o SND o SND) p)'),
  ],
  ('bvl_to_bviProof', 'compile_prog_get_code_labels'): [
    ('(MAP (bviProps_get_code_labels o SND o SND) p)',
     '(MAP (bvlProps_get_code_labels o SND o SND) p)'),
  ],
  ('bvl_to_bviProof', 'compile_get_code_labels'): [
    ('(UNIONS (set_of_list (MAP (bviProps_get_code_labels o SND o SND) prog)))',
     '(UNIONS (set_of_list (MAP (bvlProps_get_code_labels o SND o SND) prog)))'),
  ],
  # both evaluates of this one are bvlSem's, as the equation
  # between them says; the source qualifies only the first
  ('bvl_to_bviProof', 'bEval_bVarBound'): [
    ('bviSem_evaluate (xs,vs,s)',
     'bvlSem_evaluate (xs,vs,s)'),
  ],
  # v_rel relates a value of closSem to one of bvlSem and
  # ref_rel a ref of closSem to one of bvlSem, and the two
  # have Unit, Boolv, ValueArray, Thunk and ByteArray
  ('clos_to_bvlProof', 'v_rel_Unit'): [
    ('code bvlSem_Unit y <=> (y = bvlSem_Unit)',
     'code closSem_Unit y <=> (y = bvlSem_Unit)'),
    ('code x bvlSem_Unit <=> (x = bvlSem_Unit)',
     'code x bvlSem_Unit <=> (x = closSem_Unit)'),
  ],
  ('clos_to_bvlProof', 'v_rel_Boolv'): [
    ('code (bvlSem_Boolv b) y <=> (y = bvlSem_Boolv b)',
     'code (closSem_Boolv b) y <=> (y = bvlSem_Boolv b)'),
    ('code x (bvlSem_Boolv b) <=> (x = bvlSem_Boolv b)',
     'code x (bvlSem_Boolv b) <=> (x = closSem_Boolv b)'),
  ],
  ('clos_to_bvlProof', 'ref_rel_simp'): [
    ('(?ws. y = closSem_ValueArray ws',
     '(?ws. y = bvlSem_ValueArray ws'),
    ('(?w. y = closSem_Thunk m w',
     '(?w. y = bvlSem_Thunk m w'),
    ('y = closSem_ByteArray F bs',
     'y = bvlSem_ByteArray F bs'),
  ],
  # add_eval_state gives a state of semanticPrimitives
  ('backendProof', 'add_eval_state_ffi'): [
    ('labSem_state_ffi (add_eval_state opt_ev s0) = labSem_state_ffi s0',
     'semanticPrimitives_state_ffi (add_eval_state opt_ev s0) = semanticPrimitives_state_ffi s0'),
  ],
  # the get_var, the set_var, the set_vars and the pop_env on
  # the dataSem side of a state_rel are dataSem's
  ('data_to_wordProof', 'state_rel_get_var_RefPtr_Loc'): [
    ('wordSem_get_var n (dataSem_state_locals s)',
     'dataSem_get_var n (dataSem_state_locals s)'),
  ],
  ('data_to_wordProof', 'data_compile_correct'): [
    ('(wordSem_set_var i v s1)',
     '(dataSem_set_var i v s1)'),
    # res1 is what the wordSem evaluate gives back, so its
    # TimeOut is wordSem's, not targetSem's machine_result
    ('SOME targetSem_TimeOut', 'SOME wordSem_TimeOut'),
  ],
  ('data_to_wordProof', 'state_rel_pop_env_set_vars_IMP'): [
    ('wordSem_pop_env s1 = SOME s2',
     'dataSem_pop_env s1 = SOME s2'),
    ('(wordSem_set_vars ns as s2)',
     '(dataSem_set_vars ns as s2)'),
  ],
  ('lab_to_targetProof', 'IMP_bytes_in_memory_Jump'): [
    ('lab_LabAsm (asm_Jump jtarget)',
     'lab_LabAsm (lab_Jump jtarget)'),
  ],
  ('lab_to_targetProof', 'IMP_bytes_in_memory_JumpCmp'): [
    ('lab_LabAsm (asm_JumpCmp cmp rr ri jtarget)',
     'lab_LabAsm (lab_JumpCmp cmp rr ri jtarget)'),
  ],
  ('lab_to_targetProof', 'IMP_bytes_in_memory_JumpCmp_1'): [
    ('lab_LabAsm (asm_JumpCmp cmp rr ri jtarget)',
     'lab_LabAsm (lab_JumpCmp cmp rr ri jtarget)'),
  ],
  # the second conjunct is about an asm_state, so its arith_upd
  # and its fp_regs are asmSem's and not labSem's
  ('lab_to_targetProof', 'arith_upd_fp_regs'): [
    ("labSem_state_fp_regs (labSem_arith_upd a (t:'a asm_state))"
     " = asm_state_fp_regs t",
     "asm_state_fp_regs (asmSem_arith_upd a (t:'a asm_state))"
     " = asm_state_fp_regs t"),
  ],
  # the word_cmp of the conclusion compares the registers of an
  # asm_state, which are words and not word_locs, so it is asm's
  # and gives back a bool
  ('lab_to_targetProof', 'word_cmp_lemma'): [
    ('(x = wordSem_word_cmp cmp (asm_state_regs t1 rr)'
     ' (labSem_reg_imm ri t1))',
     '(x = asm_word_cmp cmp (asmSem_read_reg rr t1)'
     ' (asmSem_reg_imm ri t1))'),
  ],
}


# DEF_PATCH: a spot of a definition that no rule can resolve,
# where writing the whole definition out (REPLACE) would hide
# what the port does with the rest of it.  The port raises where
# a patch does not apply, so a patch cannot go quietly stale.
DEF_PATCH = {
  ('ag32_target', 'ag32_encode_def'): [
    ("hol4_C LIST_BIND ag32_encode1", "(\\l. LIST_BIND l ag32_encode1)")],
  # the numerals compare as numbers: nothing but the type of the list
  # says so, and < is the one of strings here as well
  ('backend_cv', 'sort_canonize_def'): [
    ("sort_canonize ls =", "sort_canonize (ls:(num#num#num)list) =")],
  ('backend_cv', 'merge_tail_canonize_def'): [
    ("merge_tail_canonize b ls accl accr =",
     "merge_tail_canonize b (ls:(num#num#num)list) accl accr =")],
  ('backend_cv', 'mergesortN_tail_canonize_def'): [
    ("mergesortN_tail_canonize b n ls =",
     "mergesortN_tail_canonize b n (ls:(num#num#num)list) =")],
  # the two floats that HOL4 computes at 64 bits
  ('DoubleProg', 'posmin64_def'): [
    ("posmin64 =", "(posmin64:(52,11)float) =")],
  ('DoubleProg', 'poszero64_def'): [
    ("poszero64 =", "(poszero64:(52,11)float) =")],
  # (a t of its own, next to the list t)
  ('to_data_cv', 'compile_decs_alt_def'): [
    ('SOME (source_to_flat_Glob t i)', "SOME (source_to_flat_Glob t' i)"),
    ('(pv,source_to_flat_Glob t i)', "(pv,source_to_flat_Glob t' i)"),
    ('(Dtabbrev locs tvs tn t)', "(Dtabbrev locs tvs tn t')")],
  # the first expression is one of compute_syntax, and the second the
  # one that compute_exec makes of it
  ('compute_execProof', 'code_rel'): [
    ('((compute_exec_Var n):compute_exp)', '((compute_syntax_Var n):compute_exp)'),
    ('vars (compute_exec_Pair ', 'vars (compute_syntax_Pair '),
    ('vars (compute_exec_If ', 'vars (compute_syntax_If '),
    ('vars (compute_exec_App ', 'vars (compute_syntax_App '),
    ('vars (compute_exec_Binop ', 'vars (compute_syntax_Binop '),
  ],
  # a variable F in a pattern, which HOL Light reads as false
  ('cf', 'cf_fun_rec_def'): [("(\\(_,F). F)", "(\\(_,F'). F')")],
  # the variable that the choice binds has the name of the constant
  # that is defined
  ('setSpec', 'sub_def'): [("sub' (mem'", "setSpec_sub (mem'")],
  ('setSpec', 'union_def'): [("union' (mem'", "setSpec_union (mem'")],
  ('setSpec', 'power_def'): [("power' (mem'", "power (mem'")],
  ('setSpec', 'upair_def'): [("upair' (mem'", "upair (mem'")],
  # the source writes the update function of the field by its name
  ('basis_ffi', 'extract_fs_def'): [
    ("(numchars_fupd", "(IO_fs_numchars_fupd")],
  # the C of combinTheory, which HOL Light has no constant for
  # (THM_PATCH above)
  ('misc', 'UPDATE_LIST_def'): [
    ("FOLDL (hol4_C (UNCURRY UPDATE))",
     "FOLDL (\\s p. UNCURRY UPDATE p s)"),
  ],
  ('ag32_basis_ffiProof', 'extract_writes_def'): [
    ("MAP (hol4_C OPTION_BIND (extract_write fd)) oevents",
     "MAP (\\x. OPTION_BIND x (extract_write fd)) oevents"),
  ],
  # HOL4 writes Num (Num (ABS i)): the inner Num is integer's,
  # which takes an integer to a number, and the outer is
  # cfFFIType's, which takes a number to an FFI value.  One block
  # that means a name two ways is the one shape a resolution
  # round cannot answer -- its table says what a name means in a
  # block, and here it means both -- so it is said here
  ('cfHeapsBase', 'encode_int_def'): [
    ('cfFFIType_Num (cfFFIType_Num (abs i))',
     'cfFFIType_Num (num_of_int (abs i))'),
  ],
  # HOL4's record literal <| hash_tab_32 := (n,[]) |> is of the
  # type that run_ienc_state_32 takes, which is the record of an
  # initial state, ienc_state_32.  Both records have a field of
  # that name -- enc_state_32's holds the array and
  # ienc_state_32's its length and its initial value -- and HOL4
  # resolves the literal by the type that the application needs,
  # where the port takes the record that defined the field first
  ('monadic_enc32', 'enc_secs_32_aux_def'): [
    ('mk_enc_state_32 (n,[])', 'mk_ienc_state_32 (n,[])'),
  ],
  ('monadic_enc64', 'enc_secs_64_aux_def'): [
    ('mk_enc_state_64 (n,[])', 'mk_ienc_state_64 (n,[])'),
  ],
  # HOL4 writes the 2 of threshold_def as 2r and the two of this
  # one plainly, and lets the type of pow make them real; HOL
  # Light reads a numeral as a num unless the file says otherwise,
  # so the port writes what threshold_def's source says
  # HOL4's add_numeral_form makes a numeral of the type of the
  # rationals; HOL Light reads a numeral as a num and reaches the
  # type through the injection that hol4_numeral_form declares
  ('rat', 'rat_expn_def'): [
    ('(1:rat)', '(&1:rat)'),
  ],
  # HOL4's pred_set overloads * with CROSS and setSpec overloads
  # CROSS with its own product, so `x * y` of this file is the
  # product of two sets of the set theory.  The port writes an
  # overloaded infix out as an application of what it is
  # overloaded with, but not one of HOL Light's own infixes, and *
  # is one of those -- so these said the multiplication of two
  # numbers.  Four places in the file and none outside it
  # setSpec overloads the comma with its own pair, and HOL4
  # resolves which of the two a comma is by the type: the pair of
  # the set theory takes two elements of 'U, so the triple that
  # is_model takes -- a membership relation, an element and a
  # choice function -- is the tuple of HOL and not that pair.  The
  # port has no such resolution and wrote the set pair; this is
  # the only place of the file where it is wrong, because the
  # theorems about is_model write the triple themselves
  ('setSpec', 'is_model_def'): [
    ("is_model (setSpec_pair mem' (mem':'U->'U->bool)"
     " (setSpec_pair mem' (indset:'U) (ch:'U->'U)))",
     "is_model ((mem':'U->'U->bool),(indset:'U),(ch:'U->'U))"),
  ],
  # the empty set of this file is the one of the set theory
  # (HOL4 overloads the symbol with `empty ^mem`), which the port
  # writes everywhere else in the file and wrote as HOL Light's
  # own empty set here -- so tuple0 came out giving a predicate
  # where it gives an element of the set theory
  ('setSpec', 'tuple_def'): [
    ("(tuple0 (mem':'U->'U->bool) [] = {})",
     "(tuple0 (mem':'U->'U->bool) [] = setSpec_empty mem')"),
  ],
  ('setSpec', 'relspace_def'): [
    ("(power mem') (x * y)",
     "(power mem') (setSpec_product mem' x y)"),
  ],
  ('setSpec', 'abstract_def'): [
    ("(setSpec_sub mem' (dom * rng)",
     "(setSpec_sub mem' (setSpec_product mem' dom rng)"),
  ],
  ('setSpec', 'bigcross_def'): [
    ("(CONS a as) = a * (bigcross0",
     "(CONS a as) = setSpec_product mem' a (bigcross0"),
  ],
  ('binary_ieee', 'ULP_def'): [
    ('2 pow (if e', '(&2:real) pow (if e'),
    ('2 pow (INT_MAX', '(&2:real) pow (INT_MAX'),
  ],

  # full_make_init calls the make_init of four theories, and two
  # of them take four arguments: stack_namesProof's, whose first
  # argument is the reg_names of the configuration, and
  # stack_allocProof's, whose first is the data_to_word
  # configuration itself.  An arity cannot tell those two apart,
  # so the second one is said here (the CON_OF entry above does
  # the compiles and the prog_comps of the same definition)
  ('stack_to_labProof', 'full_make_init_def'): [
    ('(stack_namesProof_make_init data_conf',
     '(stack_allocProof_make_init data_conf'),
  ],
  # the word_list of this separating conjunction is misc's, which
  # says that a list of words lies in memory from an address on;
  # word_to_stack's cuts a bitmap into words and is what an
  # unqualified name resolves to
  ('stack_to_labProof', 'memory_assumption_def'): [
    ('word_to_stack_word_list bitmap_ptr',
     'misc_word_list bitmap_ptr'),
  ],
  # the Break and the Continue that evaluate gives back are the
  # result of stackSem, where the ones it matches on are the
  # program of stackLang: CON_BODY says that of a definition in
  # the match form, and this one is in the clause form
  ('stackSem', 'evaluate_def'): [
    ('(stack_Break n,s) = (SOME (stack_Break n),s))',
     '(stack_Break n,s) = (SOME (stackSem_Break n),s))'),
    ('(stack_Continue n,s) = (SOME (stack_Continue n),s))',
     '(stack_Continue n,s) = (SOME (stackSem_Continue n),s))'),
    ('| (SOME (stack_Break _),s) -> (SOME stackSem_Error,s)',
     '| (SOME (stackSem_Break _),s) -> (SOME stackSem_Error,s)'),
    ('| (SOME (stack_Continue _),s) -> (SOME stackSem_Error,s)',
     '| (SOME (stackSem_Continue _),s) -> (SOME stackSem_Error,s)'),
    # and the word_cmp of JumpLower is asm's, on two words,
    # where the one of If, which the source qualifies, is
    # wordSem's, on two values of word_loc
    ('if wordSem_word_cmp asm_Lower x y then',
     'if asm_word_cmp asm_Lower x y then'),
  ],
  # the first of these two reads the stamps that genv_c gives, so
  # it is the ctor_same_type of semanticPrimitives; the second
  # reads the keys, which are a pair, so it is flatSem's
  ('source_to_flatProof', 'genv_c_ok_def'): [
    ('(flatSem_ctor_same_type (SOME stamp1) (SOME stamp2) <=>',
     '(semanticPrimitives_ctor_same_type (SOME stamp1)'
     ' (SOME stamp2) <=>'),
  ],
  # the three prog_comps of this one are the three passes the
  # source overloads a name of its own for (stack_names,
  # stack_remove and stack_alloc), and here it writes the plain
  # name: the one that takes the register names is stack_names',
  # the one that takes the jump flag is stack_remove's, and the
  # bare one is stack_alloc's
  ('backendProof', 'backend_from_data_tuple_cc_def'): [
    ('(stack_alloc_prog_comp (stack_to_lab_config_reg_names',
     '(stack_names_prog_comp (stack_to_lab_config_reg_names'),
    ('(stack_alloc_prog_comp (stack_to_lab_config_jump',
     '(stack_remove_prog_comp (stack_to_lab_config_jump'),
  ],
  # the Jump inside the LabAsm of a line is labLang's, where the
  # JumpCmp, the LocValue and the Call of the clauses beside it
  # are read right: both Jumps take one argument
  ('lab_to_targetProof', 'line_encd_def'): [
    ('| lab_LabAsm (asm_Jump l) _ bytes len ->',
     '| lab_LabAsm (lab_Jump l) _ bytes len ->'),
  ],
  # the first argument of this v_rel is the value of
  # semanticPrimitives that the second, a value of flatSem, is
  # compiled to, and the two types have Conv, Closure,
  # Recclosure, Loc and Vectorv: nothing but the place says which
  # is which (the Litv of the first clause the port annotates,
  # which is what says the types of the relation)
  ('source_to_flatProof', 'v_rel'): [
    ("(flatSem_Conv (SOME cn) vs) (flatSem_Conv (SOME cn') vs')",
     "(semanticPrimitives_Conv (SOME cn) vs)"
     " (flatSem_Conv (SOME cn') vs')"),
    ("(flatSem_Conv NONE vs) (flatSem_Conv NONE vs')",
     "(semanticPrimitives_Conv NONE vs) (flatSem_Conv NONE vs')"),
    ('(flatSem_Closure (sem_env_v_fupd',
     '(semanticPrimitives_Closure (sem_env_v_fupd'),
    ('(flatSem_Recclosure (sem_env_v_fupd',
     '(semanticPrimitives_Recclosure (sem_env_v_fupd'),
    ('(flatSem_Recclosure env funs x)',
     '(semanticPrimitives_Recclosure env funs x)'),
    ('(flatSem_Loc b loc) (flatSem_Loc b (loc + 1))',
     '(semanticPrimitives_Loc b loc) (flatSem_Loc b (loc + 1))'),
    ("(flatSem_Vectorv vs) (flatSem_Vectorv vs')",
     "(semanticPrimitives_Vectorv vs) (flatSem_Vectorv vs')"),
  ],
  # the second argument of this v_rel is the value of closSem
  # that the first, a value of flatSem, is compiled to, and the
  # Word64 of a literal of ast and the one of a value of closSem
  # have one name: nothing but the place says which is which
  ('flat_to_closProof', 'v_rel'): [
    ('(ast_Word64 w)) /\\ (!f.', '(closSem_Word64 w)) /\\ (!f.'),
    ('(flatSem_Litv (ast_Float64 f)) (ast_Word64 f))',
     '(flatSem_Litv (ast_Float64 f)) (closSem_Word64 f))'),
  ],
  # the second argument of v_rel is the value of bvlSem that the
  # first, a value of closSem, is compiled to, and the two types
  # have Number, Word64, Block and RefPtr: nothing but the place
  # says which is which
  # the evaluate that this simulates is closSem's -- the one it
  # is simulated by the source qualifies, which is how HOL4 tells
  # the two apart here
  ('clos_to_bvlProof', 'eval_sim_def'): [
    ('bvlSem_evaluate (es1,[],closSem_initial_state',
     'closSem_evaluate (es1,[],closSem_initial_state'),
  ],
  ('clos_to_bvlProof', 'v_rel'): [
    ('(closSem_Number n) (closSem_Number n))',
     '(closSem_Number n) (bvlSem_Number n))'),
    ('(closSem_Word64 w) (closSem_Word64 w))',
     '(closSem_Word64 w) (bvlSem_Word64 w))'),
    ('(closSem_Block t xs) (closSem_Block (clos_tag_shift t) ys))',
     '(closSem_Block t xs) (bvlSem_Block (clos_tag_shift t) ys))'),
    ('(closSem_ByteVector bs) (closSem_RefPtr T p))',
     '(closSem_ByteVector bs) (bvlSem_RefPtr T p))'),
    ('(closSem_RefPtr b r1) (closSem_RefPtr b r2))',
     '(closSem_RefPtr b r1) (bvlSem_RefPtr b r2))'),
    ('(env,fvs) cl (closSem_Block closure_tag (CONS (bvlSem_CodePtr p)'
     ' (CONS (closSem_Number n) ys)))',
     '(env,fvs) cl (bvlSem_Block closure_tag (CONS (bvlSem_CodePtr p)'
     ' (CONS (bvlSem_Number n) ys)))'),
    ('code cl (closSem_Block closure_tag (CONS (bvlSem_CodePtr p)'
     ' (CONS (closSem_Number n) ys)))',
     'code cl (bvlSem_Block closure_tag (CONS (bvlSem_CodePtr p)'
     ' (CONS (bvlSem_Number n) ys)))'),
    ('(closSem_Block partial_app_tag', '(bvlSem_Block partial_app_tag'),
    ('(CONS (closSem_Number (&(num_args - 1 - LENGTH arg_env)))',
     '(CONS (bvlSem_Number (&(num_args - 1 - LENGTH arg_env)))'),
  ],
  # the opw that assign_WordOpW64 matches on, where the binop of
  # asm that each stands for is what its arms give: the three
  # names that the two types share are the patterns here
  ('data_to_word', 'assign_WordOpW64_def'): [
    ('| asm_Xor ->', '| backend_common_Xor ->'),
    ('| asm_Add -> asm_Add', '| backend_common_Add -> asm_Add'),
    ('| asm_Sub ->', '| backend_common_Sub ->'),
  ],
  # the mop of the ShMemOp arm is a memop of asm, where every
  # other Store of get_live is the one of a wordLang program
  ('word_alloc', 'get_live_def'): [
    ('mop = word_Store \\/', 'mop = asm_Store \\/'),
  ],
  # the op of a ShareInst is a memop of asm, where every other
  # Load and Store of the definition is the one of a wordLang
  # expression or program
  # the Load and the Store of `op = Load \/ op = Store' are asm's
  # memory operations, and the Store of the Inst that the same
  # block builds is wordLang's: one block, two meanings of Store,
  # which is the shape a resolution round cannot answer.  It
  # answers the Load, so only the Store is said here
  ('word_inst', 'inst_select_def'): [
    ('op = asm_Load \\/ op = word_Store',
     'op = asm_Load \\/ op = asm_Store'),
  ],
  ('word_alloc', 'get_clash_tree_def'): [
    ('    word_Store \\/ op = asm_Store8',
     '    asm_Store \\/ op = asm_Store8'),
  ],
  # the toString of a character is mlstring's chr_to_str and the
  # toString of the number of it is num_to_str: one definition,
  # two of HOL4's overload
  ('export', 'escape_sym_char_def'): [
    ('mlint_toString\n          ch', 'chr_to_str\n          ch'),
    ('mlint_toString\n          (code)', 'num_to_str (code)'),
  ],
  # flatten gives a lab program, and the Inst that the arm for a
  # Tick puts in its Asm is the asm instruction Inst Skip, where
  # every other Inst and Skip of the definition is stackLang's
  ('stack_to_lab', 'flatten_def'): [
    ('(stack_Inst (asm_Skip))', '(asm_Inst (asm_Skip))'),
    ('(stack_Inst a) [] 0]', '(asm_Inst a) [] 0]'),
    ('lab_LabAsm stack_Install',
     'lab_LabAsm lab_Install'),
  ],
  # lookup_word_op matches on an opw, whose constructors the port
  # calls after backend_common, and gives the binop of asm that
  # it is: the body says asm (CON_BODY) and the pattern is this
  # the second component of the result is a db_var_set and the
  # first a list of bvl expressions; bvl's Var and db_vars' Var
  # both take one argument, so only the place says which it is
  ('bvl_handle', 'compile_sing_def'): [
    ('(bvl_Var v,bvl_Var v,1,T)', '(bvl_Var v,db_vars_Var v,1,T)'),
    ('((bvl_Force m v:bvl_exp),bvl_Var v,1,F)',
     '((bvl_Force m v:bvl_exp),db_vars_Var v,1,F)'),
  ],
  ('bvl_handle', 'compile_def'): [
    ('([bvl_Var v],bvl_Var v,1,T)', '([bvl_Var v],db_vars_Var v,1,T)'),
    ('([(bvl_Force m v:bvl_exp)],bvl_Var v,1,F)',
     '([(bvl_Force m v:bvl_exp)],db_vars_Var v,1,F)'),
  ],
}

# the blocks of proofs/extra/ join the tables above when the
# proofs do
if PHASE_THREE:
  import proofstore
  for _where, _key, _text in proofstore.extras():
    {'before': EXTRA_BEFORE, 'after': EXTRA_AFTER,
     'head': EXTRA_HEAD}[_where][_key] = _text
