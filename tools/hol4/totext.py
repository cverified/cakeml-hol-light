#!/usr/bin/env python3
"""turn a term that tools/hol4/dump.sml printed into the text of a
   HOL4 quotation in which every constant that the reader could take
   for another one is written with its theory (thy$name), so that
   the translation of the port (tools/hterm.py) reads it as it reads
   a statement of a source:

     tools/hol4/totext.py list oEL_EQ_EL

   The types are written at the variables that are bound (or free)
   and nowhere else."""
import glob, itertools, os, re, sys

C = os.path.dirname(os.path.abspath(__file__)) + '/../../'
# a local theorem, as the preamble of the reference build saves it
LOC = re.compile(r'^zzlocal_\d+_')
TOK = re.compile(r'\(|\)|"(?:[^"\\]|\\\d\d\d)*"|[^\s()"]+')


def unesc(s):
  b = re.sub(rb'\\(\d\d\d)', lambda m: bytes([int(m.group(1))]),
             s[1:-1].encode())
  return b.decode('utf-8', 'replace')


def read(s):
  """the term as nested tuples (no recursion: a term is deep)"""
  st = [[]]
  for t in TOK.findall(s):
    if t == '(': st.append([])
    elif t == ')': x = tuple(st.pop()); st[-1].append(x)
    elif t[0] == '"': st[-1].append(unesc(t))
    else: st[-1].append(t)
  return st[0][0]


INFIX = {  # constant -> (symbol, precedence, associativity)
  ('bool', '/\\'): ('/\\', 400, 'R'), ('bool', '\\/'): ('\\/', 300, 'R'),
  ('min', '==>'): ('==>', 200, 'R'), ('min', '='): ('=', 450, 'N'),
  ('num', '+'): ('+', 500, 'L'), ('arithmetic', '+'): ('+', 500, 'L'),
  ('arithmetic', '-'): ('-', 500, 'L'),
  ('arithmetic', '*'): ('*', 600, 'L'),
  ('prim_rec', '<'): ('<', 450, 'N'), ('arithmetic', '<='): ('<=', 450, 'N'),
  ('arithmetic', '>'): ('>', 450, 'N'), ('arithmetic', '>='): ('>=', 450, 'N'),
  ('pair', ','): (',', 50, 'R'), ('list', 'CONS'): ('::', 490, 'R'),
  ('list', 'APPEND'): ('++', 480, 'L'), ('bool', 'IN'): ('IN', 425, 'N'),
  ('combin', 'o'): ('o', 800, 'R'),
  ('pred_set', 'INSERT'): ('INSERT', 490, 'R'),
  ('pred_set', 'UNION'): ('UNION', 500, 'L'),
  ('pred_set', 'INTER'): ('INTER', 600, 'L'),
  ('pred_set', 'DIFF'): ('DIFF', 500, 'L'),
  ('pred_set', 'DELETE'): ('DELETE', 500, 'L'),
  ('pred_set', 'SUBSET'): ('SUBSET', 450, 'N'),
  ('realax', '/'): ('/', 600, 'L'), ('real', '/'): ('/', 600, 'L'),
  ('arithmetic', 'DIV'): ('DIV', 600, 'L'),
  ('arithmetic', 'MOD'): ('MOD', 600, 'L'),
  ('arithmetic', 'EXP'): ('**', 700, 'R'),
}
for _t, _ns in (('integer', 'int_add + int_sub - int_mul * int_lt < '
                 'int_le <= int_gt > int_ge >='),
                ('realax', 'real_add + real_mul * real_lt < real_sub - '
                 'real_lte <= real_gt > real_ge >='),
                ('real', 'real_sub - real_lte <= real_gt > real_ge >=')):
  _v = _ns.split()
  for _n, _s in zip(_v[::2], _v[1::2]):
    INFIX[_t, _n] = (_s, {'+': 500, '-': 500, '*': 600}.get(_s, 450),
                     'L' if _s in '+-*' else 'N')
# (the precedences are the ones of the table of tools/hterm.py, which
# reads this)
for _t, _q, _ns in (
    ('words', None, 'word_add + word_sub - word_mul * word_lt < word_le <= '
     'word_gt > word_ge >= word_lo <+ word_ls <=+ word_hi >+ word_hs >=+'),
    ('words', 680, 'word_lsl << word_asr >> word_lsr >>> word_ror #>> '
     'word_rol #<<'),
    ('words', 490, 'word_and &&'), ('words', 482, 'word_or ||'),
    ('words', 485, 'word_xor ??'),
    ('words', 700, 'word_concat @@'),
    ('words', 600, 'word_quot /'),
    ('set_sep', 600, 'STAR *'),
    ('finite_map', 600, 'FUPDATE |+'),
    ('finite_map', 500, 'FUPDATE_LIST |++'),
    ('finite_map', 600, 'fdomsub \\\\'),
    ('integer', 700, 'int_exp pow'), ('real', 700, 'pow pow'),
    ('realax', 700, 'pow pow'), ('finite_map', 950, 'f_o_f f_o_f'),
    ('pair', 490, '## ##')):
  _v = _ns.split()
  for _n, _s in zip(_v[::2], _v[1::2]):
    _p = _q or {'+': 500, '-': 500, '*': 600}.get(_s, 450)
    INFIX[_t, _n] = (_s, _p, 'N' if _p == 450 else
                     'R' if _s in ('pow', '##', '&&', '||', '??', '@@')
                     else 'L')
PREFIX = {('words', 'word_2comp'): '-',
          ('integer', 'int_neg'): '-', ('realax', 'real_neg'): '-'}
BINDER = {('bool', '!'): '!', ('bool', '?'): '?', ('bool', '?!'): '?!',
          ('min', '@'): '@'}


def size(t):
  """the number that a type of HOL4's fcp is, or None"""
  if t[0] == 'v': return None
  if t[1:3] == ('one', 'one'): return 1
  if t[1] == 'fcp' and t[2] in ('bit0', 'bit1'):
    n = size(t[3])
    return None if n is None else 2 * n + (t[2] == 'bit1')
  return None


def typ(t, p=0):
  if t[0] == 'v': return t[1]
  if t[1] == 'fcp' and size(t) is not None: return str(size(t))
  _, thy, n, *a = t
  if n in ('fun', 'sum', 'prod'):
    sym, q = {'fun': ('->', 1), 'sum': ('+', 2), 'prod': ('#', 3)}[n]
    s = '%s %s %s' % (typ(a[0], q + 1), sym, typ(a[1], q))
    return '(%s)' % s if p > q else s
  # HOL Light has the universal set for the value of a type
  if (thy, n) == ('bool', 'itself'):
    return typ(('t', 'min', 'fun', a[0], ('t', 'min', 'bool')), p)
  if n == 'cart' and a[0] == ('t', 'min', 'bool'):
    return '%s word' % (size(a[1]) or typ(a[1], 9))
  if n == 'cart':
    return '%s[%s]' % (typ(a[0], 9), size(a[1]) or typ(a[1]))
  q = n if thy in ('min', 'num', 'list', 'option', 'one', 'pair') \
      else thy + '$' + n
  if not a: return q
  if len(a) == 1: return '%s %s' % (typ(a[0], 9), q)
  return '(%s) %s' % (', '.join(map(typ, a)), q)


def strip(t):
  a = []
  while t[0] == 'A': a.append(t[2]); t = t[1]
  return t, a[::-1]


def apart(t):
  """the term with variables that share a name and not a type given
     names of their own, because the text says a name only"""
  tys, st = {}, [t]
  while st:
    x = st.pop()
    if x[0] == 'V':
      l = tys.setdefault(x[1], [])
      if x[2] not in l: l.append(x[2])
    elif x[0] in 'AL': st += [x[1], x[2]]
  new = {}
  for n, l in tys.items():
    b = n.rstrip("'")
    b = re.sub("'", '', b) if re.search(r"'\d", b) else b
    # the first keeps its name, where that has not a row of primes
    for ty in l if b != n.rstrip("'") or n.count("'") > 2 else l[1:]:
      k = 1
      while b + str(k) in tys or b + str(k) in new.values(): k += 1
      m = b + str(k)
      new[n, ty] = m
  if not new: return t

  def go(x):
    if x[0] == 'V': return ('V', new.get(x[1:], x[1]), x[2])
    if x[0] in 'AL': return (x[0], go(x[1]), go(x[2]))
    return x
  return go(t)


def variables(t):
  """the variables of a term, bound ones as well"""
  out, st = set(), [t]
  while st:
    x = st.pop()
    if x[0] == 'V': out.add(x)
    elif x[0] == 'A': st += x[1:3]
    elif x[0] == 'L': out.add(x[1]); st.append(x[2])
  return out


def subst(t, old, new):
  """the variable old by new in t, where nothing binds it"""
  if old == new or t == old: return new if t == old else t
  if t[0] == 'A': return ('A', subst(t[1], old, new), subst(t[2], old, new))
  if t[0] == 'L' and t[1] != old: return ('L', t[1], subst(t[2], old, new))
  return t


SIZED = {('words', 'n2w'): 1, ('words', 'w2w'): 1, ('words', 'sw2sw'): 1,
         ('words', 'word_concat'): 2, ('words', 'word_extract'): 3,
         ('words', 'word_T'): 0, ('words', 'word_L'): 0,
         ('words', 'word_H'): 0, ('byte', 'bytes_in_word'): 0}


class Text:
  def __init__(self, sizes=False):
    # sizes: say the types of the words that are of no variable's (for
    # the comparison, tools/hol4/same.ml)
    self.free, self.sizes, self.said = set(), sizes, False

  def var(self, v, bind=False):
    """a variable, with its type where it is bound, and a free one
       where the text says it first"""
    # (HOL4 binds a variable of the name () in a do block)
    # (a variable o would be read as the infix)
    n = {'()': 'u_', 'o': 'o_'}.get(v[1], v[1])
    if bind or v in self.free:
      self.free.discard(v)
      return '(%s:%s)' % (n, typ(v[2]))
    return n

  def numeral(self, t):
    """the value of a numeral, or None"""
    h, a = strip(t)
    if h[:3] == ('C', 'num', '0') and not a: return 0
    if h[:3] != ('C', 'arithmetic', 'NUMERAL') or len(a) != 1: return None
    n, k, t = 0, 1, a[0]
    while True:
      h, a = strip(t)
      if h[2] == 'ZERO': return n
      if h[2] not in ('BIT1', 'BIT2') or len(a) != 1: return None
      n += k * (1 if h[2] == 'BIT1' else 2); k *= 2; t = a[0]

  def char(self, t):
    h, a = strip(t)
    if h[:3] == ('C', 'string', 'CHR') and len(a) == 1:
      return self.numeral(a[0])
    return None

  def listof(self, t):
    """the elements of a closed list, or None"""
    out = []
    while True:
      h, a = strip(t)
      if h[:3] == ('C', 'list', 'NIL') and not a: return out, h[3]
      if h[:3] != ('C', 'list', 'CONS') or len(a) != 2: return None
      out.append(a[0]); t = a[1]

  def const(self, c):
    _, thy, n, ty = c
    if (thy, n) in INFIX: return '$' + INFIX[thy, n][0]
    if thy == 'bool' and n in ('T', 'F'): return n
    if (thy, n) == ('one', 'one'): return '()'
    # a field of a record, and its update: a name that Ctx.name of
    # tools/hterm.py knows
    m = re.match(r'recordtype\.(\w+)\.seldef\.(\w+)$', n)
    if m: return '%s$recfld__%s__%s' % ((thy,) + m.groups())
    # and what makes a record of its fields
    m = re.match(r'recordtype\.(\w+)$', n)
    if m: return '%s$recmk__%s' % (thy, m.group(1))
    return '%s$%s' % (thy, n)

  def binder(self, t):
    """the variable, or the tuple of them, that an abstraction binds
       (HOL4's \\(x,y). b is the UNCURRY of \\x y. b), as the text of a
       pattern with the types, and its body; None for what is no
       abstraction"""
    if t[0] == 'L': return self.var(t[1], True), t[2], [t[1]]
    if t[0] == 'A' and t[1][:3] == ('C', 'pair', 'UNCURRY'):
      a = self.binder(t[2])
      if a is None: return None
      b = self.binder(a[1])
      if b is None: return None
      x, y = a[0], b[0]
      if y.startswith('((') or y.startswith('(('): y = y[1:-1]
      return '(%s,%s)' % (x, y), b[1], a[2] + b[2]
    return None

  def abs(self, t):
    vs = []
    while True:
      b = self.binder(t)
      if b is None: return vs, t
      vs.append(b[0]); t = b[1]

  def pmatch(self, a):
    """the rows of HOL4's PMATCH as a case split, or None"""
    l = self.listof(a[1])
    if l is None: return None
    arms = []
    for row in l[0]:
      h, x = strip(row)
      if h[:3] != ('C', 'patternMatches', 'PMATCH_ROW') or len(x) != 3:
        return None
      bs = [self.binder(y) for y in x]
      if None in bs: return None
      g = bs[1][1]
      if g[:3] != ('C', 'bool', 'T'): return None
      # the three abstractions bind the same variables
      pat, rhs = bs[0][1], bs[2][1]
      for v, w in zip(bs[2][2], bs[0][2]): rhs = subst(rhs, v, w)
      arms.append('%s => %s' % (self.tm(pat, 60), self.tm(rhs, 10)))
    return '(case %s of %s)' % (self.tm(a[0], 10), ' | '.join(arms))

  def cased(self, h, a):
    """the case split that a case constant applied to a value and
       all its branches is, written with the patterns of its type:
       the constructors are not in the constant, so the caller has
       them in CONS (theory, type) -> [(theory, name)]"""
    cs = CONS.get((h[1], h[2][:-len('_CASE')]))
    if cs is None or len(a) < len(cs) + 1: return None
    arms = []
    for (thy, c), b in zip(cs, a[1:]):
      # as many arguments as the type of the branch takes
      ty, n = h[3], 0
      vs, k = [], len(arms) + 1
      for _ in range(k): ty = ty[4]
      dom, res = ty[3], self.result(h[3], len(cs) + 1)
      while dom != res: n += 1; dom = dom[4]
      # (a branch that is a variable or a constant is applied to new ones)
      taken = {v[1] for v in self.free} | {v[1] for v in variables(a[0])}
      for _ in range(n):
        if b[0] == 'L': vs.append(b[1]); b = b[2]; continue
        taken |= {v[1] for v in variables(b)}
        d = h[3]
        for _ in range(k): d = d[4]
        d = d[3]
        for _ in vs: d = d[4]
        v = ('V', next('y%d' % i for i in itertools.count(1)
                       if 'y%d' % i not in taken), d[3])
        taken.add(v[1]); vs.append(v); b = ('A', b, v)
      ns = [v[1] for v in vs]
      if (thy, c) == ('list', 'NIL'): pat = '[]'
      elif (thy, c) == ('list', 'CONS'): pat = '(%s::%s)' % tuple(ns)
      elif (thy, c) == ('pair', ','): pat = '(%s,%s)' % tuple(ns)
      else: pat = ' '.join([self.const(('C', thy, c, None))] + ns)
      arms.append('%s => %s' % (pat, self.tm(b, 10)))
    s = '(case %s of %s)' % (self.tm(a[0], 10), ' | '.join(arms))
    rest = a[len(cs) + 1:]
    return s if not rest else '(%s)' % ' '.join(
      [s] + [self.tm(x, 999) for x in rest])

  def comprehension(self, f):
    """{e | x,y | p} for what \\(x,y). (e,p) makes the set of"""
    b = self.binder(f)
    if b is None: return None
    h, a = strip(b[1])
    if h[:3] != ('C', 'pair', ',') or len(a) != 2: return None
    vs = ', '.join(v[1] for v in b[2])
    if len(b[2]) == 1 and a[0] == b[2][0]:
      return '{%s | %s}' % (b[0], self.tm(a[1]))
    self.free |= set(b[2])
    e = self.tm(a[0])
    self.free -= set(b[2])
    return '{%s | %s | %s}' % (e, vs, self.tm(a[1]))

  def result(self, ty, n):
    for _ in range(n): ty = ty[4]
    return ty

  def tm(self, t, p=0):
    def par(q, s): return '(%s)' % s if p > q else s
    n = self.numeral(t)
    if n is not None: return str(n)
    if t[0] == 'V': return self.var(t)
    if self.binder(t) is not None:
      vs, b = self.abs(t)
      return par(5, '\\%s. %s' % (' '.join(vs), self.tm(b)))
    c = self.char(t)
    if c is not None: return 'CHR %d' % c if p < 900 else '(CHR %d)' % c
    l = self.listof(t)
    if l is not None:
      es, ty = l
      cs = [self.char(e) for e in es]
      if es and None not in cs and all(31 < c < 127 and c not in (34, 92)
                                       for c in cs):
        return '"%s"' % ''.join(map(chr, cs))
      if not es: return '[]'
      return '[%s]' % '; '.join(self.tm(e, 60) for e in es)
    h, a = strip(t)
    if h[0] == 'C':
      k = h[1:3]
      if k == ('bool', 'the_value'): return '(:%s)' % typ(h[3][3])
      if k in BINDER and len(a) == 1 and a[0][0] == 'L':
        vs, b = [], t
        while True:
          h2, a2 = strip(b)
          if h2[0] == 'C' and h2[1:3] == k and len(a2) == 1 \
             and a2[0][0] == 'L':
            vs.append(a2[0][1]); b = a2[0][2]
          else: break
        return par(5, '%s%s. %s' % (BINDER[k], ' '.join(
          self.var(v, True) for v in vs), self.tm(b)))
      if k in INFIX and k[1] != ',' and len(a) > 2:
        # (A * B * GC) s
        f = t
        for _ in a[2:]: f = f[1]
        return par(950, ' '.join([self.tm(f, 951)] +
                                 [self.tm(x, 951) for x in a[2:]]))
      if k in INFIX and k[1] != ',' and len(a) == 2 and \
         not (self.sizes and k in SIZED and not self.said):
        self.said = False
        s, q, assoc = INFIX[k]
        if s == '=' and h[3][3] == ('t', 'min', 'bool'): s, q = '<=>', 100
        return par(q, '%s %s %s' % (
          self.tm(a[0], q if assoc == 'L' else q + 1), s,
          self.tm(a[1], q if assoc == 'R' else q + 1)))
      if k == ('bool', '~') and len(a) == 1:
        return par(900, '~%s' % self.tm(a[0], 901))
      if k in PREFIX and len(a) == 1:
        return par(900, '%s%s' % (PREFIX[k], self.tm(a[0], 901)))
      if k in (('finite_map', 'FAPPLY'), ('fcp', 'fcp_index')) \
         and len(a) == 2:
        return par(950, "%s ' %s" % (self.tm(a[0], 951), self.tm(a[1], 951)))
      if k == ('pred_set', 'GSPEC') and len(a) == 1:
        # HOL Light's GSPEC is another one
        s = self.comprehension(a[0])
        if s: return s
      if k in (('integer', 'int_of_num'), ('real', 'real_of_num'),
               ('realax', 'real_of_num')) and len(a) == 1:
        return par(900, '&%s' % self.tm(a[0], 901))
      if k == ('combin', 'C') and len(a) in (1, 2):
        # HOL Light has no constant for this one
        t1 = h[3][3]
        x, y = ('V', 'c_x', t1[4][3]), ('V', 'c_y', t1[3])
        if len(a) == 2:
          return self.tm(('L', y, ('A', ('A', a[0], y), a[1])), p)
        return self.tm(('L', x, ('L', y, ('A', ('A', a[0], y), x))), p)
      if k == ('bool', 'COND') and len(a) == 3:
        return '(if %s then %s else %s)' % tuple(self.tm(x) for x in a)
      if k == ('bool', 'LET') and len(a) == 2 and self.binder(a[0]):
        b = self.binder(a[0])
        return '(let %s = %s in %s)' % (
          a[0][1][1] if a[0][0] == 'L' else b[0], self.tm(a[1]), self.tm(b[1]))
      if k == ('patternMatches', 'PMATCH') and len(a) == 2:
        s = self.pmatch(a)
        if s: return s
      if k == ('pair', ',') and len(a) == 2:
        es = [a[0]]
        x = a[1]
        while True:
          h2, a2 = strip(x)
          if h2[:3] == ('C', 'pair', ',') and len(a2) == 2:
            es.append(a2[0]); x = a2[1]
          else: break
        return '(%s)' % ', '.join(self.tm(e, 60) for e in es + [x])
      if k[1].endswith('_CASE') and a:
        s = self.cased(h, a)
        if s: return s
    # the size of a word that only its constant has in its type
    if self.sizes and h[0] == 'C' and len(a) == SIZED.get(h[1:3]) and \
       not self.said:
      self.said = True
      s = self.tm(t, 0)
      self.said = False
      # (a type after an infix is the one of its second argument)
      if h[1:3] in INFIX: s = '(%s)' % s
      return '(%s:%s)' % (s, typ(self.result(h[3], len(a))))
    self.said = False
    hd = self.var(h) if h[0] == 'V' else self.const(h) if h[0] == 'C' \
         else '(%s)' % self.tm(h)
    if not a: return hd
    return par(950, ' '.join([hd] + [self.tm(x, 951) for x in a]))

  def definition(self, t):
    """the clauses, without the quantifiers in front of each"""
    def clauses(x):
      while x[0] == 'A' and x[1][:3] == ('C', 'bool', '!') \
            and x[2][0] == 'L': x = x[2][2]
      h, a = strip(x)
      if h[:3] == ('C', 'bool', '/\\') and len(a) == 2:
        return clauses(a[0]) + clauses(a[1])
      return [x]
    l = clauses(apart(t))
    r = l[-1]
    b = ('t', 'min', 'bool')
    f = lambda x, y: ('t', 'min', 'fun', x, y)
    for x in reversed(l[:-1]):
      r = ('A', ('A', ('C', 'bool', '/\\', f(b, f(b, b))), x), r)
    return self.theorem(r)

  def theorem(self, t):
    """the statement, its free variables as free as they are"""
    t = apart(t)
    st = [(t, ())]
    while st:
      x, b = st.pop()
      if x[0] == 'V' and x not in b: self.free.add(x)
      elif x[0] == 'A': st += [(x[2], b), (x[1], b)]
      elif x[0] == 'L': st.append((x[2], b + (x[1],)))
    return self.tm(t)


CONS = {
  ('list', 'list'): [('list', 'NIL'), ('list', 'CONS')],
  ('option', 'option'): [('option', 'NONE'), ('option', 'SOME')],
  ('pair', 'pair'): [('pair', ',')], ('one', 'one'): [('one', 'one')],
  ('sum', 'sum'): [('sum', 'INL'), ('sum', 'INR')],
}


def dump(thy):
  """the theorems of a dumped theory: name -> term text"""
  out = {}
  for l in open(C + 'tmp/hol4/%s.txt' % thy, encoding='ascii'):
    _, n, k, t = l.rstrip('\n').split('\t', 3)
    if k != 'type': out[LOC.sub('', n)] = t
  # (what tools/hol4/unsaved.py has HOL4 save)
  f = C + 'tmp/hol4/%szz.txt' % thy
  if os.path.exists(f):
    for l in open(f, encoding='ascii'):
      _, n, k, t = l.rstrip('\n').split('\t', 3)
      if re.match(r'zzlocal_9\d\d\d_', n):
        out.setdefault(LOC.sub('', n),
                       t.replace('%szz "' % thy, thy + ' "'))
  return out


def read_types():
  """the constructors of every datatype that has been dumped"""
  for f in glob.glob(C + 'tmp/hol4/*.txt'):
    for l in open(f, encoding='ascii'):
      thy, n, k, t = l.rstrip('\n').split('\t', 3)
      if k != 'type': break
      CONS[thy, n] = [x[1:] for x in read(t)[1:]]


if __name__ == '__main__':
  sys.setrecursionlimit(100000)
  read_types()
  d = dump(sys.argv[1])
  for n in sys.argv[2:] or d:
    print('%s: %s' % (n, Text().theorem(read(d[n]))))
