#!/usr/bin/env python3
"""write tools/hol4/names.txt: which constant a name means in a block
   of a source, as HOL4 itself resolved it, from the dumps of
   tools/bin/hol4dump.

   A line is `theory TAB block TAB name TAB theory'.  A name is there
   when every constant of that name in the block is of one theory, and
   no variable of the block has it.  A record field f is there as
   fld_f (and its update as fld_f_fupd), and what it means is the
   theory and the record, thy$rec.  Only names that more than one
   theory has are written, because the others need no answer.  Where
   the theorem itself is in the dump, a fifth column says how many
   times it has the name; and a name that it means more than one way
   has what every occurrence is, in the order of the source, with
   commas between them.

   HOL4 has a case split as the case constant of the type and not as
   its patterns, so the constructors of every type that a block splits
   on count as names of the block."""
import collections, glob, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
CON = re.compile(r'\(C (\S+) "((?:[^"\\]|\\\d\d\d)*)"')
VAR = re.compile(r'\(V "((?:[^"\\]|\\\d\d\d)*)"')
REC = re.compile(r'recordtype\.(\w+)\.seldef\.(.*)$')
LOC = re.compile(r'^zzlocal_\d+_')
SUF = re.compile(r'_(rules|cases|strongind|ind|def)$')


NUMERAL = r'(?:\(A \(C arithmetic "NUMERAL"|\(C num "0")'
FUN = r' \(t min "fun" \(t num "num"\) (?:[^()]|\([^()]*(?:\([^()]*\)[^()]*)*\))*\)\) '
COERCED = re.compile(r'\(A \(C (?:integer "int_of_num"|real "real_of_num")'
                     + FUN + NUMERAL)
NOTNUM = re.compile(r'\(A \(C (?:string "CHR"|words "n2w")' + FUN + NUMERAL)
BLOCK = re.compile(r"^(?:Theorem|Triviality|Definition|Inductive|"
                   r"CoInductive)\s+([^\s:\[=(]+)", re.M)


def numerals(t):
  """are all numerals of a term integers or reals?"""
  n = len(re.findall(NUMERAL, t)) - len(NOTNUM.findall(t))
  return n > 0 and len(COERCED.findall(t)) == n


def twice(path):
  """the names that more than one block of a source has"""
  c = collections.Counter(BLOCK.findall(open(path).read()))
  return {n for n, k in c.items() if k > 1}


def with_amp(path):
  """the blocks of a source that write the & of a number"""
  s = open(path).read()
  ms = list(BLOCK.finditer(s))
  return {m.group(1) for m, n in zip(ms, ms[1:] + [None])
          if re.search(r'(?<![&\w])&(?!&)',
                       re.split(r'\n(?:Proof|Termination|End)\b',
                         s[m.end():n.start() if n else len(s)])[0])}


TOK = re.compile(r'\(|\)|"(?:[^"\\]|\\\d\d\d)*"|[^\s()"]+')


def parse(t):
  """the tree of a term: a constant is (theory, name), an application
     [f, x], an abstraction [body], anything else None"""
  st = [[]]
  for m in TOK.finditer(t):
    x = m.group(0)
    if x == '(': st.append([])
    elif x == ')':
      l = st.pop()
      k = l[0] if l else None
      if k == 'C': v = (l[1], l[2][1:-1])
      elif k == 'A': v = [l[1], l[2]]
      elif k == 'L': v = [l[2]]
      else: v = None
      st[-1].append(v)
    else: st[-1].append(x)
  return st[0][0]


UPD = re.compile(r'recordtype\..*_fupd$')


def in_order(t, cons):
  """the constants of a term in the order in which a source has them:
     what a let binds comes before its body, and the constructor of a
     branch of a case split before the branch.  With every constant
     goes in which branches it is: ((the split, the branch), and so on
     outwards)"""
  out = []
  todo = [(t, None)]
  while todo:
    e, at = todo.pop()
    if e is None or isinstance(e, str): continue
    if isinstance(e, tuple): out.append((e, at)); continue
    f, xs = e, []
    while isinstance(f, list) and len(f) == 2:
      xs.append(f[1]); f = f[0]
    xs.reverse()
    if isinstance(f, tuple) and f[1] == 'LET' and len(xs) > 1:
      seq = [f, xs[1], xs[0]] + xs[2:]
    elif isinstance(f, tuple) and f[1].endswith('_CASE') and xs:
      cs = cons.get((f[0], f[1][:-5]), [])
      me = len(out), len(todo)
      for i, x in reversed(list(enumerate(xs[1:]))):
        todo.append((x, ((me, i), at)))
        if i < len(cs): todo.append((cs[i], ((me, i), at)))
      seq = [f, xs[0]]
    elif isinstance(f, tuple) and UPD.match(f[1]) and len(xs) == 2:
      # r with <|a := x; b := y|> and (r with b := y) with a := x are
      # one term, so that the values are in any order, and r is first
      me, vs = (len(out), len(todo)), []
      while True:
        vs.append((f, xs[0])); r = xs[1]
        g, ys = r, []
        while isinstance(g, list) and len(g) == 2:
          ys.append(g[1]); g = g[0]
        ys.reverse()
        if not (isinstance(g, tuple) and UPD.match(g[1])
                and len(ys) == 2): break
        f, xs = g, ys
      for i, (g, x) in reversed(list(enumerate(vs))):
        todo.append((x, ((me, i), at))); todo.append((g, at))
      todo.append((r, at))
      continue
    elif isinstance(f, list): seq = f + xs
    else: seq = [f] + xs
    todo.extend((x, at) for x in reversed(seq))
  return out


def orderless(occs):
  """is the order of these occurrences, as (theory, branches), the one
     of the source whatever the order of the branches is?  HOL4 has the
     branches of a split in the order of the constructors of the type
     and a source has them in any"""
  split = {}
  for thy, at in occs:
    while at:
      (k, i), at = at
      split.setdefault(k, {}).setdefault(i, set()).add(thy)
  return all(len(b) < 2 or len(set.union(*b.values())) < 2
             for b in split.values())


ALIAS = re.compile(
  r"""^Overload\s+"?([A-Za-z_][\w']*)"?\s*(?:\[[^]]*\])?\s*="""
  r"""\s*(?:\u201c|``)\s*\(?\$?(?:\w+\$)?([A-Za-z_][\w']*)"""
  r"""\s*(?::[^`\u201d]*)?\)?\s*(?:\u201d|``)""", re.M)


def aliases():
  """the names that the sources overload with one constant: the name ->
     the constants"""
  out = collections.defaultdict(set)
  for a, _, fs in os.walk(C + 'cakeml-src'):
    for f in fs:
      if not f.endswith('Script.sml'): continue
      for n, c in ALIAS.findall(open(os.path.join(a, f)).read()):
        if n != c: out[n].add(c)
  return out


def main():
  sys.path.insert(0, C + 'tools')
  import db as dbmod
  port = {t for t, _, _ in dbmod.load_order()}
  blocks = {}        # (theory, block) -> name -> theories
  varsof = collections.defaultdict(set)
  owners = collections.defaultdict(set)
  rows = []
  ints = set()
  texts = {}
  amps = {t: with_amp(p) for t, p, _ in dbmod.load_order()}
  dup = {t: twice(p) for t, p, _ in dbmod.load_order()}
  cons = {}          # (theory, type) -> its constructors
  for f in glob.glob(C + 'tmp/hol4/*.txt'):
    lines = [l.rstrip('\n').split('\t', 3)
             for l in open(f, encoding='ascii')]
    # a local theorem is there as zzlocal_<k>_<name> (the preamble of
    # the reference build); of a name that a source has twice it is
    # not plain which block is meant
    many = collections.Counter(LOC.sub('', x[1]) for x in lines
                               if x[2] != 'type')
    for thy, n, k, t in lines:
      n = LOC.sub('', n)
      if k != 'type' and many[n] > 1: continue
      if k == 'type':
        cons[thy, n] = re.findall(r'\(K (\S+) "([^"]*)"\)', t)
        continue
      if thy not in port: continue
      cs = set(CON.findall(t))
      if n in dup[thy]: continue
      rows.append((thy, n, cs))
      texts[thy, n] = t
      if numerals(t): ints.add((thy, n))
      varsof[thy, n] = set(VAR.findall(t))
      for a, c in cs: owners[c].add(a)
  unknown = collections.Counter()
  for thy, n, cs in rows:
    skip = False
    for a, c in list(cs):
      if not c.endswith('_CASE'): continue
      if (a, c[:-5]) in cons: cs |= set(cons[a, c[:-5]])
      elif a in port: skip = True; unknown[a + '$' + c] += 1
    if skip: continue
    for key in {n, SUF.sub('', n)}:
      e = blocks.setdefault((thy, key), collections.defaultdict(set))
      for a, c in cs:
        m = REC.match(c)
        if m: e['fld_' + m.group(2)].add(a + '$' + m.group(1))
        # (the Num of HOL4's cv is another than integer's, and the
        # port has both)
        else: e[c].add(a if a in port else
                       a if a == 'cv' else '*lib*')
      varsof[thy, key] |= varsof[thy, n]
  out = []
  al = aliases()
  out += [(thy, n, 'numerals', '=int') for thy, n in ints]
  # of a name that a block means more than one way, what every one of
  # its occurrences is, in the order of the source; and of another how
  # many there are
  seqs = {}
  for thy, n, cs in rows:
    e = blocks.get((thy, n))
    if not e: continue
    want = {c for c in e if len(owners[c]) > 1
            and re.match(r"[A-Za-z_][\w']*$", c)
            and c not in varsof[thy, n]}
    if not want: continue
    sq = collections.defaultdict(list)
    for (a, c), at in in_order(parse(texts[thy, n]), cons):
      if c in want: sq[c].append((a if a in port or a == 'cv'
                                  else '*lib*', at))
    seqs[thy, n] = sq
  for (thy, n), e in blocks.items():
    # the & of HOL4, which is a number of one of two types or the
    # assertion of a proposition; = says that what follows is the name
    # of the port
    amp = [c for c in ('int_of_num', 'real_of_num', 'cond') if c in e]
    if (not amp and n in amps[thy] and
        not any(c in e for c in ('SXNUM', 'rat_of_num', 'rat_of_int'))):
      out.append((thy, n, 'amp', '=id'))
    if len(amp) == 1: out.append((thy, n, 'amp', '=' + amp[0]))
    # a name that is no constant here and is overloaded with one that
    # is: the constant is said with its theory
    for x, cs in al.items():
      if x in e or x in varsof[thy, n]: continue
      ts = {(t, c) for c in cs for t in e.get(c, ())}
      if len(ts) == 1:
        t, c = min(ts)
        if t != '*lib*': out.append((thy, n, x, t + '$' + c))
    for c, ts in e.items():
      if c in varsof[thy, n]: continue
      if not c.startswith('fld_') and len(owners[c]) < 2: continue
      sq = seqs.get((thy, n), {}).get(c, [])
      if len(ts) != 1:
        if len({a for a, _ in sq}) > 1 and len(sq) < 100 \
           and orderless(sq):
          out.append((thy, n, c, ','.join(a for a, _ in sq)))
        continue
      if not re.match(r"[A-Za-z_][\w']*$", c): continue
      out.append((thy, n, c, min(ts)) + ((str(len(sq)),) if sq else ()))
  with open(T + 'names.txt', 'w') as g:
    for r in sorted(out): g.write('\t'.join(r) + '\n')
  if unknown: print('types not dumped:', unknown.most_common(5))
  print('%d names of %d blocks, %d theories' %
        (len(out), len({r[:2] for r in out}), len({r[0] for r in out})))


if __name__ == '__main__': main()
