#!/usr/bin/env python3
"""write tools/hol4/made.txt: the constants that no block of a source
   defines and that its blocks use all the same, because ML code of
   the source (new_specification, CakeML's translator) makes them.

     tools/hol4/made.py <the constants of a session with the port>

   The dumps of tools/bin/hol4dump have what HOL4 knows of them.  A
   line is `theory TAB block TAB constant TAB kind TAB quotation': the
   constant goes before that block (*end*: at the end), and the kind is `def' (the
   quotation is the equation that defines it), `spec' (it says that
   there is such a value) or `decl' (the same, and it says nothing of
   the value, which is a whole program of CakeML).  The lines that are
   there already are kept."""
import collections, importlib.util, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
sys.path.insert(0, C + 'tools')
import db as dbmod, overrides


def load(n):
  sp = importlib.util.spec_from_file_location('hol4_' + n, T + n + '.py')
  m = importlib.util.module_from_spec(sp); sp.loader.exec_module(m)
  return m


names, totext = load('names'), load('totext')
BLK = re.compile(r"^(?:Theorem|Triviality|Definition|Inductive|"
                 r"CoInductive)\s+([^\s:\[=(]+)", re.M)
# the values, the environments and the states of the programs
PROG = re.compile(r'_v(_\d+)?$|_(env|st)_\d+$|_env$')


def strip(t):
  """the term without the quantifiers in front of it"""
  while (t[0] == 'A' and t[1][0] == 'C' and t[1][2] == '!'
         and t[2][0] == 'L'):
    t = t[2][2]
  return t


def head(t):
  while t[0] == 'A': t = t[1]
  return t


def equation(t, key):
  """is this an equation that defines the constant, and not by
     itself?"""
  t = strip(t)
  if not (t[0] == 'A' and t[1][0] == 'A' and t[1][1][0] == 'C'
          and t[1][1][2] == '='): return False
  l, r = t[1][2], t[2]
  if head(l)[:3] != ('C',) + key: return False
  while l[0] == 'A':
    if l[2][0] != 'V': return False
    l = l[1]
  st = [r]
  while st:
    x = st.pop()
    if x[0] == 'C' and x[1:3] == key: return False
    if x[0] == 'A': st += x[1:]
    if x[0] == 'L': st.append(x[2])
  return True


def close(t):
  """the statement with its free variables quantified"""
  free, st = [], [(t, ())]
  while st:
    x, bound = st.pop()
    if x[0] == 'V' and x not in bound and x not in free: free.append(x)
    if x[0] == 'A': st += [(x[2], bound), (x[1], bound)]
    if x[0] == 'L': st.append((x[2], bound + (x[1],)))
  bool_ = ('t', 'min', 'bool')
  for v in reversed(free):
    ty = ('t', 'min', 'fun', ('t', 'min', 'fun', v[2], bool_), bool_)
    t = ('A', ('C', 'bool', '!', ty), ('L', v, t))
  return t


def typeof(t, key):
  st = [t]
  while st:
    x = st.pop()
    if x[0] == 'C' and x[1:3] == key: return x[3]
    if x[0] == 'A': st += [x[2], x[1]]
    if x[0] == 'L': st.append(x[2])


def exists(t, key, ty):
  """?c. t, for the constant c of t"""
  v = ('V', key[1], ty)

  def go(x):
    if x[0] == 'C' and x[1:3] == key: return v
    if x[0] == 'A': return ('A', go(x[1]), go(x[2]))
    if x[0] == 'L': return ('L', x[1], go(x[2]))
    return x
  bool_ = ('t', 'min', 'bool')
  fun = lambda a, b: ('t', 'min', 'fun', a, b)
  q = ('C', 'bool', '?', fun(fun(ty, bool_), bool_))
  return ('A', q, ('L', v, go(t)))


def main():
  sys.setrecursionlimit(1000000)
  consts = {l.strip() for l in open(sys.argv[1])}
  out, order = {}, []
  if os.path.exists(T + 'made.txt'):
    for l in open(T + 'made.txt'):
      v = l.rstrip('\n').split('\t')
      order.append((v[0], v[2].split()[0]))
      for c in v[2].split(): out[v[0], c] = v
  totext.read_types()
  db = dbmod.Db()
  lost, lib, gone, at = [], collections.Counter(), set(), {}
  kinds = {thy: (path, kind) for thy, path, kind in db.order}
  rows, blocks, done = {}, {}, set()

  def dump(thy):
    """the theorems of a theory and the names of its blocks"""
    if thy not in rows:
      r = rows[thy] = {}
      for l in open(C + 'tmp/hol4/%s.txt' % thy, encoding='ascii'):
        t, n, k, x = l.rstrip('\n').split('\t', 3)
        if k != 'type': r[names.LOC.sub('', n)] = x
      blocks[thy] = BLK.findall(open(kinds[thy][0]).read())
    return rows[thy]

  def uses(x, thy):
    """the constants of a text, those of its own theory last: a name
       that two theories of the port have is another constant in each"""
    r = []
    for k in names.CON.findall(x):
      if k not in r: r.append(k)
    return sorted(r, key=lambda k: k[0] == thy)

  def has(thy, c):
    return (any(t == thy and k not in ('type', 'tyabbrev')
                for t, k in db.defs.get(c, []))
            or re.match(r'recordtype|.*_(CASE|size)(_\w+)?$', c)
            or re.search(r'2num$|^num2', c)
            # (the constant of that name can be another theory's: the
            # filter_v of sptree and the one of ListProg)
            or {db.rename.get((thy, c), c if not others(thy, c) else ''),
                thy + '_' + c} & consts)

  def others(thy, c):
    return any(t != thy and k not in ('type', 'tyabbrev')
               for t, k in db.defs.get(c, []))

  def need(thy, c, block):
    """put the constant before that block of its theory, or at the end
       of it where another theory is what needs it"""
    if (thy, c) in out or (thy, c) in done: return
    done.add((thy, c))
    if thy not in kinds: return
    if kinds[thy][1] != 'cakeml':
      if (not {c, db.rename.get((thy, c), c), thy + '_' + c} & consts
          and not re.match(r'recordtype|.*_(CASE|size)$', c) and c not in overrides.NAME_MAP
          and (thy, c) not in overrides.NAME_MAP): lib[thy + '$' + c] += 1
      return
    if has(thy, c) or not os.path.exists(C + 'tmp/hol4/%s.txt' % thy):
      return
    row = dump(thy)
    # (a definition that is a whole program of CakeML is one that no
    # session wants to read: candle_code is 1.7 MB)
    big = len(row.get(c + '_def', '')) > 3000000
    n = next((n for n in (c + '_def', c) if n in row and
              (thy, c) in uses(row[n], thy)), None)
    if big or PROG.search(c):
      x = next((x for x in row.values() if (thy, c) in uses(x, thy)), None)
      if x is None: lost.append('%s.%s' % (thy, c)); return
      ty = typeof(totext.read(x), (thy, c))
      k, t = 'decl', exists(('C', 'bool', 'T', ('t', 'min', 'bool')),
                            (thy, c), ty)
    elif n is None:
      gone.add((thy, c)); at.setdefault((thy, c), block); return
    else:
      for a, d in uses(row[n], thy):
        need(a, d, block if a == thy else '*end*')
      t = totext.read(row[n])
      if equation(t, (thy, c)): k, t = 'def', strip(t)
      else:
        # the other constants that only this theorem knows: HOL4's ML
        # code made them together (the preconditions of a family)
        cs = [c] + [d for a, d in uses(row[n], thy)
                    if a == thy and d != c and (thy, d) in gone]
        t = close(t)
        for d in reversed(cs): t = exists(t, (thy, d), typeof(t, (thy, d)))
        k, c0 = 'spec', c
        c = ' '.join(cs)
        r = [thy, block, c, k, totext.Text().theorem(t)]
        for d in cs: out[thy, d] = r
        gone.difference_update((thy, d) for d in cs)
        order.append((thy, c0))
        return
    out[thy, c] = [thy, block, c, k, totext.Text().theorem(t)]
    order.append((thy, c))

  for thy, path, kind in db.order:
    if kind != 'cakeml' or not os.path.exists(C + 'tmp/hol4/%s.txt' % thy):
      continue
    row = dump(thy)
    for b in blocks[thy]:
      if b in row:
        for a, c in uses(row[b], thy): need(a, c, b if a == thy else '*end*')
  # what no theorem is the definition of has a name and a type
  for thy, c in sorted(gone):
    x = next((x for x in dump(thy).values() if (thy, c) in uses(x, thy)),
             None)
    if x is None: lost.append('%s.%s' % (thy, c)); continue
    out[thy, c] = [thy, at[thy, c], c, 'name', totext.Text().theorem(
      exists(('C', 'bool', 'T', ('t', 'min', 'bool')), (thy, c),
             typeof(totext.read(x), (thy, c))))]
    order.append((thy, c))
  with open(T + 'made.txt', 'w') as g:
    # (what only has a type first: a definition before the same block
    # can use it)
    for k in sorted(order, key=lambda k: out[k][3] != 'name'):
      g.write('\t'.join(out[k]) + '\n')
  print('%d constants' % len(order))
  for x in lost: print('  nothing of ' + x)
  print('of the library and not in the port:', ' '.join(sorted(lib)))


if __name__ == '__main__': main()
