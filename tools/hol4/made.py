#!/usr/bin/env python3
"""write tools/hol4/made.txt: the constants that no block of a source
   defines and that its blocks use all the same, because ML code of
   the source (new_specification, CakeML's translator) makes them.

     tools/hol4/made.py <the constants of a session with the port>

   The dumps of tools/bin/hol4dump have what HOL4 knows of them.  A
   line is `theory TAB block TAB constant TAB kind TAB quotation': the
   constant goes before that block, and the kind is `def' (the
   quotation is the equation that defines it), `spec' (it says that
   there is such a value) or `decl' (the same, and it says nothing of
   the value, which is a whole program of CakeML).  The lines that are
   there already are kept."""
import importlib.util, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
sys.path.insert(0, C + 'tools')
import db as dbmod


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
      out[v[0], v[2]] = v; order.append((v[0], v[2]))
  totext.read_types()
  db = dbmod.Db()
  lost = []
  for thy, path, kind in db.order:
    f = C + 'tmp/hol4/%s.txt' % thy
    if kind != 'cakeml' or not os.path.exists(f): continue
    row = {}
    for l in open(f, encoding='ascii'):
      t, n, k, x = l.rstrip('\n').split('\t', 3)
      if k != 'type': row[names.LOC.sub('', n)] = x

    def uses(x):
      r = []
      for a, c in names.CON.findall(x):
        if a == thy and c not in r: r.append(c)
      return r

    def need(c, block):
      if (thy, c) in out or c in done: return
      done.add(c)
      if any(t == thy and k != 'type' for t, k in db.defs.get(c, [])):
        return
      if re.match(r'recordtype|.*_(CASE|size)$', c): return
      if re.search(r'2num$|^num2', c): return
      if {c, db.rename.get((thy, c), c), thy + '_' + c} & consts: return
      n = next((n for n in (c + '_def', c) if n in row and
                c in uses(row[n])), None)
      if PROG.search(c):
        x = next((x for x in row.values() if c in uses(x)))
        ty = typeof(totext.read(x), (thy, c))
        k, t = 'decl', exists(('C', 'bool', 'T', ('t', 'min', 'bool')),
                              (thy, c), ty)
      elif n is None:
        lost.append('%s.%s' % (thy, c)); return
      else:
        for d in uses(row[n]): need(d, block)
        t = totext.read(row[n])
        if equation(t, (thy, c)): k, t = 'def', strip(t)
        else: k, t = 'spec', exists(t, (thy, c), typeof(t, (thy, c)))
      out[thy, c] = [thy, block, c, k, totext.Text().theorem(t)]
      order.append((thy, c))

    done = set()
    for b in BLK.findall(open(path).read()):
      if b in row:
        for c in uses(row[b]): need(c, b)
  with open(T + 'made.txt', 'w') as g:
    for k in order: g.write('\t'.join(out[k]) + '\n')
  print('%d constants' % len(order))
  for x in lost: print('  nothing of ' + x)


if __name__ == '__main__': main()
