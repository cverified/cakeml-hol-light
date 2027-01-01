#!/usr/bin/env python3
"""the free variables of the statements of a comparing load that are
   names of constants in the source of the theorem or in a theory it
   stands on: a name that HOL Light did not know and read as a variable

     tools/freenames.py tmp/abs-raw0.out"""
import os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import db as dbmod

db = dbmod.Db()
defs = {}
for n, l in db.defs.items():
  t = {x for x, k in l if k not in ('type', 'tyabbrev')}
  if t: defs.setdefault(n, set()).update(t)
for (t, n), m in db.rename.items(): defs.setdefault(m, set()).add(t)
free, out = None, {}
for l in open(sys.argv[1], errors='replace'):
  l = re.sub(r'\x1b\[[0-9;?]*[a-zA-Z]|\r', '', l.rstrip('\n'))
  if l.startswith('FREE '): free = l.split()[1:]
  m = re.match(r'val (\S+) :', l)
  if m and free:
    for n in free:
      if n in defs: out.setdefault(n, []).append(m.group(1))
    free = None
for n, l in sorted(out.items(), key=lambda x: (len(x[1]), x[0])):
  # (a variable of one letter or two is a variable)
  if len(n) < 3: continue
  print('%s (%s): %d: %s' % (n, ' '.join(sorted(defs[n])[:3]), len(l),
                            ' '.join(l[:4])))
