#!/usr/bin/env python3
"""the constants of HOL4's own theories that the blocks of the port use
   and that the port has under no name

     tools/hol4/libmissing.py <the constants of a session>"""
import collections, importlib.util, os, re, sys
T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
sys.path.insert(0, C + 'tools')
import db as dbmod, overrides, hterm
sp = importlib.util.spec_from_file_location('hol4_names', T + 'names.py')
names = importlib.util.module_from_spec(sp); sp.loader.exec_module(names)
BLK = re.compile(r"^(?:Theorem|Triviality|Definition|Inductive|"
                 r"CoInductive)\s+([^\s:\[=(]+)", re.M)


def main():
  consts = {l.strip() for l in open(sys.argv[1])}
  db = dbmod.Db()
  port = {t for t, _, k in db.order if k == 'cakeml'}
  n, where = collections.Counter(), {}
  ty = {}
  for thy, path, kind in db.order:
    f = C + 'tmp/hol4/%s.txt' % thy
    if kind != 'cakeml' or not os.path.exists(f): continue
    src = set(BLK.findall(open(path).read()))
    for l in open(f, encoding='ascii'):
      t, nm, k, x = l.rstrip('\n').split('\t', 3)
      if k == 'type' or names.LOC.sub('', nm) not in src: continue
      for a, c in set(names.CON.findall(x)):
        if a in port or re.match(r'recordtype|.*_(CASE|size)$', c): continue
        new = db.rename.get((a, c), c)
        m = [hterm.NAME_MAP.get(c), overrides.NAME_MAP.get(c), new, c,
             a + '_' + c]
        if any(y in consts for y in m if isinstance(y, str)): continue
        n[a, c] += 1
        where.setdefault((a, c), '%s.%s' % (thy, nm))
  for (a, c), k in sorted(n.items()):
    print('%4d  %-34s %s' % (k, a + '$' + c, where[a, c]))


if __name__ == '__main__': main()
