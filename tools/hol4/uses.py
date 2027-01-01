#!/usr/bin/env python3
"""write tools/hol4/uses.txt: the theories of the port whose constants
   and types the theorems of each dumped theory have

     tools/hol4/uses.py

   A source does not name them all in its Ancestors (MapProg's MAP_TYPE
   is about mlmap's map, which an ancestor of it brings), and a file of
   the port has to come after them (tools/db.py, place).  The theories
   that are there and have no dump any more are kept."""
import os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T + '..')
import db as dbmod

THY = re.compile(r'\([Ct] (\w+) "')


def main():
  known = {t for t, _, _ in dbmod.load_order()}
  out, f = {}, T + 'uses.txt'
  if os.path.exists(f):
    for l in open(f): t, *us = l.split(); out[t] = set(us)
  for t in known:
    d = T + '../../tmp/hol4/%s.txt' % t
    if not os.path.exists(d): continue
    us = set()
    for l in open(d, encoding='ascii'): us |= set(THY.findall(l))
    out[t] = (us & known) - {t}
  with open(f, 'w') as g:
    for t in sorted(out): g.write(' '.join([t] + sorted(out[t])) + '\n')
  print('%d theories' % len(out))


if __name__ == '__main__': main()
