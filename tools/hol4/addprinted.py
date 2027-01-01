#!/usr/bin/env python3
"""add the statements that a load could not read to
   tools/hol4/printed.txt, where the dump of HOL4 has them

     tools/hol4/addprinted.py tmp/abs-unstated.txt

   (Run tools/hol4/values.py after it.)"""
import os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
LOC = re.compile(r'^zzlocal_\d+_')


def main():
  f = T + 'printed.txt'
  have = {tuple(l.split()) for l in open(f)} if os.path.exists(f) else set()
  new, no = set(), []
  for l in open(sys.argv[1]):
    v = l.split('\t')
    thy = os.path.basename(v[0])[:-3]; n = v[1]
    d = T + '../../tmp/hol4/%s.txt' % thy
    if not os.path.exists(d): no.append((thy, n, 'not dumped')); continue
    ns = [LOC.sub('', x.split('\t', 2)[1]) for x in open(d)
          if x.split('\t', 3)[2] != 'type']
    for c in (n, n[len(thy) + 1:] if n.startswith(thy + '_') else n):
      if ns.count(c) == 1: break
    else: no.append((thy, n, 'not in the dump')); continue
    if (thy, c) in have: no.append((thy, n, 'printed already'))
    else: new.add((thy, c))
  with open(f, 'w') as g:
    for x in sorted(have | new): g.write(' '.join(x) + '\n')
  print('%d added' % len(new))
  for x in no: print('  %s.%s: %s' % x)


if __name__ == '__main__': main()
