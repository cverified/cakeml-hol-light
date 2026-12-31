"""the reports of the sessions of an abstract, as one

  python3 -I tools/absmerge.py [<the name of the sessions, abs>]

tools/bin/absfast loads the port in several sessions at a time, and
session <k> writes tmp/abs<k>.out (the files that failed) and
tmp/abs-unstated<k>.txt (the statements that do not read).  This
puts them together in tmp/abs.out and tmp/abs-unstated.txt, each
thing once and in the load order.
"""
import glob, os, sys

os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/..')
T = 'tmp/' + (sys.argv[1:] or ['abs'])[0]
order = {l.strip(): i for i, l in enumerate(open('tools/load.txt'))}
bad, seen = {}, {}
for f in sorted(glob.glob(T + '[0-9].out')):
  for l in open(f): bad.setdefault(l.split(': ')[0], l)
for f in sorted(glob.glob(T + '-unstated[0-9].txt')):
  for l in open(f):
    p = l.split('\t')
    if len(p) > 1: seen.setdefault((p[0], p[1]), l)
with open(T + '.out', 'w') as f:
  f.writelines(bad[k] for k in sorted(bad, key=lambda k:
                                      order.get(k, -1)))
with open(T + '-unstated.txt', 'w') as f:
  f.writelines(seen[k] for k in sorted(
    seen, key=lambda k: order.get(k[0].split('/ml/')[-1], -1)))
