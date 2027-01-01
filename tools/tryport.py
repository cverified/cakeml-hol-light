#!/usr/bin/env python3
"""port a few theories into a scratch directory, on the state that
   the last port of everything left (tools/portpar.py), and show what
   changes against ml/ (or CAKE_AGAINST):

     tools/tryport.py cfDiv holSemantics

   It takes seconds where a port of everything takes a minute, and is
   the thing to use while a rule of the translation is being worked
   on; tools/dryport.py is what says that nothing else changed."""
import difflib, os, pickle, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import db as dbmod, port as portmod, portpar


def main():
  want = set(sys.argv[1:])
  if not want: print(__doc__); return 0
  old = os.environ.get('CAKE_AGAINST', T + '../ml').rstrip('/') + '/'
  portmod.ML = out = T + '../tmp/try/'
  portmod.check_no_run = lambda: None
  db = dbmod.Db()
  was = pickle.load(open(portpar.STATE, 'rb'))
  left = len(want)
  for thy, _, _ in dbmod.load_order():
    if not left: break
    if thy not in want and thy in was:
      portpar.add(db, was[thy]['added']); continue
    left -= thy in want
    p, warn, _ = portmod.port(thy, db)
    for w in warn: print('%s: %s' % (thy, w))
    rel = os.path.relpath(p, out)
    a = open(old + rel).read().split('\n') if os.path.exists(old + rel) else []
    b = open(p).read().split('\n')
    ls = list(difflib.unified_diff(a, b, 'was/' + rel, 'now/' + rel,
                                   n=2, lineterm=''))
    print('\n'.join(ls) if ls else '%s: the same' % thy)
  return 0


if __name__ == '__main__': sys.exit(main())
