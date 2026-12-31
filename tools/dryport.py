"""what a change to the translation changes in the port

  python3 -I tools/dryport.py <directory>      (JOBS=3)

ports every theory of the load order into that directory (which it
makes if it is not there) and says which files of `ml/` would
differ and by how many lines.  So a change to the translation is
seen before it is written into `ml/`, which is what to use while a
run is going: nothing may write into `ml/` then
(`tools/bin/trydef`, `tools/bin/tryport`, this).
"""
import sys, os, difflib, pickle

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import db as dbmod, port as portmod, portpar

BIND = portpar.CARRIED.index(('db', 'thmbind'))


def main():
  if not sys.argv[1:]:
    print(__doc__); return 0
  out = sys.argv[1].rstrip('/') + '/'
  real = portmod.ML
  # the port of a scratch directory writes nothing into ml/, so a
  # run of checkseq is no reason not to
  portmod.check_no_run = lambda: None
  db, order, res = portpar.port_all(out)
  n = bad = 0
  binds = []
  warns = []
  for thy in order:
    r = res[thy]
    if r['fail'] is not None:
      print('%-24s FAILED %s' % (thy, r['fail']))
      bad += 1
      continue
    n += 1
    binds.append((thy, {k: pickle.loads(v) for k, v in
                        r['added'][BIND][0].items()}))
    warns += [(thy, w) for w in r['warn']]
    if r['failed']:
      print('%-24s PORT FAILED' % thy)
      bad += 1
  # the preface of a file says which files need it, which is only
  # known when every file has its needs
  import preface
  preface.main()
  # the identifier that each theorem of the port is bound to, which
  # the proof store needs to name a theorem of an earlier file
  with open(out + 'thmbind.txt', 'w') as f:
    for thy, names in binds:
      for nm, b in sorted(names.items()):
        f.write('%s %s %s\n' % (thy, nm, b))
  # and the statements in the order the files state them, so that a
  # name that a file states twice is told apart by its binding
  with open(out + 'emitted.txt', 'w') as f:
    for thy, nm, b in portmod.EMITTED:
      f.write('%s %s %s\n' % (thy, nm, b))
  # what the port could not do, as tools/warnings.txt has it for
  # a real port: a dry one is the only way to see it while a run
  # is going
  with open(out + 'warnings.txt', 'w') as f:
    for thy, w in warns:
      f.write('%s\t%s\n' % (thy, w))
  with open(out + 'defbind.txt', 'w') as f:
    for thy, c, b in portmod.EMITTED_DEFS:
      f.write('%s %s %s\n' % (thy, c, b))
  # with CAKE_SOFT=1, the patches that fit nothing
  with open(out + 'misfits.txt', 'w') as f:
    for m in portmod.MISFITS: f.write('\t'.join(m) + '\n')
  if portmod.OVERTAKEN:
    print('%d patches that the block says already (they can go):'
          % len(portmod.OVERTAKEN))
    for what, was in portmod.OVERTAKEN[:40]:
      print('   %s %s' % (what, was))
  diff = []
  for thy, path, kind in dbmod.load_order():
    try:
      old = open(real + db.mlpath_of(thy)).read()
      new = open(out + db.mlpath_of(thy)).read()
    except OSError:
      continue
    if old == new: continue
    d = [l for l in difflib.unified_diff(old.split('\n'),
                                         new.split('\n'), n=0)
         if l[:1] in '+-' and l[:3] not in ('---', '+++')]
    diff.append((thy, len(d)))
  print('%d files, %d that failed, %d that differ from ml/'
        % (n, bad, len(diff)))
  for thy, k in sorted(diff, key=lambda x: -x[1]):
    print('%6d  %s' % (k, thy))
  return bad


if __name__ == '__main__':
  sys.exit(1 if main() else 0)
