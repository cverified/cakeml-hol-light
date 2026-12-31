#!/usr/bin/env python3
"""which entries of tools/overrides.py say nothing any more

   An override is written because the port got a block wrong, and
   the rules (or tools/occurs.txt) may get it right later.  This
   takes every entry of the tables below away, ports everything into
   a scratch directory, puts the entries of the blocks that came out
   otherwise back, and so on until the port is what it was:

     tools/ablate.py find tmp/base tmp/dead.json
        tmp/base is what tools/dryport.py writes now
     tools/ablate.py cut tmp/dead.json
        takes the entries that were found out of overrides.py, with
        the comments that stand over nothing else
"""
import ast, json, os, re, shutil, sys, time

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)

TABLES = '''CON_OF CON_FILE CON_BODY MAIN_THEORY LOCAL_NAMES THM_NAMES
DEF_NAMES FIELD_VAR FIELD_VAR_DEF THM_ACCESSORS THM_INT_VARS INT_ARGS
THM_PATCH DEF_PATCH ONE_QUOTATION CLAUSE_FORM MATCH_CLAUSES
PLAIN_APPEND AUX_SIZE INT_NUMERALS WORD_NOT RECORD_OF THM_RECLITS
MEASURE ARG_TYPES ACCESSORS UPDATERS ALSO_NEEDED FIELD_DEFAULT
INT_RESULT INT_NEG IFF_EQ IFF_IS_EQ CLAUSE_BY_FUNCTION FIELD_OVERLOAD
MONAD_CHOICE NOT_NEEDED EXTRA_NEEDS CON_CLAUSE MATCH_FORM'''.split()

HEAD = re.compile(r"^let (?:rec )?([\w',\s]+?)\s*=", re.M)


def blocks(d):
  """theory -> its phrases, without the preface, which another tool
     writes"""
  out = {}
  for a, _, fs in os.walk(d):
    for f in fs:
      if not f.endswith('.ml'): continue
      t = open(os.path.join(a, f)).read()
      t = re.sub(r'\A\(\* =+ \*\)\n.*?\n\(\* =+ \*\)\n', '', t, flags=re.S)
      out[f[:-3]] = t.split(';;\n')
  return out


def changed(a, b):
  """theory -> the names of the phrases that differ"""
  out = {}
  for thy, p in a.items():
    q = b.get(thy, [])
    if p == q: continue
    sp, sq = set(p), set(q)
    ns = set()
    for x in [x for x in p if x not in sq] + [x for x in q if x not in sp]:
      for m in HEAD.finditer(x):
        ns |= {n.strip().lower() for n in m.group(1).split(',')}
    out[thy] = ns
  return out


def find(base, res):
  import overrides as o, portpar, port as P
  P.check_no_run = lambda: None
  full = {t: getattr(o, t) for t in TABLES if hasattr(o, t)}
  kept = {t: (dict(x) if isinstance(x, dict) else set(x))
          for t, x in full.items()}
  gone = {(t, k) for t in kept for k in kept[t]}
  total = len(gone)
  want = blocks(base)
  st = T + '../tmp/ablate.pkl'
  if not os.path.exists(st): shutil.copy(portpar.STATE, st)
  portpar.STATE = st
  last = None
  for turn in range(40):
    for t, x in full.items():
      for k in kept[t]:
        if (t, k) in gone:
          x.pop(k, None) if isinstance(x, dict) else x.discard(k)
        elif isinstance(x, dict): x[k] = kept[t][k]
        else: x.add(k)
    t0 = time.time()
    out = T + '../tmp/ablate/'
    shutil.rmtree(out, ignore_errors=True)
    portpar.port_all(out)
    diff = changed(want, blocks(out))
    print('%2d: %d of %d entries out, %d theories differ, %ds'
          % (turn, len(gone), total, len(diff), time.time() - t0),
          flush=True)
    if not diff: break
    back = set()
    for thy, ns in diff.items():
      mine = {(t, k) for t, k in gone
              if (k[0] if isinstance(k, tuple) else k) == thy}
      some = {(t, k) for t, k in mine if isinstance(k, tuple)
              and str(k[1]).lower() in ns}
      # a theory with nothing of the blocks left to put back gets
      # everything that is its own
      back |= some or mine
    if not back:
      # what is left is of another theory, or of none
      back = {(t, k) for t, k in gone
              if t in ('MAIN_THEORY', 'FIELD_DEFAULT', 'FIELD_OVERLOAD',
                       'MONAD_CHOICE', 'ALSO_NEEDED', 'NOT_NEEDED')} \
             or set(gone)
    gone -= back
  else:
    print('no end to it'); return 1
  json.dump(sorted([t, repr(k)] for t, k in gone), open(res, 'w'),
            indent=0)
  print('%d of %d entries say nothing' % (len(gone), total))
  return 0


def cut(res):
  P = T + 'overrides.py'
  src = open(P).read()
  L = src.split('\n')
  gone = {(t, k) for t, k in json.load(open(res))}
  drop = set()
  n = 0
  for node in ast.parse(src).body:
    if not isinstance(node, ast.Assign): continue
    t = getattr(node.targets[0], 'id', None)
    if t not in TABLES: continue
    v = node.value
    if isinstance(v, ast.Dict):
      es = [(k, x) for k, x in zip(v.keys, v.values) if k is not None]
    elif isinstance(v, ast.Call) and v.args and \
         hasattr(v.args[0], 'elts'):
      es = [(k, k) for k in v.args[0].elts]
    else: continue
    # the lines from the end of an entry to the end of the next are
    # the next one's: its comments and itself.  A comment is for the
    # entries under it up to the next comment
    group = []
    def close(g):
      if g and all(d for _, _, d in g):
        drop.update(range(g[0][0], g[-1][1]))
      else:
        for a, b, d in g:
          if d:
            drop.update(i for i in range(a, b)
                        if not L[i].strip().startswith('#')
                        and L[i].strip())
    prev = (v.lineno if isinstance(v, ast.Dict) else v.args[0].lineno)
    for k, x in es:
      a, b = prev, x.end_lineno
      dead = (t, repr(ast.literal_eval(k))) in gone
      if k.lineno - 1 < a:
        # two entries on a line: only both of them can go
        if group:
          p = group.pop()
          group.append((p[0], b, p[2] and dead)); n += dead
        prev = b; continue
      head = any(L[i].strip().startswith('#') for i in range(a, k.lineno-1))
      if head: close(group); group = []
      group.append((a, b, dead)); n += dead
      prev = b
    close(group)
  out = '\n'.join(l for i, l in enumerate(L) if i not in drop)
  ast.parse(out)
  open(P, 'w').write(out)
  print('%d entries, %d lines' % (n, len(drop)))
  return 0


if __name__ == '__main__':
  if sys.argv[1:2] == ['find']: sys.exit(find(*sys.argv[2:4]))
  if sys.argv[1:2] == ['cut']: sys.exit(cut(sys.argv[2]))
  print(__doc__)
