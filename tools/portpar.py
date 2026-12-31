"""the whole port, by several processes

What the port makes of a theory depends on a little of what it made
of the ones before it: the names it gave their theorems, the type
parameters of their datatypes (CARRIED below), and nothing else of
the state of this program.  So that state is kept from the last
port (tmp/portstate.pkl: what each theory adds to it), a process
that does not port a theory adds what the last port says it adds,
and the theories can go to as many processes as there are.

The kept state is not trusted.  Every theory that is ported says
what it added, and where that is not what the last port said, every
theory after it is ported again with what is right, until nothing
changes.  A first port, or one with JOBS=1, is one process.
"""
import gc, os, pickle, sys, time

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import db as dbmod, port as portmod

STATE = os.environ.get('CAKE_STATE') or T + '../tmp/portstate.pkl'
CARRIED = [('db', n) for n in
           ('thmnames', 'thmbind', 'thmbind_thy', 'thmbind_name',
            'thmbind_many', 'ty_params')] + \
          [('port', 'DEF_BODY')]
LISTS = ('EMITTED', 'EMITTED_DEFS', 'OVERTAKEN', 'MISFITS')


def holder(db, w):
  return db if w == 'db' else portmod


def copy(x):
  return {k: pickle.dumps(v) for k, v in x.items()} \
    if isinstance(x, dict) else set(x)


def state(db):
  return [copy(getattr(holder(db, w), n)) for w, n in CARRIED]


def added(old, new):
  """what a theory did to each table: a dict of the keys it set, a
     set of the ones it took away (or added, where the table is a
     set)"""
  out = []
  for a, b in zip(old, new):
    if isinstance(b, dict):
      out.append(({k: v for k, v in b.items() if a.get(k) != v},
                  {k for k in a if k not in b}))
    else:
      out.append((b - a, a - b))
  return out


def add(db, delta):
  for (w, n), (new, gone) in zip(CARRIED, delta):
    x = getattr(holder(db, w), n)
    if isinstance(x, dict):
      for k in gone: x.pop(k, None)
      for k, v in new.items(): x[k] = pickle.loads(v)
    else:
      x |= new; x -= gone


def one(db, thy, old):
  """port a theory: what it said, what it added, and the state
     after it"""
  lens = [len(getattr(portmod, n)) for n in LISTS]
  t0 = time.time()
  r = {'warn': [], 'fail': None, 'failed': 0}
  try:
    p, r['warn'], _ = portmod.port(thy, db)
    r['failed'] = open(p).read().count('PORT FAILED')
  except Exception as e:
    r['fail'] = '%s' % e
  new = state(db)
  r['time'] = time.time() - t0
  r['added'] = added(old, new)
  r['lists'] = [getattr(portmod, n)[k:] for n, k in zip(LISTS, lens)]
  return r, new


def worker(db, order, mine, was, fd):
  out = {}
  cur = state(db)
  for thy in order:
    if thy in mine:
      out[thy], cur = one(db, thy, cur)
    else:
      add(db, was[thy]['added'])
      cur = state_after(cur, was[thy]['added'])
  with os.fdopen(fd, 'wb') as f: pickle.dump(out, f)


def state_after(cur, delta):
  for x, (new, gone) in zip(cur, delta):
    if isinstance(x, dict):
      for k in gone: x.pop(k, None)
      x.update(new)
    else:
      x |= new; x -= gone
  return cur


def share(todo, was, jobs):
  """the theories, the slow ones first, each to the process that
     has the least to do"""
  bins = [[0, i, set()] for i in range(jobs)]
  for thy in sorted(todo, key=lambda t: -was[t]['time']):
    b = min(bins, key=lambda b: b[:2])
    b[0] += was[thy]['time']; b[2].add(thy)
  return [b[2] for b in bins if b[2]]


def run(db, order, todo, was, jobs):
  sys.stdout.flush(); sys.stderr.flush()
  kids = []
  for mine in share(todo, was, jobs):
    r, w = os.pipe()
    pid = os.fork()
    if not pid:
      code = 1
      try:
        os.close(r)
        worker(db, order, mine, was, w)
        code = 0
      except BaseException:
        import traceback; traceback.print_exc()
      sys.stdout.flush(); sys.stderr.flush()
      os._exit(code)
    os.close(w); kids.append((pid, r))
  out = {}
  for pid, r in kids:
    with os.fdopen(r, 'rb') as f: data = f.read()
    _, st = os.waitpid(pid, 0)
    if st: raise RuntimeError('a process of the port died')
    out.update(pickle.loads(data))
  return out


def port_all(ml=None, jobs=None):
  """port every theory of the load order (into `ml` where that is
     given); the results by theory, in the order"""
  if ml: portmod.ML = ml
  jobs = jobs or int(os.environ.get('JOBS', '3'))
  db = dbmod.Db()
  # the sources stay for the whole port, so the collector need not
  # walk them again and again
  gc.collect(); gc.freeze(); gc.set_threshold(100000, 50, 50)
  order = [t for t, _, _ in dbmod.load_order()]
  try:
    was = pickle.load(open(STATE, 'rb'))
  except (OSError, EOFError, pickle.PickleError):
    was = {}
  if jobs == 1 or any(t not in was for t in order):
    res = {}
    cur = state(db)
    for thy in order: res[thy], cur = one(db, thy, cur)
  else:
    res = {}
    todo = order
    while todo:
      new = run(db, order, set(todo), was, jobs)
      off = [t for t in todo if new[t]['added'] != was[t]['added']]
      res.update(new)
      was = dict(was, **new)
      # what comes after the first theory that added something
      # else has been ported on the wrong state
      todo = order[order.index(off[0]) + 1:] if off else []
      if off:
        print('%s adds something new: %d theories again'
              % (off[0], len(todo)), file=sys.stderr)
  os.makedirs(os.path.dirname(STATE) or '.', exist_ok=True)
  with open(STATE + '.new', 'wb') as f:
    pickle.dump({t: {k: res[t][k] for k in ('added', 'time')}
                 for t in order}, f)
  os.replace(STATE + '.new', STATE)
  for i, n in enumerate(LISTS):
    getattr(portmod, n)[:] = [x for t in order
                              for x in res[t]['lists'][i]]
  # and this process has the state of the whole port, as one that
  # ported it all would
  if jobs != 1:
    for thy in order: add(db, res[thy]['added'])
  return db, order, res
