#!/usr/bin/env python3
"""the data of the five machine models of HOL4 that L3 generated

     tools/l3model.py <the l3-machine-code directory of HOL4>

   The scripts of the models (x64Script.sml, arm8Script.sml, ...) build
   their types by calling the ML of HOL4's Import library: Construct makes
   datatypes and Record makes a record.  This reads those calls and writes

     tools/l3.json           what tools/db.py has to know: the datatypes
                             with their constructors and the records with
                             their fields
     ml/lib/<model>.ml       the types, and after them the functions of the
                             model and of its step theory that the port
                             uses, from tools/extra/<model>.ml

   Every name has the model in front of it, unless it has that already.
   Where that gives the name of a constant of the CakeML sources, NAMES
   says another.

   Only the types are written that the state of the machine, its
   instructions or ROOTS need."""
import json, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
MODELS = {  # model -> the types besides the state and the instructions
  'x64': ['Zinst', 'Zeflags', 'Zsize'],
  'arm8': ['instruction', 'MachineCode'],
  'arm': ['instruction', 'MachineCode'],
  'mips': ['instruction'],
  'riscv': ['instruction'],
}
# the names that the prefix alone would give to two constants
NAMES = {('x64', 'encode'): 'x64_model_encode'}
TOK = re.compile(r'\(\*.*?\*\)|"(?:[^"\\]|\\.)*"|[()\[\],]|[\w\'@]+', re.S)


def parse(ts, i):
  """one SML expression out of the tokens: a list, a tuple, a string, or
     a constructor applied to one"""
  t = ts[i]
  if t in '([':
    end = ')' if t == '(' else ']'
    out, i = [], i + 1
    while ts[i] != end:
      x, i = parse(ts, i); out.append(x)
      if ts[i] == ',': i += 1
    if t == '(' and len(out) == 1: return out[0], i + 1
    return (tuple(out) if t == '(' else out), i + 1
  if t[0] == '"': return t[1:-1], i + 1
  if t.isdigit(): return int(t), i + 1
  if ts[i + 1][0] in '("' or ts[i + 1].isdigit():
    x, j = parse(ts, i + 1)
    return {t: x}, j
  if ts[i + 1][0] not in ')],': return {t: {ts[i + 1]: None}}, i + 2
  return {t: None}, i + 1


def calls(src):
  for m in re.finditer(r'^val _ = (Construct|Record)\b(.*?)^;', src,
                       re.M | re.S):
    ts = [t for t in TOK.findall(m.group(2)) if not t.startswith('(*')]
    x, i = parse(ts, 0)
    assert i == len(ts), ts[i:]
    if m.group(1) == 'Record': yield 'rec', x[0], x[1]
    else:
      yield 'con', None, x


def main():
  root = sys.argv[1].rstrip('/') + '/'
  js = {}
  for model, roots in MODELS.items():
    src = open('%s%s/model/%sScript.sml' % (root, model, model)).read()
    groups = [g for g in calls(src)]
    P = lambda n: n if n.startswith(model + '_') else model + '_' + n
    clean = lambda n: n.replace('@', '_')
    used = set()

    port = [True]

    def ty(t, p=0):
      (k, a), = t.items()
      if k in ('F1', 'F4', 'F8', 'F16', 'F32', 'F64', 'F128'):
        return '(%s)word' % k[1:]
      if k == 'FTy': return '(%d)word' % a
      if k == 'bTy': return 'bool'
      if k == 'nTy': return 'num'
      if k == 'iTy': return 'int'
      if k == 'sTy': return '(char)list'
      if k == 'uTy': return '1'
      if k == 'vTy': return '(bool)list'
      if k == 'CTy': used.add(a); return P(a) if port[0] else a
      if k == 'STy':
        s = ty(a, 1) + '->bool'
        return '(%s)' % s if p else s
      if k == 'LTy': return '(%s)list' % ty(a)
      if k == 'OTy': return '(%s)option' % ty(a)
      if k == 'PTy':
        s = '%s#%s' % (ty(a[0], 2), ty(a[1], 1))
        return '(%s)' % s if p > 1 else s
      if k == 'ATy':
        s = '%s->%s' % (ty(a[0], 1), ty(a[1]))
        return '(%s)' % s if p else s
      raise ValueError(k)

    def hol4ty(t):
      port[0] = False
      x = ty(t); port[0] = True
      return x

    # the types, each group with what it uses
    made, raw = [], {}
    for kind, n, body in groups:
      used = set()
      if kind == 'rec':
        raw[n] = [(clean(f), hol4ty(t)) for f, t in body]
        made.append((['%s' % n], used, ('rec', n, [
          (clean(f), ty(t)) for f, t in body])))
      else:
        for d, cs in body:
          raw[d] = [(clean(c), [hol4ty(a) for a in args]) for c, args in cs]
        ds = [(d, [(clean(c), [ty(a) for a in args]) for c, args in cs])
              for d, cs in body]
        made.append(([d for d, _ in ds], used, ('con', ds)))
    want, todo = set(), [model + '_state'] + roots
    while todo:
      n = todo.pop()
      if n in want: continue
      want.add(n)
      hit = [u for ns, u, _ in made if n in ns]
      if not hit: raise SystemExit('%s has no type %s' % (model, n))
      for u in hit: todo += u
    out = ['''(* %s *)
(*  %s: the %s machine model.
    HOL4's examples/l3-machine-code/%s/model/%sScript.sml is a file that
    L3 generated: it builds its types and its definitions by calling the
    ML of HOL4's Import library.  The port has the types that the CakeML
    sources need (tools/l3model.py reads them) and the functions that the
    sources write, most of them without a value.  *)
(* %s *)
''' % ('=' * 56, model, {'x64': 'x86-64', 'arm8': 'ARMv8', 'arm': 'ARMv7',
                         'mips': 'MIPS', 'riscv': 'RISC-V'}[model],
       model, model, '=' * 56)]
    step = model + '_step'
    js[model] = {'ancestors': [], 'file': 'lib/%s.ml' % model,
                 'datatypes': {}, 'records': {}, 'functions': [], 'names': {}}
    js[step] = {'ancestors': [model], 'file': 'lib/%s.ml' % model,
                'datatypes': {}, 'records': {}, 'functions': [], 'names': {}}
    for ns, _, d in made:
      if not set(ns) & want: continue
      if d[0] == 'rec':
        js[model]['records'][d[1]] = raw[d[1]]
        js[model]['names'][d[1]] = P(d[1])
        out.append('let %s_FIELDS = define_record "%s"\n  [%s];;\n' % (
          P(d[1]), P(d[1]), ';\n   '.join('"%s","%s"' % f for f in d[2])))
        continue
      specs = []
      for n, cs in d[1]:
        js[model]['datatypes'][n] = raw[n]
        for c in [n] + [c for c, _ in cs]: js[model]['names'][c] = P(c)
        ls, line = [], '  %s =' % P(n)
        for i, (c, args) in enumerate(cs):
          s = ' '.join([P(c)] + [a if re.fullmatch(r'\w+', a) else
                                 '(%s)' % a if not a.startswith('(') or
                                 '#' in a or '->' in a else '(%s)' % a
                                 for a in args])
          s = ('| ' if i else '') + s
          if len(line) + 1 + len(s) > 75:
            ls.append(line); line = '     ' + s
          else: line += ' ' + s
          # a constructor of many arguments goes over more lines
          while len(line) > 75:
            j = line.rindex('#', 0, 75) + 1
            ls.append(line[:j]); line = '       ' + line[j:]
        ls.append(line)
        specs.append('\n'.join(ls))
      n = P(d[1][0][0])
      out.append('let %s_INDUCT,%s_RECURSION =\n  define_datatype\n  "%s";;\n'
                 % (n, n, ';\n'.join(specs).strip()))
    x = T + 'extra/%s.ml' % model
    if os.path.exists(x):
      text = open(x).read().rstrip()
      out.append(text + '\n')
      # a line (* HOL4 <theory>: <name> ... *) in front of the functions
      for t, ns in re.findall(r'\(\* HOL4 (\w+):([^*]*)\*\)', text):
        for n in ns.split():
          js[t]['functions'].append(n)
          js[t]['names'][n] = NAMES.get((t, n)) or P(n)
    d = os.environ.get('L3OUT', T + '../ml/lib')
    open('%s/%s.ml' % (d, model), 'w').write('\n'.join(out))
    print(model, len(js[model]['datatypes']), 'datatypes',
          len(js[model]['records']), 'records', 'longest line',
          max(len(l) for l in '\n'.join(out).split('\n')))
  json.dump(js, open(os.environ.get('L3OUT', T.rstrip('/')) + '/l3.json',
                     'w'), indent=1)


if __name__ == '__main__': main()
