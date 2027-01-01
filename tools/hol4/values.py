#!/usr/bin/env python3
"""write tools/hol4/values.txt, the statements that HOL4 computes and
   the port only points at, from the dumps of tools/bin/hol4dump:

     tools/hol4/values.py <port>

   <port> is a port without the table (ml/, or what tools/dryport.py
   writes); every pointer of it whose theory has been dumped gives a
   line `theory TAB name TAB quotation', which tools/hol4values.py
   reads, and so does every theorem that tools/hol4/printed.txt names.
   The lines that are there already are kept."""
import os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import totext

PTR = re.compile(r'\(\* HOL4 (?:(?!\*\)).)*?a theorem that HOL4 states as'
                 r' the value of an ML expression: (\S+)\s*\*\)')


# the statements in which nothing but a constant says the size of a word
SIZES = {('word_bignumProof', 'evaluate_mc_iop'),
         ('data_to_word_memoryProof', 'memory_rel_WordOp64_alt')}

SRC = {}


def defs(thy):
  """the definitions of a source"""
  if not SRC:
    import glob
    for p in glob.glob(totext.C + 'cakeml-src/**/*Script.sml',
                       recursive=True):
      SRC[os.path.basename(p)[:-10]] = p
  if thy not in SRC: return ()
  if not isinstance(SRC[thy], set):
    SRC[thy] = set(re.findall(r'^Definition\s+([^\s:\[]+)',
                              open(SRC[thy]).read(), re.M))
  return SRC[thy]


def main():
  sys.setrecursionlimit(100000)
  out = {}
  if os.path.exists(T + 'values.txt'):
    for l in open(T + 'values.txt'):
      thy, n, t = l.rstrip('\n').split('\t', 2)
      out[thy, n] = t
  totext.read_types()
  new, none, nodump = 0, [], set()
  # and the statements that the port's own rendering gets wrong
  printed = {}
  if os.path.exists(T + 'printed.txt'):
    for l in open(T + 'printed.txt'):
      if l.strip(): printed.setdefault(l.split()[0], []).append(l.split()[1])
  # a statement that is there is printed again: the port has no
  # pointer for it any more, and this printer may have changed
  old = {}
  for thy, n in out: old.setdefault(thy, []).append(n)
  for a, _, fs in sorted(os.walk(sys.argv[1])):
    for f in sorted(fs):
      if not f.endswith('.ml'): continue
      thy = f[:-3]
      ns = PTR.findall(re.sub(r'\s+', ' ',
                              open(os.path.join(a, f)).read()))
      ns += printed.get(thy, []) + old.get(thy, [])
      ns = list(dict.fromkeys(ns))
      if not ns: continue
      if not os.path.exists(totext.C + 'tmp/hol4/%s.txt' % thy):
        nodump.add(thy); continue
      d = totext.dump(thy)
      for n in ns:
        if n not in d: none.append(thy + '.' + n); continue
        t = totext.Text(sizes=(thy, n) in SIZES)
        out[thy, n] = (t.definition if n in defs(f[:-3]) else t.theorem)(
          totext.read(d[n]))
        new += 1
  with open(T + 'values.txt', 'w') as g:
    for (thy, n), t in sorted(out.items()):
      g.write('%s\t%s\t%s\n' % (thy, n, t))
  print('%d statements, %d of them now; %d not in the dump of their'
        ' theory; %d theories not dumped'
        % (len(out), new, len(none), len(nodump)))
  for n in none: print('  not in the dump: ' + n)


if __name__ == '__main__': main()
