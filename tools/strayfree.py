#!/usr/bin/env python3
"""the free names of the theorems of the port that HOL4 does not have

     tools/strayfree.py tmp/abs-raw0.out

   What an abstract prints says which names of every theorem are free
   (the FREE line before it).  A free name of a theorem has to be a
   variable of HOL4's statement (tmp/hol4/<theory>.txt); one that is not
   is a constant that the port does not have, or a field of a record that
   it did not recognize, and the theorem does not say what it should.
   The ones that HOL4 has as a constant are marked.  For a theory that
   has no dump only the names that look like no variable are listed."""
import collections, os, re, sys

C = os.path.dirname(os.path.abspath(__file__)) + '/../'
# a variable that the port had to give another name, and the variables
# that HOL4 makes up for a wildcard
OTHER = re.compile(r"_\d+$|v\d+$")
ODD = re.compile(r'^\?_|_CASE$|_fupd$|_side$|_REL$|^(\w{3,}_)\1')


def dump(thy):
  f = C + 'tmp/hol4/%s.txt' % thy
  if not os.path.exists(f): return None
  out = {}
  for l in open(f, encoding='ascii'):
    _, n, k, t = l.rstrip('\n').split('\t', 3)
    out[n] = (set(re.findall(r'\(V "([^"]+)"', t)),
              set(re.findall(r'\(C \S+ "([^"]+)"', t)))
  return out


def main():
  f = free = None
  dumps, n = {}, 0
  for l in open(sys.argv[1], errors='replace'):
    if l.startswith('CAKEFILE'):
      f = os.path.basename(l.split()[1])[:-3]
    elif l.startswith('FREE '): free = l.split()[1:]
    else:
      m = re.match(r'val (\S+)', l)
      if not m or not free: continue
      if f not in dumps: dumps[f] = dump(f)
      nm, d = m.group(1), dumps[f]
      if d is None or nm not in d and nm.replace(f + '_', '', 1) not in d:
        bad = [x for x in free if ODD.search(x)]
      else:
        vs, cs = d.get(nm) or d[nm.replace(f + '_', '', 1)]
        bad = [x + ('!' if x in cs else '') for x in free
               if x not in vs and x.rstrip("'") not in vs
               and not OTHER.match(x)
               and re.sub(r"\d+('?)$", r'\1', x) not in
               {re.sub(r"\d+('?)$", r'\1', v) for v in vs}]
      if bad: n += 1; print('%s.%s: %s' % (f, nm, ' '.join(bad)))
      free = None
  print('%d theorems with a stray free name' % n)


if __name__ == '__main__': main()
