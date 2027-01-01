#!/usr/bin/env python3
"""the free variables of HOL4's statements as HOL Light reads them (the
   lines HOL4FREE of tools/hol4/samecheck.ml, in the file given) that
   are constants in HOL4: what the port has not, or calls otherwise

     tools/hol4/free.py tmp/same-free.out"""
import collections, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import totext

VAR = re.compile(r'\(V "((?:[^"\\]|\\\d\d\d)*)"')


def main():
  miss = collections.defaultdict(list)
  dumps = {}
  for l in open(sys.argv[1], encoding='latin-1'):
    if not l.startswith('HOL4FREE '): continue
    _, nm, *vs = l.split()
    thy, n = nm.split('.', 1)
    if thy not in dumps: dumps[thy] = totext.dump(thy)
    own = set(VAR.findall(dumps[thy].get(n, '')))
    for v in vs:
      # (the port renames a variable with a prime, or a suffix)
      if v not in own and v.rstrip("'") not in own and \
         re.sub(r"['\d]+$", '', v) not in {re.sub(r"['\d]+$", '', o)
                                           for o in own}:
        miss[v].append(nm)
  for v, l in sorted(miss.items(), key=lambda x: -len(x[1])):
    print('%4d %s: %s' % (len(l), v, ' '.join(l[:3])))


if __name__ == '__main__': main()
