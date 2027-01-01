#!/usr/bin/env python3
"""write tools/hol4/types.txt: the statements that are more general than
   the ones of HOL4 until a variable of theirs says its type, from the
   lines HOL4TYPE of hol4_types_file (tools/hol4/samecheck.ml):

     tools/hol4/types.py tmp/types.out

   A line is theory, name, variable, type, ... with tabs between them;
   the lines that are there already are kept."""
import os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import totext

VAR = re.compile(r'\(V "((?:[^"\\]|\\\d\d\d)*)"')
F = os.path.dirname(os.path.abspath(__file__)) + '/types.txt'


def main():
  out = {}
  if os.path.exists(F):
    for l in open(F):
      v = l.rstrip('\n').split('\t'); out[v[0], v[1]] = v[2:]
  for l in open(sys.argv[1], encoding='latin-1'):
    if not l.startswith('HOL4TYPE\t'): continue
    _, nm, *vs = l.rstrip('\n').split('\t')
    # (one that the checker writes with types of its own is no good)
    if '?' in ''.join(vs[1::2]): print('  left: ' + nm); continue
    thy, n = nm.split('.', 1)
    # (HOL4's f here takes two arguments and not a pair: the checker
    # compares the two after the let of a pair has become an abstraction)
    if (thy, n) == ('lexer_fun', 'lem1'): continue
    # (what is a constant in HOL4 is for tools/hol4/made.py)
    own = set(VAR.findall(totext.dump(thy).get(n, '')))
    if not set(vs[::2]) <= own:
      print('  no variable: %s %s' % (nm, ' '.join(vs[::2]))); continue
    have = out.setdefault((thy, n), [])
    for v, t in zip(vs[::2], vs[1::2]):
      if v not in have[::2]: have += [v, t]
  with open(F, 'w') as g:
    for k in sorted(out): g.write('\t'.join(list(k) + out[k]) + '\n')
  print('%d statements' % len(out))


if __name__ == '__main__': main()
