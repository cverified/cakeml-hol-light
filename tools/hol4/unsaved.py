#!/usr/bin/env python3
"""have HOL4 print the theorems that a source binds with val X = prove ...
   and never saves:

     tools/hol4/unsaved.py <file with lines theory.name>

   Each theory is copied, in the clone hol4-build/cakeml, to one that is
   called <theory>zz and that saves every named theorem after the
   declaration of it, so that nothing that stands on the theory has to be
   built again.  The targets for hol4-build/build-cakeml.sh are printed;
   tools/bin/hol4dump prints the copies then, and tools/hol4/totext.py
   reads tmp/hol4/<theory>zz.txt with tmp/hol4/<theory>.txt."""
import collections, glob, os, re, sys

B = os.path.dirname(os.path.abspath(__file__)) + '/../../hol4-build/cakeml/'
TOP = re.compile(r'^(?:val|fun|Theorem|Definition|Triviality|Overload|Type|'
                 r'Datatype|Inductive|CoInductive|local|in|end|open|\(\*|'
                 r'Finalise|Resume)(?![\w\'])', re.M)


def main():
  want = collections.defaultdict(list)
  for l in open(sys.argv[1]):
    if l.strip():
      t, n = l.strip().split('.', 1); want[t].append(n)
  src = {os.path.basename(p)[:-10]: p
         for p in glob.glob(B + '**/*Script.sml', recursive=True)}
  for t, ns in sorted(want.items()):
    if t not in src: print('no source: ' + t, file=sys.stderr); continue
    s = open(src[t], encoding='utf8').read()
    k = 0
    for n in dict.fromkeys(ns):
      m = re.search(r'^val\s+%s\s*=' % re.escape(n), s, re.M)
      if not m:
        print('no val: %s.%s' % (t, n), file=sys.stderr); continue
      e = TOP.search(s, m.end())
      i = e.start() if e else len(s)
      s = s[:i] + 'val _ = save_thm("zzlocal_%d_%s", %s);\n\n' % (
        9000 + k, n, n) + s[i:]
      k += 1
    if not k: continue
    s, c = re.subn(r'^Theory\s+%s\b' % re.escape(t), 'Theory %szz' % t, s,
                   flags=re.M)
    if c != 1: print('no Theory: ' + t, file=sys.stderr); continue
    p = src[t][:-10] + 'zzScript.sml'
    if not os.path.exists(p) or open(p, encoding='utf8').read() != s:
      with open(p, 'w', encoding='utf8') as g: g.write(s)
    print(os.path.relpath(p, B)[:-10])


if __name__ == '__main__': main()
