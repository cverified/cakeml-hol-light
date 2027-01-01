#!/usr/bin/env python3
"""write tools/hol4/names.txt: which constant a name means in a block
   of a source, as HOL4 itself resolved it, from the dumps of
   tools/bin/hol4dump.

   A line is `theory TAB block TAB name TAB theory'.  A name is there
   when every constant of that name in the block is of one theory, and
   no variable of the block has it.  A record field f is there as
   fld_f (and its update as fld_f_fupd), and what it means is the
   theory and the record, thy$rec.  Only names that more than one
   theory has are written, because the others need no answer."""
import collections, glob, os, re, sys

T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
CON = re.compile(r'\(C (\S+) "((?:[^"\\]|\\\d\d\d)*)"')
VAR = re.compile(r'\(V "((?:[^"\\]|\\\d\d\d)*)"')
REC = re.compile(r'recordtype\.(\w+)\.seldef\.(.*)$')
SUF = re.compile(r'_(rules|cases|strongind|ind|def)$')


def main():
  sys.path.insert(0, C + 'tools')
  import db as dbmod
  port = {t for t, _, _ in dbmod.load_order()}
  blocks = {}        # (theory, block) -> name -> theories
  varsof = collections.defaultdict(set)
  owners = collections.defaultdict(set)
  rows = []
  for f in glob.glob(C + 'tmp/hol4/*.txt'):
    for l in open(f, encoding='ascii'):
      thy, n, k, t = l.rstrip('\n').split('\t', 3)
      if k == 'type': continue
      if thy not in port: continue
      cs = set(CON.findall(t))
      rows.append((thy, n, cs))
      varsof[thy, n] = set(VAR.findall(t))
      for a, c in cs: owners[c].add(a)
  for thy, n, cs in rows:
    for key in {n, SUF.sub('', n)}:
      e = blocks.setdefault((thy, key), collections.defaultdict(set))
      for a, c in cs:
        m = REC.match(c)
        if m: e['fld_' + m.group(2)].add(a + '$' + m.group(1))
        else: e[c].add(a if a in port else '*lib*')
      varsof[thy, key] |= varsof[thy, n]
  out = []
  for (thy, n), e in blocks.items():
    for c, ts in e.items():
      if len(ts) != 1 or c in varsof[thy, n]: continue
      if not c.startswith('fld_') and len(owners[c]) < 2: continue
      if not re.match(r"[A-Za-z_][\w']*$", c): continue
      out.append((thy, n, c, min(ts)))
  with open(T + 'names.txt', 'w') as g:
    for r in sorted(out): g.write('\t'.join(r) + '\n')
  print('%d names of %d blocks, %d theories' %
        (len(out), len({r[:2] for r in out}), len({r[0] for r in out})))


if __name__ == '__main__': main()
