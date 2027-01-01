#!/usr/bin/env python3
"""does every statement of the port have the constants that HOL4's has?

     tools/hol4/compare.py tmp/port-consts.txt [-v]

   (tools/hol4/dumpport.ml writes the file.)  A name that the port
   reads as another constant than HOL4 does, or as a variable, shows
   here even where the statement typechecks.  What the two systems
   write differently (a case split, a let, a pattern, a numeral) is
   left out."""
import collections, importlib.util, os, re, sys
T = os.path.dirname(os.path.abspath(__file__)) + '/'
C = T + '../../'
sys.path.insert(0, C + 'tools'); sys.path.insert(0, T)
import db as dbmod, hterm, overrides, totext
sp = importlib.util.spec_from_file_location('hol4_names', T + 'names.py')
names = importlib.util.module_from_spec(sp); sp.loader.exec_module(names)

NOISE = set(r'''= /\ \/ ==> ~ ! ? ?! @ T F , LET LET_END GABS GEQ _MATCH
  _FUNCTION _SEQPATTERN _UNGUARDED_PATTERN _GUARDED_PATTERN CONS NIL
  NUMERAL BIT0 BIT1 BIT2 _0 ZERO 0 CHR UNCURRY COND SUC one GSPEC SETSPEC
  IN ARB K I o FST SND literal_case PMATCH PMATCH_ROW the_value ASCII
  PMATCH_ROW_COND PMATCH_INCOMPLETE EMPTY INSERT UNIV'''.split())


# one constant under the names of the two systems (and what the port
# writes another notion with: MEM x l is x IN set_of_list l)
SAME = dict(x.rsplit('=', 1) for x in '''n2w=word w2n=val set_of_list=MEM
  sum_INL=INL sum_INR=INR FOLDR=ITLIST TL=hol4_TL ##=PAIR_MAP
  w2w=word_zx FUPDATE=|+ FUPDATE_LIST=|++ abs=int_abs word_lsl=word_shl
  word_lsr=word_ushr word_asr=word_ishr word_1comp=word_not
  word_2comp=word_neg FAPPLY=fmap_apply ===>=FUN_REL FUNPOW=ITER
  fdomsub=\\\\ i2w=iword hol4_C=C int_neg=-- real_lte=real_le
  word_lt=word_ilt word_le=word_ile word_gt=word_igt
  word_ge=word_ige word_lo=word_ult word_ls=word_ule word_hi=word_ugt
  word_hs=word_uge word_concat=@@ w2i=ival
  /=real_div int_mod=integer_int_mod gcd=num_gcd isPREFIX=IS_PREFIX
  word_extract=>< word_quot=word_udiv inv=real_inv fcp_index=word_index
  SET_TO_LIST=list_of_set range=set_relation_range
  domain=set_relation_domain semantics=semantics_semantics'''.split())


def main():
  sys.setrecursionlimit(100000)
  port = {}
  for l in open(sys.argv[1]):
    n, cs, fv = l.rstrip('\n').split('\t')
    port[n] = {x.rsplit(':', 1)[0] for x in cs.split()}, fv.split()
  db = dbmod.Db()
  totext.read_types()
  cons = {k: {c for _, c in v} for k, v in totext.CONS.items()}
  isc = {name_ for v in totext.CONS.values() for _, name_ in v}
  known = {t for t, _, _ in db.order}

  def name(a, c):
    m = re.match(r'recordtype\.(\w+)\.seldef\.(\w+)$', c)
    if m:
      ty = m.group(1)
      return db.rename.get((a, ty), ty) + '_' + m.group(2)
    if (a, c) in db.rename: return db.rename[a, c]
    if a in known: return c
    return overrides.NAME_MAP.get(c) or hterm.NAME_MAP.get(c) or c

  recs = {'mk_' + db.rename.get((a, b), b) for a, b in db.recs}
  pairs, tot, same = collections.defaultdict(list), 0, 0
  for thy, path, kind in db.order:
    f = C + 'tmp/hol4/%s.txt' % thy
    if kind != 'cakeml' or not os.path.exists(f): continue
    for l in open(f, encoding='ascii'):
      t, nm, k, x = l.rstrip('\n').split('\t', 3)
      # (the induction theorem of a definition is not one statement in
      # the two systems)
      if k == 'type' or nm.endswith('_ind'): continue
      nm = names.LOC.sub('', nm)
      p = port.get(dbmod.short_thy(thy) + '_' + nm) or port.get(nm)
      if p is None: continue
      cs = set(names.CON.findall(x))
      opt = set()
      for a, c in cs:
        if c.endswith('_CASE'): opt |= {name(a, d) for d in
                                        cons.get((a, c[:-5]), ())}
      cs = {(a, totext.unesc(chr(34) + c + chr(34))) for a, c in cs}
      h = {name(a, c) for a, c in cs if not c.endswith('_CASE')}
      # HOL4 has every constructor of a type where the source has a
      # wildcard
      opt |= {name(a, c) for a, c in cs if c in isc}
      # a constructor of a record is a name of the port's own
      mine = p[0] - recs
      mine = {c for c in mine if not re.search(r'_(CASE|size\d*)$', c)}
      h = {c for c in h if not re.search(r'_size$', c)}
      h = {SAME.get(c, c) if c not in mine else c for c in h}
      if len(mine) < len(p[0]):
        h = {c for c in h if not c.endswith('_fupd')}
      less = h - mine - opt - NOISE
      more = mine - h - opt - NOISE
      tot += 1
      if not less and not more: same += 1; continue
      pairs[' '.join(sorted(less)), ' '.join(sorted(more))].append(
        thy + '.' + nm)
  print('%d theorems compared, %d with the same constants' % (tot, same))
  for (a, b), l in sorted(pairs.items(), key=lambda x: -len(x[1])):
    print('%5d  HOL4: %-30s PORT: %-30s %s' % (
      len(l), a[:200], b[:200], ' '.join(l if '-v' in sys.argv else l[:2])))


if __name__ == '__main__': main()
