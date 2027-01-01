"""the names that the port means as constants and has no constant of

  python3 -I tools/lostnames.py <file with the constants of a session>

A name of the shape `<theory>_<name>' in a quotation of `ml/' is how
the port says which theory a constant is of, so it is a constant.  One
that the session does not have is read as a variable, and then a
statement typechecks and says nothing.  (A file that broke off has not
made its constants: those theories are to be named after the first
argument, and are left out.)
"""
import os, re, sys, collections

T = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, T)
import nohol4

ML = T + '../ml/'


def main():
  consts = {l.strip() for l in open(sys.argv[1])}
  skip = set(sys.argv[2:])
  thys = set()
  files = []
  for dp, _, fs in os.walk(ML):
    for f in sorted(fs):
      if f.endswith('.ml'):
        thys.add(f[:-3]); files.append(os.path.join(dp, f))
  short = {t.replace('Lang', '').replace('Sem', '') for t in thys}
  bad = collections.Counter(); where = {}
  for p in files:
    code = nohol4.code_free(open(p, encoding='utf-8').read())
    for m in re.finditer(r'`([^`]*)`', code):
      q = re.sub(r'"[^"]*"', '', m.group(1))
      for i in set(re.findall(r"(?<![\w'])[A-Za-z][\w']*", q)):
        if i in consts: continue
        h = [t for t in thys if i.startswith(t + '_')]
        if not h or max(h, key=len) in skip: continue
        # a type is no constant
        if re.search(r"(?:[:#>(,)]|\))\s*%s(?![\w'])" % re.escape(i), q) \
           and not re.search(r'%s [\w(]' % re.escape(i), q): continue
        bad[i] += 1
        where.setdefault(i, (os.path.relpath(p, ML),
                             code[:m.start()].count('\n') + 1))
  for i, k in bad.most_common():
    print('%5d  %-40s %s:%d' % ((k, i) + where[i]))
  return len(bad)


if __name__ == '__main__': sys.exit(1 if main() else 0)
