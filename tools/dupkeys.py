#!/usr/bin/env python3
"""the keys that a table of tools/overrides.py has twice: Python keeps
   the last one and says nothing, so the first is without effect"""
import ast, os, sys

P = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'overrides.py')
bad = 0
for n in ast.walk(ast.parse(open(P).read())):
  if not isinstance(n, ast.Dict): continue
  seen = {}
  for k in n.keys:
    if k is None: continue
    d = ast.dump(k)
    if d in seen:
      bad += 1
      print('%d and %d: %s' % (seen[d], k.lineno, ast.unparse(k)))
    seen[d] = k.lineno
sys.exit(bad != 0)
