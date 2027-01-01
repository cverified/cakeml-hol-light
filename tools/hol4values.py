"""the statements that HOL4 computes and the port cannot, as HOL4
   prints them (tools/hol4/values.py writes the table, from what
   tools/bin/hol4dump prints): (theory, name) -> a quotation of
   HOL4 with the theory of every constant written out"""
import os

F = os.path.dirname(os.path.abspath(__file__)) + '/hol4/values.txt'


def read():
  out = {}
  if os.path.exists(F):
    for l in open(F):
      thy, nm, t = l.rstrip('\n').split('\t', 2)
      out[thy, nm] = t
  return out


def printed():
  """the theorems whose statement the port takes from that table
     although the source writes it: what its own rendering makes of
     them HOL Light does not read"""
  f = F.replace('values.txt', 'printed.txt')
  if not os.path.exists(f): return set()
  return {tuple(l.split()) for l in open(f) if l.strip()}


def made():
  """the constants that ML code of a source makes and that no block of
     it defines, from tools/hol4/made.py: (theory, block) -> what goes
     before that block, as (constant, kind, quotation)"""
  out = {}
  f = F.replace('values.txt', 'made.txt')
  if os.path.exists(f):
    for l in open(f):
      thy, b, c, k, t = l.rstrip('\n').split('\t', 4)
      out.setdefault((thy, b), []).append((c, k, t))
  return out


def types():
  """the variables whose type a statement of a source does not say and
     its HOL4 theory does (a theorem about characters that the port would
     have about anything), from tools/hol4/types.py"""
  out = {}
  f = F.replace('values.txt', 'types.txt')
  if os.path.exists(f):
    for l in open(f):
      thy, nm, *vs = l.rstrip('\n').split('\t')
      out[thy, nm] = list(zip(vs[::2], vs[1::2]))
  return out


VALUES = read()
TYPES = types()
MADE = made()
PRINTED = printed()
# the texts that are HOL4's print and not a source's
TEXTS = set(VALUES.values()) | {t for v in MADE.values() for _, _, t in v}
