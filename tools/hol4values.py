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


VALUES = read()
