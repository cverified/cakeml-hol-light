"""the phrases of a file of the port, each one on its own

  python3 -I tools/tolerant.py <file of the port> <out> [mark]

A theorem of the port is a plain `let foo = prove (`...`, tac);;`,
so a statement that HOL Light cannot read is an error of the file
and the phrases after it do not load -- which is what the port
wants of a finished file, and not what a harvest wants: the
harvest has to see **every** statement that does not read, not
the first one of each file.

This writes a copy of the file in which every theorem phrase is
wrapped in a `try', so that the one that fails is logged (its name,
the file and the message, to tmp/unstated.txt) and the file loads
on with TRUTH in its place.  With `mark' every phrase also gets a
marker, as tools/locate.py writes them.

The copy is for a harvest only.  Nothing of it goes into ml/.
"""
import sys, re, os

# tmp/unstated.txt and tmp/mark.txt are the reports of a run.  An
# abstract (tools/bin/abstractall) is the loop and a run the audit
# (CLAUDE.md), so the two may be going at once: CAKE_UNSTATED and
# CAKE_MARK give the abstract reports of its own.
UNSTATED = os.environ.get('CAKE_UNSTATED', 'unstated.txt')
MARKFILE = os.environ.get('CAKE_MARK', 'mark.txt')

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

T = os.path.dirname(os.path.abspath(__file__)) + '/'
TMP = T + '../tmp/'

PRELUDE = """let cake_mark s =
  let ch = open_out_gen [Open_append; Open_creat] 0o644
            "%(tmp)s%(markfile)s" in
  output_string ch (s ^ "\\n"); close_out ch;;

let cake_log_unstated nm e =
  let ch = open_out_gen [Open_append; Open_creat] 0o644
            "%(tmp)s%(unstated)s" in
  output_string ch ("%(file)s\t" ^ nm ^ "\t" ^ e ^ "\n");
  close_out ch;
  print_string ("NOT STATED " ^ nm ^ ": " ^ e ^ "\n");;

(* the statement is read again with the overloads of the record
   fields taken away, here where the file stands: what counts as a
   field overload grows as the port defines its records, so the
   answer of a session that holds the whole port is not the answer
   here *)
let cake_unstated nm mk e =
  (* a statement that reads on its own is one whose proof failed,
     which is not what this harvest is about *)
  (try let _ = mk () in
       cake_log_unstated nm ("PROOF " ^ e)
   with _ ->
     (try let tm = cake_as_vars mk in
          let vs = map (fun v -> fst(dest_var v) ^ " " ^
                                 string_of_type (type_of v))
                       (frees tm) in
          cake_log_unstated nm ("AS_VARS |" ^ String.concat "|" vs)
      with Failure e2 -> cake_log_unstated nm ("NO " ^ e ^ " / " ^ e2)
         | Invalid_argument e2 ->
             cake_log_unstated nm ("NO " ^ e ^ " / " ^ e2)));;

(* the same of a block that reads its statement with the overloads
   taken away already: there the failure is the proof's unless
   even that read does not work, and a statement that reads
   plainly as well does not need the entry at all *)
let cake_unstated_v nm mk e =
  (try let _ = cake_as_vars mk in
       (try let _ = mk () in
            cake_log_unstated nm ("PROOF PLAINOK " ^ e)
        with _ -> cake_log_unstated nm ("PROOF " ^ e))
   with Failure e2 -> cake_log_unstated nm ("NO " ^ e ^ " / " ^ e2)
      | Invalid_argument e2 ->
          cake_log_unstated nm ("NO " ^ e ^ " / " ^ e2));;
"""

# a theorem of the port, with the `prove' on its line or on the
# next one where the binding is too long for one line
HEAD = re.compile(r"^let ([A-Za-z_][A-Za-z_0-9']*) =\n?\s*prove\n",
                  re.M)


def tolerant(phrase, name):
  """the phrase with its `prove' in a try"""
  body = phrase.rstrip()
  assert body.endswith(';;'), body[-40:]
  body = body[:-2].rstrip()
  pat = r"^let (%s) =(\n?\s*)prove\n" % re.escape(name)
  h = re.search(pat, body, re.M)
  body = re.sub(pat, r"let \1 =\2try prove\n", body, count=1,
                flags=re.M)
  # the statement of the block, so that the handler can read it
  # again with the overloads taken away.  The comments of the
  # source stand before the head and one of them may hold a quote
  # of its own, so the search starts at the head of the theorem
  # and not at the start of the phrase
  start = h.start() if h else 0
  m = re.search(r'\(\s*(?:cake_as_vars \(fun \(\) ->\s*)?'
                r'(`.*?`)\s*\)?\s*,', body[start:], re.S)
  stmt = m.group(1) if m else '`T`'
  # the block that reads its statement with the overloads taken
  # away has its own handler
  fn = ('cake_unstated_v'
        if 'cake_as_vars (fun () ->' in body[start:start + 400]
        else 'cake_unstated')
  return (body + '\n  with e ->\n'
          '    (%s "%s" (fun () ->\n%s)\n'
          '       (Printexc.to_string e); TRUTH);;'
          % (fn, name, stmt))


# the heads that tools/derive.py writes: a phrase whose value
# one of them computes is a theorem, and a theorem that does not
# come out is logged where a statement that does not read is.
# Every other phrase is left alone -- it introduces a constant or
# a type, or it is not a theorem at all
def value_heads():
  import derive as d
  out = {'CONV_RULE', 'CAKE_EVAL', 'CAKE_INST', 'el', 'map',
         'ASSUME', 'cake_rules', 'cake_ind', 'cake_cases'}
  out |= set(d.SIMPLE)
  for t in (d.LIST_FN, d.TERM_RULE, d.TERMS_RULE, d.THM_RULE,
            d.THMS_RULE, d.SS_RULE):
    out |= {v.split()[0] for v in t.values()}
  out |= {v for v, _ in d.CONV.values()}
  out |= {v for v in d.CONV_WRAP.values()}
  return out


VALUES = value_heads()

# a phrase that binds one name to the value of an expression,
# which is what the port writes for a theorem that HOL4 states as
# the value of one (tools/derive.py)
VALUE = re.compile(r"^let ([A-Za-z_][A-Za-z_0-9']*) =\s*"
                   r"([A-Za-z_][A-Za-z_0-9'.]*)", re.M)


def tolerant_value(phrase, name):
  """the phrase with its expression in a try: a theorem that does
     not come out is logged and the file loads on with TRUTH"""
  body = phrase.rstrip()
  assert body.endswith(';;'), body[-40:]
  body = body[:-2].rstrip()
  body = re.sub(r"^let (%s) =" % re.escape(name),
                r"let \1 =\n  try" , body, count=1, flags=re.M)
  return (body + '\n  with e ->\n'
          '    (cake_log_unstated "%s" ("VALUE " ^'
          ' Printexc.to_string e); TRUTH);;' % name)


def SKIP(name):
  """is this a theorem that another session reads?  Set by
     tools/mkdriver.py"""
  return False


def main():
  src, out = sys.argv[1], sys.argv[2]
  mark = len(sys.argv) > 3 and sys.argv[3] == 'mark'
  text = open(src).read()
  parts = re.split(r'(?<=;;)\n', text)
  res = [PRELUDE % {'tmp': TMP, 'file': src,
                    'unstated': UNSTATED, 'markfile': MARKFILE}]
  n = 0
  for p in parts:
    if not p.strip():
      res.append(p); continue
    n += 1
    # the comments of the source stand before the `let', so the
    # head of a theorem is not at the start of the phrase
    m = HEAD.search(p)
    if m and SKIP(m.group(1)):
      q = 'let %s = TRUTH;;\n' % m.group(1)
    elif m:
      q = tolerant(p, m.group(1)) + '\n'
    else:
      v = VALUE.search(p)
      q = (tolerant_value(p, v.group(1)) + '\n'
           if v and v.group(1) != '_' and v.group(2) in VALUES
           else p)
    if mark:
      lab = p.strip().split('\n')[0][:60]
      lab = lab.replace('\\', '\\\\').replace('"', "'")
      q = 'cake_mark "%d: %s";;\n%s' % (n, lab, q)
    res.append(q)
  open(out, 'w').write('\n'.join(res))
  print(n)


if __name__ == '__main__':
  main()
