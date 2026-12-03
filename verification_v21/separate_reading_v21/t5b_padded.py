"""The padded files. Is each a padding (in the sense of the general lemma) of what it claims to come from, and
does it have a weakly stable matching?
Usage: python t5b_padded.py INSTANCE_I7 SECOND_INSTANCE PADDED_DIR [enum] [same=FILE_A,FILE_B ...]
PADDED_DIR holds pad_n8.txt ... pad_n12.txt and pad5_n8.txt. 'enum' adds the plain enumeration of all matchings
of the two files of size 8 (about 15 minutes each). 'same=A,B' also reports whether two instance files are equal."""
import sys, time, os
from own_cyc3 import *
pub = read_instance(sys.argv[1]); sec = read_instance(sys.argv[2]); PD = sys.argv[3]
chain = [("I_7 (published)", pub)] + [("pad_n%d.txt" % n, read_instance(os.path.join(PD, "pad_n%d.txt" % n))) for n in range(8, 13)]
for (na, a), (nb, b) in zip(chain, chain[1:]):
    n = len(b[0]); new = [b[s][n - 1] for s in range(3)]
    print("%s: size %d; padding of %s: %s; new agents' lists: %s; they rank each other first: %s" % (nb, n, na, is_padding(a, b), new, all(l[0] == n - 1 for l in new)))
p5 = read_instance(os.path.join(PD, "pad5_n8.txt"))
print("pad5_n8.txt: size 8; padding of the second size-7 instance: %s; of I_7: %s; new agents' lists: %s" % (is_padding(sec, p5), is_padding(pub, p5), [p5[s][7] for s in range(3)]))
for arg in sys.argv[4:]:
    if arg.startswith("same="):
        fa, fb = arg[5:].split(",")
        print("file %s equals file %s (as instances): %s" % (os.path.basename(fa), os.path.basename(fb), read_instance(fa) == read_instance(fb)))
files = chain[1:] + [("pad5_n8.txt", p5)]
for name, I in files:
    n = len(I[0]); t = time.time(); line = "%s (size %d):" % (name, n)
    for sv in ("cadical195", "glucose4", "minisat22"):
        line += " %s %s;" % (sv, "UNSAT" if sat(I, sv) is None else "SAT")
    cl, _ = formula(I); line += " own formula %d variables, %d clauses;" % (3 * n * n, len(cl))
    print(line, "%.0f s" % (time.time() - t)); sys.stdout.flush()
for name, I in [files[0], files[5], files[1], files[2]]:
    n = len(I[0]); t = time.time(); f, nodes = search(I, 3 * 10**9)
    print("%s (size %d): backtracking search: %s after %d nodes; %.0f s" % (name, n, {0: "no weakly stable matching", 1: "FOUND one", -1: "stopped at the node limit, undecided"}[f], nodes, time.time() - t)); sys.stdout.flush()
if "enum" in sys.argv:
    for name, I in (files[0], files[5]):
        t = time.time(); print(name, "plain enumeration (matchings, weakly stable, exactly one blocking triple):", enumerate_all(I), "%.0f s" % (time.time() - t)); sys.stdout.flush()
