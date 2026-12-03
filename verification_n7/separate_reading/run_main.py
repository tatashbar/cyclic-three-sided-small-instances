"""Main check of the instance. Usage: python run_main.py <instance file> [py]"""
import sys
import time
import numpy as np
from sr_core import (read_instance, ranks_of, search_families, search_families_py,
                     histogram_all, all_perms, blocking_triples)
from sr_sat import sat_status, sat_count

path = sys.argv[1]
lists, problems = read_instance(path)
n = len(lists[0])
print("file:", path)
print("well formed:", not problems, "| lists:", sum(len(s) for s in lists), "| n =", n)
for p in problems:
    print("  PROBLEM:", p)
if problems:
    sys.exit(1)
R = ranks_of(lists)

print("\nA. family-by-family search with pruning (compiled), from each side, bound 1")
for rot, name in ((0, "men first"), (1, "women first"), (2, "dogs first")):
    t = time.time()
    out, nodes = search_families(R[rot], R[(rot + 1) % 3], R[(rot + 2) % 3], n, 1)
    print("  %-11s: matchings with 0 blocking triples = %d, with exactly 1 = %d, nodes = %d (%.1f s)"
          % (name, out[0], out[1], nodes, time.time() - t))
t = time.time()
out0, nodes0 = search_families(R[0], R[1], R[2], n, 0)
print("  men first, bound 0: weakly stable = %d, nodes = %d (%.1f s)" % (out0[0], nodes0, time.time() - t))

if len(sys.argv) > 2 and sys.argv[2] == "py":
    print("\nA'. the same search in plain Python (no compiler), men first, bound 0")
    t = time.time()
    outp, nodesp = search_families_py(R[0].tolist(), R[1].tolist(), R[2].tolist(), n, 0)
    print("  weakly stable = %d, nodes = %d (%.1f s)" % (outp[0], nodesp, time.time() - t))

print("\nB. all pairs of permutations, no pruning")
t = time.time()
perms = all_perms(n)
hist = histogram_all(R[0], R[1], R[2], n, perms)
tot = hist.sum(axis=0)
print("  matchings enumerated:", int(tot.sum()), "(expected %d)" % (len(perms) ** 2))
nz = [(j, int(c)) for j, c in enumerate(tot) if c]
print("  number of matchings by number of blocking triples (first 8):", nz[:8])
print("  least number of blocking triples:", nz[0][0], "| largest:", nz[-1][0], "(%.1f s)" % (time.time() - t))

print("\nC. clause encoding")
res, nv, nc = sat_status(lists)
print("  %d variables, %d clauses;" % (nv, nc), ", ".join("%s: %s" % (k, "SAT" if v else "UNSAT") for k, v in res.items()))

print("\nThe matching with one blocking triple given in the note (women of the men, dogs of the women):")
wm, dw = [2, 1, 0, 4, 3, 5, 6], [0, 1, 2, 3, 5, 4, 6]
print("  blocking triples of that matching:", blocking_triples(lists, wm, dw))
