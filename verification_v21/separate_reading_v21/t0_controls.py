"""Controls of the reader's own tools: the three methods agree with each other and with a slow count made
directly from the definition, on random instances; a perturbed unsolvable instance becomes solvable."""
import random, itertools, sys
from own_cyc3 import *
random.seed(2026_12_03)
def rnd(n): return [[random.sample(range(n), n) for _ in range(n)] for _ in range(3)]
def slow_count(inst):
    n = len(inst[0]); c = 0
    for sig in itertools.permutations(range(n)):
        for tau in itertools.permutations(range(n)):
            if not blocking_triples(inst, [(m, sig[m], tau[m]) for m in range(n)]): c += 1
    return c
agree = 0
for n, reps in ((2, 40), (3, 40), (4, 12)):
    for _ in range(reps):
        I = rnd(n); tot, st, one = enumerate_all(I); sc = slow_count(I)
        f, nodes = search(I); s1 = sat(I, "cadical195"); s2 = sat(I, "glucose4")
        assert st == sc and (f == 1) == (st > 0) == (s1 is not None) == (s2 is not None), (n, I)
        agree += 1
print("random instances of sizes 2, 3, 4: all methods agree on", agree, "instances (numbers of weakly stable matchings equal a count made from the definition)")
cnt = 0
for n in (5, 6, 7):
    for _ in range(20):
        I = rnd(n); f, nodes = search(I); s1 = sat(I, "cadical195")
        assert (f == 1) == (s1 is not None); cnt += 1
        if n <= 6:
            tot, st, one = enumerate_all(I); assert (st > 0) == (f == 1)
print("random instances of sizes 5, 6, 7: search and formula agree on", cnt, "(enumeration too for sizes 5, 6)")
I7 = read_instance(sys.argv[1])
print("published I_7: enumeration", enumerate_all(I7), "; search", search(I7), "; formula cadical195", "UNSAT" if sat(I7, "cadical195") is None else "SAT")
# perturbations of I_7: swap two adjacent entries of one list; count how many of the 126 stay unsolvable
uns = 0; tot = 0
for s in range(3):
    for i in range(7):
        for k in range(6):
            J = [[l[:] for l in side] for side in I7]; J[s][i][k], J[s][i][k + 1] = J[s][i][k + 1], J[s][i][k]
            tot += 1; a = search(J)[0]; b = sat(J, "glucose4")
            assert (a == 1) == (b is not None)
            uns += (a == 0)
print("the", tot, "exchanges of adjacent entries of I_7: unsolvable", uns, ", solvable", tot - uns, "(search and formula agree on all)")
