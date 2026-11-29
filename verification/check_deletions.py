# Deleting one more agent of each side: does the smaller instance have a weakly stable matching?
# Needs python-sat.  Usage: python check_deletions.py instance_n14.txt
# For each of the n^3 choices (man a, woman b, dog c) the three agents are removed, the lists keep their order,
# and a weakly stable matching of the smaller instance is searched for; every matching found is checked from
# the definition, so a "yes" does not depend on the solver or on the formula.
import sys, time
from pysat.solvers import Solver
from check_instance import read, formula, matching, blocking_triples

L, n = read(sys.argv[1])
t0 = time.time()
yes, no = 0, []
for a in range(n):
    for b in range(n):
        for c in range(n):
            rem = (a, b, c)
            L2 = []
            for s in range(3):
                t = (s + 1) % 3
                L2.append({i - (i > rem[s]): [v - (v > rem[t]) for v in L[s][i] if v != rem[t]]
                           for i in range(n) if i != rem[s]})
            with Solver(name="cadical153", bootstrap_with=formula(L2, n - 1)) as sv:
                if sv.solve():
                    X, Y = matching(sv.get_model(), n - 1)
                    assert not blocking_triples(L2, n - 1, X, Y)
                    yes += 1
                else:
                    no.append(rem)
print("%s: %d deletions of one agent of each side; %d give an instance WITH a weakly stable matching (each "
      "matching checked from the definition); %d give an instance for which the solver finds none %s (%.0f s)"
      % (sys.argv[1], n ** 3, yes, len(no), no[:10] if no else "", time.time() - t0))
