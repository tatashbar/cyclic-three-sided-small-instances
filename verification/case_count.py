# How large are simple case analyses of the reduced system?  (paper, Section 7, first item)
# Needs python-sat.  Usage: python case_count.py structure_n14.txt [cap]
# A case analysis: draw the forced consequences (unit propagation on the clauses of check_reduced.py); if there is
# a contradiction the case is closed; otherwise take the first agent, in a fixed order, among those with the fewest
# values left, and open one case for each of its values.  The program counts the closed cases and stops at `cap`.
# Five orders of the agents are tried: by index, core agents first, and three pseudo-random orders.
import sys, random
from pysat.solvers import Solver
from check_instance import read
from check_reduced import system, OUT

T, n = read(sys.argv[1], complete=False)
cap = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
cnf, nv, nt = system(T, n)
var = {}
for s in range(3):
    for v in range(n):
        for u in T[s][v] + [OUT]:
            var[(s, v, u)] = len(var) + 1
solver = Solver(name="minisat22", bootstrap_with=cnf)


def count(decisions, order, limit):
    ok, lits = solver.propagate(assumptions=decisions)
    if not ok:
        return 1
    lits = set(lits)
    best = None
    for (s, v) in order:
        dom = [u for u in T[s][v] + [OUT] if -var[(s, v, u)] not in lits]
        if len(dom) >= 2 and (best is None or len(dom) < len(best[2])):
            best = (s, v, dom)
            if len(dom) == 2:
                break
    total = 0
    for u in best[2]:
        total += count(decisions + [var[(best[0], best[1], u)]], order, limit - total)
        if total > limit:
            return total
    return total


agents = [(s, v) for s in range(3) for v in range(n)]
core_first = [(s, v) for s in range(3) for v in range(3)] + [(s, v) for s in range(3) for v in range(3, n)]
orders = [("index order", agents), ("core agents first", core_first)] + \
         [("pseudo-random order %d" % k, random.Random(k).sample(agents, len(agents))) for k in range(3)]
for label, order in orders:
    c = count([], order, cap)
    print("%-22s closed cases: %s" % (label, c if c <= cap else "more than %d (stopped)" % cap))
