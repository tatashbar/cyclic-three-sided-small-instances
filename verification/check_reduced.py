# The reduced form of the structure statement (paper, Section 4): a small system that has no solution.
# Needs python-sat.  Usage:  python check_reduced.py structure_n14.txt [formula.cnf]
#
# Every agent v gets a value p(v): one entry of its prescribed top, or "out" (its partner is not in its top).
# In every matching of every completion of the tops these values satisfy:
#   (I)   two agents of one side do not have the same partner;
#   (II)  if v has u (in the top of v) and u has t (in the top of u), then t has v: p(t) = v if v is in the top
#         of t, and p(t) = out otherwise;
# and, if the matching is weakly stable in that completion,
#   (III) for no triple (m, w, d) with w in top(m), d in top(w), m in top(d) is it true that each of the three
#         has a partner that is "out" or stands below the offered agent in its top.  (Such a triple blocks in
#         every completion.)
# So if no assignment satisfies (I), (II), (III), no completion of the tops has a weakly stable matching.
import sys, itertools
from check_instance import read

OUT = -1


def system(T, n):
    var = {}
    for s in range(3):
        for v in range(n):
            for u in T[s][v] + [OUT]:
                var[(s, v, u)] = len(var) + 1
    cnf = []
    for s in range(3):
        for v in range(n):
            dom = T[s][v] + [OUT]
            cnf.append([var[(s, v, u)] for u in dom])                               # p(v) has a value
            cnf += [[-var[(s, v, a)], -var[(s, v, b)]] for a, b in itertools.combinations(dom, 2)]
        for u in range(n):                                                          # (I)
            holders = [v for v in range(n) if u in T[s][v]]
            cnf += [[-var[(s, a, u)], -var[(s, b, u)]] for a, b in itertools.combinations(holders, 2)]
    for s in range(3):                                                              # (II)
        s1, s2 = (s + 1) % 3, (s + 2) % 3
        for v in range(n):
            for u in T[s][v]:
                for t in T[s1][u]:
                    cnf.append([-var[(s, v, u)], -var[(s1, u, t)], var[(s2, t, v if v in T[s2][t] else OUT)]])
    triples = [(m, w, d) for m in range(n) for w in T[0][m] for d in T[1][w] if m in T[2][d]]
    for (m, w, d) in triples:                                                       # (III)
        cnf.append([var[(0, m, u)] for u in T[0][m][:T[0][m].index(w) + 1]] +
                   [var[(1, w, u)] for u in T[1][w][:T[1][w].index(d) + 1]] +
                   [var[(2, d, u)] for u in T[2][d][:T[2][d].index(m) + 1]])
    return cnf, len(var), len(triples)


if __name__ == "__main__":
    from pysat.solvers import Solver
    T, n = read(sys.argv[1], complete=False)
    cnf, nv, nt = system(T, n)
    print("%s: size %d; %d values, %d clauses, %d triples in condition (III)" % (sys.argv[1], n, nv, len(cnf), nt))
    for name in ("cadical153", "glucose4", "minisat22"):
        with Solver(name=name, bootstrap_with=cnf) as sv:
            print("  %s: %s" % (name, "the system HAS a solution" if sv.solve() else "the system has NO solution"))
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as f:
            f.write("p cnf %d %d\n" % (nv, len(cnf)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf))
