# Standalone check of an instance of three-sided stable matching with cyclic preferences (complete lists).
# Needs python-sat.  Usage:  python check_instance.py instance_n14.txt [formula.cnf]
#
# File format: lines "man i: w w w ...", "woman i: d d d ...", "dog i: m m m ..." (best first; the agents of
# each side are numbered from 0).  A triple (man m, woman w, dog d) BLOCKS a matching when m prefers w to his
# woman, w prefers d to her dog, and d prefers m to its man (all three strictly).  A matching with no blocking
# triple is weakly stable.  The formula built here is satisfiable exactly when one exists (paper, Section 4).
import sys


def read(path, complete=True):
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path):
        if line[0] != "#" and ":" in line:
            head, lst = line.split(":")
            kind, idx = head.split()
            rows[kind][int(idx)] = [int(v) for v in lst.split()]
    L = [rows["man"], rows["woman"], rows["dog"]]
    n = len(L[0])
    assert all(sorted(L[s]) == list(range(n)) for s in range(3)), "each side needs lists 0..n-1"
    for s in range(3):
        for i in range(n):
            assert len(set(L[s][i])) == len(L[s][i]) and all(0 <= v < n for v in L[s][i]), "bad list"
            assert not complete or len(L[s][i]) == n, "a list is not a permutation of the next side"
    return L, n


def formula(L, n):
    x = lambda s, i, j: 1 + s * n * n + i * n + j               # agent i of side s is matched to j (next side)
    g = lambda s, i, j: 1 + 3 * n * n + s * n * n + i * n + j   # only if: i's partner is j or ranked above j
    cnf = []
    for s in range(3):
        for i in range(n):
            cnf.append([x(s, i, j) for j in range(n)])
            cnf.append([x(s, j, i) for j in range(n)])
            cnf += [[-x(s, i, a), -x(s, i, b)] for a in range(n) for b in range(a)]
            cnf += [[-x(s, a, i), -x(s, b, i)] for a in range(n) for b in range(a)]
            for pos, j in enumerate(L[s][i]):
                cnf.append([-g(s, i, j)] + [x(s, i, w) for w in L[s][i][:pos + 1]])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cnf.append([-x(0, m, w), -x(1, w, d), x(2, d, m)])    # the three pairings form triples
                cnf.append([g(0, m, w), g(1, w, d), g(2, d, m)])       # the triple (m, w, d) does not block
    return cnf


def matching(model, n):
    """X[m] = woman of man m, Y[w] = dog of woman w, from a model of the formula"""
    X = [next(j for j in range(n) if model[i * n + j] > 0) for i in range(n)]
    Y = [next(j for j in range(n) if model[n * n + i * n + j] > 0) for i in range(n)]
    return X, Y


def blocking_triples(L, n, X, Y):
    """the definition, word for word"""
    rank = [[{v: p for p, v in enumerate(L[s][i])} for i in range(n)] for s in range(3)]
    Z = [None] * n
    for m in range(n):
        Z[Y[X[m]]] = m
    return [(m, w, d) for m in range(n) for w in range(n) for d in range(n)
            if rank[0][m][w] < rank[0][m][X[m]] and rank[1][w][d] < rank[1][w][Y[w]] and rank[2][d][m] < rank[2][d][Z[d]]]


if __name__ == "__main__":
    from pysat.solvers import Solver
    L, n = read(sys.argv[1])
    cnf = formula(L, n)
    print("%s: size %d, %d variables, %d clauses" % (sys.argv[1], n, 6 * n * n, len(cnf)))
    for name in ("cadical153", "glucose4", "minisat22"):
        with Solver(name=name, bootstrap_with=cnf) as sv:
            if sv.solve():
                X, Y = matching(sv.get_model(), n)
                print("  %s: a weakly stable matching EXISTS; blocking triples of the one returned, by the "
                      "definition: %d" % (name, len(blocking_triples(L, n, X, Y))))
            else:
                print("  %s: NO weakly stable matching (formula unsatisfiable)" % name)
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as f:
            f.write("p cnf %d %d\n" % (6 * n * n, len(cnf)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf))
