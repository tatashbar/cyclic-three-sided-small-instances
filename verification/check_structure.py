# Check of the structure form: the lists are prescribed only at the top; EVERY completion is covered.
# Needs python-sat.  Usage:
#   python check_structure.py structure_n14.txt                 is there a completion with a weakly stable matching?
#   python check_structure.py structure_n14.txt --minimal       shorten each top by its last entry, one at a time
#   python check_structure.py structure_n14.txt formula.cnf     also write the formula (DIMACS)
#
# structure file: as an instance file, but each list holds only the prescribed top (possibly nothing).
# A COMPLETION puts the remaining agents of the next side below the top, in any order.
# Formula (paper, Section 4): the variables of check_instance.py plus, for each agent i and each pair a < b of
# agents of the next side, a variable "i ranks a above b"; these variables form a linear order that extends the
# prescribed top.  It is satisfiable exactly when SOME completion has a weakly stable matching.
import sys
from check_instance import read, blocking_triples


def formula(L, n):
    count = [0]

    def new():
        count[0] += 1
        return count[0]

    x = [[[new() for j in range(n)] for i in range(n)] for s in range(3)]
    g = [[[new() for j in range(n)] for i in range(n)] for s in range(3)]
    o = [[{(a, b): new() for a in range(n) for b in range(a + 1, n)} for i in range(n)] for s in range(3)]
    above = lambda s, i, a, b: o[s][i][(a, b)] if a < b else -o[s][i][(b, a)]       # i ranks a above b
    cnf = []
    for s in range(3):
        for i in range(n):
            cnf.append([x[s][i][j] for j in range(n)])
            cnf.append([x[s][j][i] for j in range(n)])
            cnf += [[-x[s][i][a], -x[s][i][b]] for a in range(n) for b in range(a)]
            cnf += [[-x[s][a][i], -x[s][b][i]] for a in range(n) for b in range(a)]
            for a in range(n):                                     # a linear order: no cyclic triple
                for b in range(a + 1, n):
                    for c in range(b + 1, n):
                        cnf.append([-above(s, i, a, b), -above(s, i, b, c), above(s, i, a, c)])
                        cnf.append([above(s, i, a, b), above(s, i, b, c), -above(s, i, a, c)])
            pos = {v: p for p, v in enumerate(L[s][i])}
            for a in pos:                                          # the prescribed top
                for b in range(n):
                    if b != a and (b not in pos or pos[a] < pos[b]):
                        cnf.append([above(s, i, a, b)])
            for u in range(n):                                     # g only if: partner is u or ranked above u
                clause = [-g[s][i][u], x[s][i][u]]
                for w in range(n):
                    if w != u:
                        y = new()
                        cnf += [[-y, x[s][i][w]], [-y, above(s, i, w, u)]]
                        clause.append(y)
                cnf.append(clause)
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cnf.append([-x[0][m][w], -x[1][w][d], x[2][d][m]])
                cnf.append([g[0][m][w], g[1][w][d], g[2][d][m]])
    return cnf, count[0], x, above


def completion_and_matching(model, n, x, above):
    val = lambda lit: (model[abs(lit) - 1] > 0) == (lit > 0)
    L = [[sorted(range(n), key=lambda u: sum(1 for w in range(n) if w != u and val(above(s, i, w, u))))
          for i in range(n)] for s in range(3)]
    X = [next(j for j in range(n) if val(x[0][i][j])) for i in range(n)]
    Y = [next(j for j in range(n) if val(x[1][i][j])) for i in range(n)]
    return L, X, Y


if __name__ == "__main__":
    from pysat.solvers import Solver
    T, n = read(sys.argv[1], complete=False)
    total = sum(len(T[s][i]) for s in range(3) for i in range(n))
    if "--minimal" in sys.argv:
        bad = 0
        for s in range(3):
            for i in range(n):
                if T[s][i]:
                    T2 = [dict(T[0]), dict(T[1]), dict(T[2])]
                    T2[s][i] = T[s][i][:-1]
                    cnf, nv, x, above = formula(T2, n)
                    with Solver(name="cadical153", bootstrap_with=cnf) as sv:
                        ok = sv.solve()
                        if ok:
                            L, X, Y = completion_and_matching(sv.get_model(), n, x, above)
                            ok = (all(L[t][j][:len(T2[t][j])] == T2[t][j] for t in range(3) for j in range(n))
                                  and not blocking_triples(L, n, X, Y))
                    bad += not ok
        nonempty = sum(1 for s in range(3) for i in range(n) if T[s][i])
        print("%s: %d lists have a nonempty top; shortened by the last entry, %d of them admit a completion with a "
              "weakly stable matching (each checked from the definition)" % (sys.argv[1], nonempty, nonempty - bad))
    else:
        cnf, nv, x, above = formula(T, n)
        print("%s: size %d, %d prescribed entries of %d; formula with %d variables, %d clauses"
              % (sys.argv[1], n, total, 3 * n * n, nv, len(cnf)))
        for name in ("cadical153", "glucose4", "minisat22"):
            with Solver(name=name, bootstrap_with=cnf) as sv:
                print("  %s: %s" % (name, "SOME completion has a weakly stable matching" if sv.solve()
                                    else "NO completion has a weakly stable matching (formula unsatisfiable)"))
        if len(sys.argv) > 2:
            with open(sys.argv[2], "w") as f:
                f.write("p cnf %d %d\n" % (nv, len(cnf)) + "".join(" ".join(map(str, c)) + " 0\n" for c in cnf))
