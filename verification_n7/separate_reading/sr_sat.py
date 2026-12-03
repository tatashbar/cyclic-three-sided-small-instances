"""Method C: a clause encoding, own, checked by solvers; with model counting for controls.

Variables: x[m][w] (man m has woman w), y[w][d] (woman w has dog d), z[d][m] (dog d has man m).
Clauses: each of x, y, z is a permutation matrix; z is the composition (x[m][w] and y[w][d]
imply z[d][m]); and for every triple (m, w, d) and every choice of a woman w' that m ranks below
w, a dog d' that w ranks below d and a man m' that d ranks below m:
    not x[m][w']  or  not y[w][d']  or  not z[d][m'].
(The triple (m, w, d) blocks exactly when m's woman is some such w', w's dog some such d' and
d's man some such m'.)
"""
from pysat.solvers import Solver


def encode(lists):
    n = len(lists[0])
    X = lambda m, w: 1 + m * n + w
    Y = lambda w, d: 1 + n * n + w * n + d
    Z = lambda d, m: 1 + 2 * n * n + d * n + m
    cl = []
    for V in (X, Y, Z):
        for i in range(n):
            cl.append([V(i, j) for j in range(n)])
            cl.append([V(j, i) for j in range(n)])
            for j in range(n):
                for j2 in range(j + 1, n):
                    cl.append([-V(i, j), -V(i, j2)])
                    cl.append([-V(j, i), -V(j2, i)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cl.append([-X(m, w), -Y(w, d), Z(d, m)])
    for m in range(n):
        lm = lists[0][m]
        for w in range(n):
            worse_w = lm[lm.index(w) + 1:]
            lw = lists[1][w]
            for d in range(n):
                worse_d = lw[lw.index(d) + 1:]
                ld = lists[2][d]
                worse_m = ld[ld.index(m) + 1:]
                for w2 in worse_w:
                    for d2 in worse_d:
                        for m2 in worse_m:
                            cl.append([-X(m, w2), -Y(w, d2), -Z(d, m2)])
    return cl, 3 * n * n, (X, Y)


def sat_status(lists, solver_names=("cadical153", "glucose4", "minisat22", "lingeling")):
    cl, nv, _ = encode(lists)
    res = {}
    for name in solver_names:
        with Solver(name=name, bootstrap_with=cl) as s:
            res[name] = s.solve()
    return res, nv, len(cl)


def sat_count(lists, limit=10 ** 6):
    """Number of weakly stable matchings by model enumeration (blocking each model on x and y)."""
    cl, nv, (X, Y) = encode(lists)
    n = len(lists[0])
    proj = [X(m, w) for m in range(n) for w in range(n)] + [Y(w, d) for w in range(n) for d in range(n)]
    cnt = 0
    with Solver(name="glucose4", bootstrap_with=cl) as s:
        while s.solve():
            model = set(l for l in s.get_model() if l > 0)
            cnt += 1
            if cnt >= limit:
                break
            s.add_clause([-v for v in proj if v in model])
    return cnt
