"""Second, separately written check of a size-n "core at the top" claim (shares no code with t2_engine.py).

Input: a .matchings.json file written by t2_engine.py (n, core lists H, list of matchings).
Claim: every complete instance of size n in which core agent v (side v%3, index v//3) has list starting
with [u//3 for u in H[v]] has a weakly stable matching among the listed matchings.

Check: an own CNF, built from the definition with a different encoding (one-hot list positions instead of
pairwise orders), WITHOUT the engine's symmetry breaking, saying "an instance of the class in which every
listed matching is blocked". It must be unsatisfiable. Solved with Glucose 4 (the engine uses CaDiCaL).
Also each listed matching is checked to be a perfect matching.
"""
import sys, json, itertools, time
from pysat.solvers import Glucose4, Cadical153
from pysat.formula import IDPool

def check(path, solver='g4'):
    D = json.load(open(path)); n = D['n']; H = {int(k): v for k, v in D['H'].items()}; MS = D['matchings']
    pool = IDPool(); cl = []
    X = lambda s, a, u, k: pool.id(('x', s, a, u, k))      # agent a of side s puts u at position k
    for s in range(3):
        for a in range(n):
            for k in range(n):
                cl.append([X(s, a, u, k) for u in range(n)])
                for u, u2 in itertools.combinations(range(n), 2): cl.append([-X(s, a, u, k), -X(s, a, u2, k)])
            for u in range(n):
                cl.append([X(s, a, u, k) for k in range(n)])
                for k, k2 in itertools.combinations(range(n), 2): cl.append([-X(s, a, u, k), -X(s, a, u, k2)])
    for v, lst in H.items():
        for k, u in enumerate(lst):
            cl.append([X(v % 3, v // 3, u // 3, k)])
    # Normalisation by renaming (stated in Section 2 of the paper, without a written proof): free women (indices 3..n-1) have non-decreasing
    # first choices (dogs); then free men have non-decreasing first choices (women).
    for s in (1, 0):
        for a in range(3, n - 1):
            for u in range(n):
                for u2 in range(u):
                    cl.append([-X(s, a, u, 0), -X(s, a + 1, u2, 0)])
    def before(s, a, u, u2):   # aux -> u is before u2 in a's list
        key = ('b', s, a, u, u2)
        if key not in pool.obj2id:
            b = pool.id(key)
            # b -> for every k: x(u2,k) -> u at some position < k
            for k in range(n):
                cl.append([-b, -X(s, a, u2, k)] + [X(s, a, u, j) for j in range(k)])
        return pool.id(key)
    for M in MS:
        assert sorted(t[0] for t in M) == list(range(n)) and sorted(t[1] for t in M) == list(range(n)) \
            and sorted(t[2] for t in M) == list(range(n)), 'not a perfect matching'
        W = {t[0]: t[1] for t in M}; Dg = {t[1]: t[2] for t in M}; Mn = {t[2]: t[0] for t in M}
        lits = []
        for m in range(n):
            for w in range(n):
                for d in range(n):
                    if w == W[m] or d == Dg[w] or m == Mn[d]: continue
                    t = pool.id(('blk', m, w, d, W[m], Dg[w], Mn[d]))
                    if ('done', t) not in pool.obj2id:
                        pool.id(('done', t))
                        cl.append([-t, before(0, m, w, W[m])])
                        cl.append([-t, before(1, w, d, Dg[w])])
                        cl.append([-t, before(2, d, m, Mn[d])])
                    lits.append(t)
        cl.append(lits)
    if solver.startswith('cnf:'):   # write the formula in DIMACS and stop (for an external solver + LRAT check)
        with open(solver[4:], 'w') as f:
            f.write(f'p cnf {pool.top} {len(cl)}\n')
            for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
        return n, D.get('core'), len(MS), len(cl), None, 0.0
    S = (Glucose4 if solver == 'g4' else Cadical153)(bootstrap_with=cl)
    t = time.time(); res = S.solve()
    return n, D.get('core'), len(MS), len(cl), res, time.time() - t

if __name__ == '__main__':
    if sys.argv[1] == '--cnf':      # python check_t2.py --cnf IN.matchings.json OUT.cnf
        r = check(sys.argv[2], 'cnf:' + sys.argv[3])
        print(f'{sys.argv[2]}: n={r[0]} core={r[1]} matchings={r[2]} clauses={r[3]} -> written {sys.argv[3]}')
        sys.exit(0)
    for p in sys.argv[1:]:
        n, c, k, ncl, res, tm = check(p)
        print(f'{p}: n={n} core={c} matchings={k} clauses={ncl} -> {"SAT (claim NOT confirmed)" if res else "UNSAT (claim confirmed)"} {tm:.1f}s', flush=True)
