"""Second reading: own check of class certificates. Nothing imported from the folder above; the split tree of
the certificate is NOT used.

Statement checked for a certificate with class T (first choices) and a list of matchings:
    every instance of size n whose first choices are exactly T has at least one of the listed matchings
    weakly stable.
Encoding (different from both earlier programs): every list is chosen among the explicit permutations.
  Y[s][a][p]   agent a of side s has the list p, p running over the (n-1)! permutations that begin with T[s][a];
               exactly one p per agent.
  q(s,a,u,v)   only if true, a ranks u above v:   q -> OR of Y[s][a][p] over the p with u before v.
  t(m,w,d,M)   only if true, (m,w,d) blocks M:    t -> q(0,m,w,M(m)), t -> q(1,w,d,M(w)), t -> q(2,d,m,M(d)).
  one clause per listed matching M: OR of t(m,w,d,M) over the triples with w != M(m), d != M(w), m != M(d).
A model is an instance of the class in which every listed matching has a blocking triple; UNSAT is the statement.
Usage: python cert_check.py solver nsplit out.jsonl file1.cert.json [file2 ...]     (nsplit: see check())
"""
import sys, json, time, itertools
from pysat.solvers import Solver


def build(n, T, MS, drop=None):
    """clauses, number of variables, and the Y variables (for decoding a model)"""
    nv = [0]
    def new():
        nv[0] += 1
        return nv[0]
    cl = []
    perms = {}
    Y = {}
    for s in range(3):
        for a in range(n):
            ps = [p for p in itertools.permutations(range(n)) if p[0] == T[s][a]]
            perms[(s, a)] = ps
            ys = [new() for _ in ps]
            Y[(s, a)] = ys
            cl.append(list(ys))
            for i in range(len(ys)):
                for j in range(i + 1, len(ys)):
                    cl.append([-ys[i], -ys[j]])
    qv = {}
    def q(s, a, u, v):
        key = (s, a, u, v)
        if key not in qv:
            x = new(); qv[key] = x
            cl.append([-x] + [y for p, y in zip(perms[(s, a)], Y[(s, a)]) if p.index(u) < p.index(v)])
        return qv[key]
    tv = {}
    for idx, M in enumerate(MS):
        if drop is not None and idx == drop:
            continue
        assert len(M) == n
        for side in range(3):
            assert sorted(t[side] for t in M) == list(range(n)), "not a perfect matching"
        Wm = {t[0]: t[1] for t in M}; Dw = {t[1]: t[2] for t in M}; Md = {t[2]: t[0] for t in M}
        lits = []
        for m in range(n):
            for w in range(n):
                if w == Wm[m]:
                    continue
                for d in range(n):
                    if d == Dw[w] or m == Md[d]:
                        continue
                    key = (m, w, d, Wm[m], Dw[w], Md[d])
                    if key not in tv:
                        t = new(); tv[key] = t
                        cl.append([-t, q(0, m, w, Wm[m])])
                        cl.append([-t, q(1, w, d, Dw[w])])
                        cl.append([-t, q(2, d, m, Md[d])])
                    lits.append(tv[key])
        cl.append(lits)
    return cl, nv[0], perms, Y


def decode(model, perms, Y, n):
    pos = set(l for l in model if l > 0)
    return [[list(next(p for p, y in zip(perms[(s, a)], Y[(s, a)]) if y in pos)) for a in range(n)] for s in range(3)]


def check(path, solver_name, nsplit):
    """nsplit = 0: one call for the whole class. nsplit = k > 0: own splitting, independent of the certificate's
    tree: one call for each choice of the complete lists of the first k agents in the order man 0, woman 0,
    dog 0 (assumptions Y = true). The exactly-one clauses make these cases cover the class."""
    D = json.load(open(path))
    n = D["n"]; assert D["class"].startswith("tops:")
    T = json.loads(D["class"][5:]); MS = D["matchings"]
    cl, nv, perms, Y = build(n, T, MS)
    t0 = time.time()
    agents = [(0, 0), (1, 0), (2, 0)][:nsplit]
    cubes = list(itertools.product(*[Y[a] for a in agents]))
    res = False; inst = None
    with Solver(name=solver_name, bootstrap_with=cl) as S:
        for cube in cubes:
            if S.solve(assumptions=list(cube)):
                res = True
                inst = decode(S.get_model(), perms, Y, n)
                break
    return {"file": path.replace("\\", "/").split("/")[-1], "n": n, "T": T, "matchings": len(MS), "vars": nv, "clauses": len(cl),
            "cases": len(cubes), "result": "SAT" if res else "UNSAT", "seconds": round(time.time() - t0, 1),
            "instance": inst}


if __name__ == "__main__":
    solver_name, nsplit, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    with open(out, "a") as fh:
        for path in sys.argv[4:]:
            r = check(path, solver_name, nsplit)
            fh.write(json.dumps(r) + "\n"); fh.flush()
            print("%-18s n=%d matchings=%4d vars=%5d clauses=%6d -> %s (%.1f s)" %
                  (r["file"], r["n"], r["matchings"], r["vars"], r["clauses"], r["result"], r["seconds"]), flush=True)
