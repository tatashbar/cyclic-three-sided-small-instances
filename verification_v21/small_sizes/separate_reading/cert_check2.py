"""Second reading: own check of class certificates, faster version for size 5. Nothing imported from the folder
above; the split tree of the certificate is NOT used (this program makes its own).

Statement checked: every instance of size n whose first choices are exactly T has one of the listed matchings
weakly stable.
Variables: o(s,a,u,v) for u < v: agent a of side s ranks u above v (for u > v the literal is the negation);
transitivity clauses make each agent's relation a strict linear order. Class: T[s][a] is above everybody else.
For each listed matching M one clause: OR of t over the triples (m,w,d) with w != M(m), d != M(w), m != M(d),
where t implies the three strict preferences. A model is an instance of the class that blocks every listed
matching; UNSAT is the statement.
Own splitting: a node is a set of list beginnings. A call gets a conflict budget; if it is used up, the node is
split on the next entry of the agent with the shortest beginning (one child for each agent not yet listed, so
the children cover the node). Every model found is decoded and re-tested from the definition.
Usage: python cert_check2.py solver budget out.jsonl file1.cert.json [...]      (solver: maplechrono, glucose4, ...)
"""
import sys, json, time, itertools
from pysat.solvers import Solver


def build(n, T, MS, skip=()):
    nv = [0]
    ov = {}
    def o(s, a, u, v):
        if u > v:
            return -o(s, a, v, u)
        key = (s, a, u, v)
        if key not in ov:
            nv[0] += 1; ov[key] = nv[0]
        return ov[key]
    cl = []
    for s in range(3):
        for a in range(n):
            for u, v, w in itertools.permutations(range(n), 3):
                cl.append([-o(s, a, u, v), -o(s, a, v, w), o(s, a, u, w)])
            for v in range(n):
                if v != T[s][a]:
                    cl.append([o(s, a, T[s][a], v)])
    tv = {}
    for idx, M in enumerate(MS):
        if idx in skip:
            continue
        assert len(M) == n and all(sorted(t[side] for t in M) == list(range(n)) for side in range(3)), "not perfect"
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
                        nv[0] += 1; tv[key] = nv[0]
                        cl.append([-nv[0], o(0, m, w, Wm[m])])
                        cl.append([-nv[0], o(1, w, d, Dw[w])])
                        cl.append([-nv[0], o(2, d, m, Md[d])])
                    lits.append(tv[key])
        cl.append(lits)
    return cl, nv[0], o


def lists_from_model(model, o, n):
    pos = set(l for l in model if l > 0)
    holds = lambda lit: (lit in pos) if lit > 0 else (-lit not in pos)
    L = []
    for s in range(3):
        side = []
        for a in range(n):
            side.append(sorted(range(n), key=lambda u: -sum(1 for v in range(n) if v != u and holds(o(s, a, u, v)))))
        L.append(side)
    return L


def weakly_stable(L, M, n):
    """from the definition: no triple in which all three strictly prefer"""
    Wm = {t[0]: t[1] for t in M}; Dw = {t[1]: t[2] for t in M}; Md = {t[2]: t[0] for t in M}
    for m in range(n):
        for w in range(n):
            if L[0][m].index(w) < L[0][m].index(Wm[m]):
                for d in range(n):
                    if L[1][w].index(d) < L[1][w].index(Dw[w]) and L[2][d].index(m) < L[2][d].index(Md[d]):
                        return False
    return True


def check(path, solver_name, budget, skip=()):
    D = json.load(open(path))
    n = D["n"]; assert D["class"].startswith("tops:")
    T = json.loads(D["class"][5:]); MS = D["matchings"]
    cl, nv, o = build(n, T, MS, skip)
    t0 = time.time()
    root = {(s, a): [T[s][a]] for s in range(3) for a in range(n)}
    stack = [root]; nodes = 0; leaves = 0; inst = None
    with Solver(name=solver_name, bootstrap_with=cl) as S:
        while stack:
            pre = stack.pop(); nodes += 1
            assum = []
            for (s, a), p in pre.items():
                for j in range(1, len(p)):                      # p[0] is fixed by unit clauses
                    assum += [o(s, a, p[j], v) for v in range(n) if v not in p[:j + 1]]
            S.conf_budget(budget)
            r = S.solve_limited(assumptions=assum)
            if r is False:
                leaves += 1
                continue
            if r is True:
                inst = lists_from_model(S.get_model(), o, n)
                assert all(inst[s][a][:len(p)] == p for (s, a), p in pre.items())
                assert all(inst[s][a][0] == T[s][a] for s in range(3) for a in range(n))
                assert not any(weakly_stable(inst, M, n) for i, M in enumerate(MS) if i not in skip), "model does not block"
                break
            # budget used up: split
            cand = [k for k, p in pre.items() if len(p) < n - 1]
            assert cand, "cannot split further"
            k = min(cand, key=lambda k: (len(pre[k]), k))
            for u in range(n):
                if u not in pre[k]:
                    child = dict(pre); child[k] = pre[k] + [u]
                    stack.append(child)
    return {"file": path.replace("\\", "/").split("/")[-1], "n": n, "T": T, "matchings": len(MS) - len(skip), "vars": nv,
            "clauses": len(cl), "nodes": nodes, "leaves": leaves, "result": "SAT" if inst else "UNSAT",
            "seconds": round(time.time() - t0, 1), "instance": inst}


if __name__ == "__main__":
    solver_name, budget, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    with open(out, "a") as fh:
        for path in sys.argv[4:]:
            r = check(path, solver_name, budget)
            fh.write(json.dumps(r) + "\n"); fh.flush()
            print("%-18s n=%d matchings=%4d clauses=%6d own nodes=%3d leaves=%3d -> %s (%.1f s)" %
                  (r["file"], r["n"], r["matchings"], r["clauses"], r["nodes"], r["leaves"], r["result"], r["seconds"]), flush=True)
