"""Second reading of the no-symmetry computation: own code, nothing imported from the folder above.

Part A (cover):  the split of class R. Functions t on {0..5} that are not permutations and have no i with
                 t(t(t(i))) = i; their classes under conjugation (orbits found by closing under the
                 conjugations by transpositions); the 25 listed functions lie in 25 different orbits.
Part C (own check of a class): own encoding of "some instance of the class blocks every recorded matching".
    Variables: for an agent a and two agents u < v of the next side, "a ranks u above v". The symmetry is
    built into the variables (an agent and its image share variables), not added as clauses:
       C3: agent i+2 has the list of agent i with 2 added to every entry (mod 6); C2: the same with 3;
       R : man i, woman i and dog i have the same list.
    Normal form (C2, C3): woman 0 ranks dog 0 first, dog 0 ranks man 0 first; in the lists of man 0, woman 0
    and dog 0 the first of {1,3,5} is 1 (C3), resp. the first of {1,2,4,5} is 1 and the first of {2,5} is 2 (C2).
    R: first choices t.  One clause per recorded matching: some triple blocks it.
Usage: python sym_own.py cover <r_tops6.json>
       python sym_own.py check CLASS <matchings.json> [tops=JSON] [solver=NAME] [keep=K]   (keep: first K matchings only)
"""
import sys, json, itertools, time

n = 6


# ------------------------------------------------------------------ Part A
def cover(path):
    listed = [tuple(t) for t in json.load(open(path))]
    ok = lambda t: len(set(t)) < n and all(t[t[t[i]]] != i for i in range(n))
    surv = set(t for t in itertools.product(range(n), repeat=n) if ok(t))
    def conj(t, a, b):                       # s = transposition (a b); s t s
        s = list(range(n)); s[a], s[b] = b, a
        return tuple(s[t[s[j]]] for j in range(n))
    comp = {}
    ncomp = 0
    for t in surv:
        if t in comp:
            continue
        comp[t] = ncomp; todo = [t]
        while todo:
            u = todo.pop()
            for a in range(n):
                for b in range(a + 1, n):
                    v = conj(u, a, b)
                    assert v in surv                       # the two properties are invariant
                    if v not in comp:
                        comp[v] = ncomp; todo.append(v)
        ncomp += 1
    print("functions that are not permutations and have no i with t(t(t(i))) = i: %d; conjugacy classes: %d"
          % (len(surv), ncomp))
    print("listed: %d; all among them: %s; in pairwise different classes: %s; every class has a listed one: %s"
          % (len(listed), all(t in surv for t in listed), len(set(comp[t] for t in listed)) == len(listed),
             set(comp[t] for t in listed) == set(range(ncomp))))
    # cycle types of t allowed: only cycles of length 2, 4, 5, 6 can occur
    def cyc_lengths(t):
        out = []
        seen = set()
        for i in range(n):
            x = i
            for _ in range(n):
                x = t[x]
            # x is on a cycle
            if x not in seen:
                L = 0; y = x
                while True:
                    seen.add(y); y = t[y]; L += 1
                    if y == x:
                        break
                out.append(L)
        return tuple(sorted(out))
    from collections import Counter
    print("cycle lengths of the functional graphs of the listed t:", dict(Counter(cyc_lengths(t) for t in listed)))


# ------------------------------------------------------------------ Part C
def build(CL, MS, tops=None):
    nv = [0]
    ov = {}
    def rep(s, i, u, v):
        """representative of (agent i of side s; u, v) under the class symmetry"""
        if CL == "C3":
            k = i - (i % 2)                 # agent i = (i % 2) + k, list shifted by k
            return (s, i % 2, (u - k) % n, (v - k) % n)
        if CL == "C2":
            k = i - (i % 3)
            return (s, i % 3, (u - k) % n, (v - k) % n)
        if CL == "R":
            return (0, i, u, v)
        raise SystemExit("class?")
    def o(s, i, u, v):
        s, i, u, v = rep(s, i, u, v)
        if u > v:
            return -var((s, i, v, u))
        return var((s, i, u, v))
    def var(key):
        if key not in ov:
            nv[0] += 1; ov[key] = nv[0]
        return ov[key]
    cl = []
    reps = sorted(set(rep(s, i, 0, 1)[:2] for s in range(3) for i in range(n)))
    for (s, i) in reps:
        for u, v, w in itertools.permutations(range(n), 3):
            cl.append([-o(s, i, u, v), -o(s, i, v, w), o(s, i, u, w)])
    if CL in ("C2", "C3"):
        for v in range(1, n):
            cl.append([o(1, 0, 0, v)])       # woman 0: dog 0 first
            cl.append([o(2, 0, 0, v)])       # dog 0: man 0 first
        for s in range(3):
            if CL == "C3":
                cl.append([o(s, 0, 1, 3)]); cl.append([o(s, 0, 1, 5)])
            else:
                for y in (2, 4, 5):
                    cl.append([o(s, 0, 1, y)])
                cl.append([o(s, 0, 2, 5)])
    if CL == "R":
        assert tops is not None
        for i in range(n):
            for v in range(n):
                if v != tops[i]:
                    cl.append([o(0, i, tops[i], v)])
    tv = {}
    for M in MS:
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


def decode(model, o):
    pos = set(l for l in model if l > 0)
    holds = lambda lit: (lit in pos) if lit > 0 else (-lit not in pos)
    return [[sorted(range(n), key=lambda u: -sum(1 for v in range(n) if v != u and holds(o(s, a, u, v))))
             for a in range(n)] for s in range(3)]


if __name__ == "__main__":
    if sys.argv[1] == "cover":
        cover(sys.argv[2])
    else:
        from pysat.solvers import Solver
        CL = sys.argv[2]; MS = json.load(open(sys.argv[3])); tops = None; solver = "maplechrono"; keep = None
        for a in sys.argv[4:]:
            if a.startswith("tops="): tops = json.loads(a[5:])
            if a.startswith("solver="): solver = a[7:]
            if a.startswith("keep="): keep = int(a[5:])
        if keep is not None:
            MS = MS[:keep]
        cl, nv, o = build(CL, MS, tops)
        t0 = time.time()
        with Solver(name=solver, bootstrap_with=cl) as S:
            r = S.solve()
            inst = decode(S.get_model(), o) if r else None
        print("class %s tops %s: %d matchings, %d variables, %d clauses, %s -> %s (%.1f s)"
              % (CL, tops, len(MS), nv, len(cl), solver, "SAT" if r else "UNSAT", time.time() - t0), flush=True)
        if inst:
            print("   instance found:", json.dumps(inst))
