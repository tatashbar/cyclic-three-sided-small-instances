"""Separate reading for version 2.1: the reader's own tools. Written from the definitions of the published note
(Section 1 of cyc3_paper.tex), without reading the checking programs of the verification package.

Model. n men, n women, n dogs. Men rank women, women rank dogs, dogs rank men (lists best first).
A matching = n triples (m, w, d). (m, w, d) blocks if m prefers w to his woman, w prefers d to her dog and
d prefers m to its man, all strictly. Weakly stable = no blocking triple.

Three independent ways to decide "is there a weakly stable matching":
  enumerate(...)   every matching, tested against the definition (numba), sizes up to 8;
  search(...)      exhaustive backtracking over partial matchings, pruned only by blocking triples whose three
                   families are already fixed (so nothing weakly stable is ever cut off);
  sat(...)         a Boolean formula written here, given to solvers of PySAT.
"""
import sys, itertools
import numpy as np
from numba import njit


def read_instance(path):
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path):
        line = line.strip()
        if not line or line[0] == "#" or ":" not in line:
            continue
        head, lst = line.split(":")
        kind, idx = head.split()
        rows[kind][int(idx)] = [int(v) for v in lst.split()]
    n = len(rows["man"])
    inst = []
    for kind in ("man", "woman", "dog"):
        assert sorted(rows[kind]) == list(range(n)), (path, kind)
        side = [rows[kind][i] for i in range(n)]
        for l in side:
            assert sorted(l) == list(range(n)), (path, kind, l)     # complete strict list
        inst.append(side)
    return inst            # inst[side][agent] = list, best first


def ranks(inst):
    n = len(inst[0])
    r = np.zeros((3, n, n), dtype=np.int64)
    for s in range(3):
        for i in range(n):
            for pos, j in enumerate(inst[s][i]):
                r[s, i, j] = pos           # smaller = better
    return r


@njit(cache=True)
def _count_blocks(n, rm, rw, rd, wom, dog_of_w, man_of_d, cap):
    """number of blocking triples of the matching, counted up to cap"""
    c = 0
    for m in range(n):
        rmm = rm[m]; cur = rmm[wom[m]]
        for w in range(n):
            if rmm[w] < cur:
                rww = rw[w]; curw = rww[dog_of_w[w]]
                for d in range(n):
                    if rww[d] < curw and rd[d, m] < rd[d, man_of_d[d]]:
                        c += 1
                        if c >= cap:
                            return c
    return c


@njit(cache=True)
def _next_perm(a, n):
    i = n - 2
    while i >= 0 and a[i] >= a[i + 1]:
        i -= 1
    if i < 0:
        return False
    j = n - 1
    while a[j] <= a[i]:
        j -= 1
    t = a[i]; a[i] = a[j]; a[j] = t
    lo = i + 1; hi = n - 1
    while lo < hi:
        t = a[lo]; a[lo] = a[hi]; a[hi] = t
        lo += 1; hi -= 1
    return True


@njit(cache=True)
def _enumerate(n, rm, rw, rd):
    """all (n!)^2 matchings: man i with woman sig[i] and dog tau[i].
    Returns (number of matchings, number weakly stable, number with exactly one blocking triple)."""
    sig = np.arange(n); total = 0; stable = 0; one = 0
    dog_of_w = np.zeros(n, np.int64); man_of_d = np.zeros(n, np.int64)
    while True:
        tau = np.arange(n)
        while True:
            for m in range(n):
                dog_of_w[sig[m]] = tau[m]; man_of_d[tau[m]] = m
            c = _count_blocks(n, rm, rw, rd, sig, dog_of_w, man_of_d, 2)
            total += 1
            if c == 0:
                stable += 1
            elif c == 1:
                one += 1
            if not _next_perm(tau, n):
                break
        if not _next_perm(sig, n):
            break
    return total, stable, one


def enumerate_all(inst):
    r = ranks(inst); n = r.shape[1]
    return _enumerate(n, r[0], r[1], r[2])


@njit(cache=True)
def _search(n, rm, rw, rd, limit):
    """Backtracking: man k = 0, 1, ... gets a free woman and a free dog. A branch is cut only when a triple
    (m, w, d) blocks whose man, woman and dog all lie in families already fixed: their partners are final, so
    every completion is blocked. Returns (found, nodes); found = 1 if a weakly stable matching exists,
    -1 if the node limit was reached."""
    wom = np.full(n, -1); dg = np.full(n, -1)            # of man k
    dog_of_w = np.full(n, -1); man_of_d = np.full(n, -1); man_of_w = np.full(n, -1)
    usedw = np.zeros(n, np.bool_); usedd = np.zeros(n, np.bool_)
    cw = np.zeros(n, np.int64); cd = np.zeros(n, np.int64)   # next choice index at depth k: cw*n+cd encoded
    code = np.zeros(n + 1, np.int64)
    k = 0; nodes = 0
    code[0] = 0
    while k >= 0:
        if k == n:
            return 1, nodes
        placed = False
        c = code[k]
        while c < n * n:
            w = c // n; d = c % n; c += 1
            if usedw[w] or usedd[d]:
                continue
            # tentatively place family (k, w, d) and test blocking triples among families 0..k that use the new one
            wom[k] = w; dg[k] = d; dog_of_w[w] = d; man_of_d[d] = k; man_of_w[w] = k
            usedw[w] = True; usedd[d] = True
            nodes += 1
            bad = False
            for m in range(k + 1):
                if bad:
                    break
                rmm = rm[m]; cur = rmm[wom[m]]
                for m2 in range(k + 1):
                    if bad:
                        break
                    w2 = wom[m2]
                    if rmm[w2] < cur:
                        rww = rw[w2]; curw = rww[dog_of_w[w2]]
                        for m3 in range(k + 1):
                            if m != k and m2 != k and m3 != k:
                                continue
                            d3 = dg[m3]
                            if rww[d3] < curw and rd[d3, m] < rd[d3, man_of_d[d3]]:
                                bad = True
                                break
            if bad:
                usedw[w] = False; usedd[d] = False
                if nodes >= limit:
                    return -1, nodes
                continue
            code[k] = c
            placed = True
            break
        if placed:
            k += 1
            if k <= n:
                code[k] = 0
        else:
            k -= 1
            if k >= 0:
                usedw[wom[k]] = False; usedd[dg[k]] = False
    return 0, nodes


def search(inst, limit=10**12):
    r = ranks(inst); n = r.shape[1]
    return _search(n, r[0], r[1], r[2], limit)


def formula(inst):
    """Own formula. Variables x[m][w] (man m with woman w), y[w][d], z[d][m]. x and y are permutation matrices;
    x[m][w] and y[w][d] imply z[d][m]; each dog has at most one man. For every triple (m, w, d) one clause says
    it does not block: m has w or better, or w has d or better, or d has m or better.
    Satisfiable exactly when a weakly stable matching exists."""
    n = len(inst[0]); M, W, D = inst
    x = lambda m, w: 1 + m * n + w
    y = lambda w, d: 1 + n * n + w * n + d
    z = lambda d, m: 1 + 2 * n * n + d * n + m
    cl = []
    for v in (x, y):
        for i in range(n):
            cl.append([v(i, j) for j in range(n)])
            cl.append([v(j, i) for j in range(n)])
            for j in range(n):
                for j2 in range(j + 1, n):
                    cl.append([-v(i, j), -v(i, j2)]); cl.append([-v(j, i), -v(j2, i)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cl.append([-x(m, w), -y(w, d), z(d, m)])
    for d in range(n):
        for m in range(n):
            for m2 in range(m + 1, n):
                cl.append([-z(d, m), -z(d, m2)])
    for m in range(n):
        for w in range(n):
            a = [x(m, w2) for w2 in M[m][:M[m].index(w) + 1]]
            for d in range(n):
                b = [y(w, d2) for d2 in W[w][:W[w].index(d) + 1]]
                c = [z(d, m2) for m2 in D[d][:D[d].index(m) + 1]]
                cl.append(a + b + c)
    return cl, (x, y, z)


def sat(inst, solver="cadical195"):
    """Returns None if unsatisfiable, else a weakly stable matching as a list of triples (checked by the definition)."""
    from pysat.solvers import Solver
    cl, (x, y, z) = formula(inst); n = len(inst[0])
    with Solver(name=solver, bootstrap_with=cl) as s:
        if not s.solve():
            return None
        mod = set(l for l in s.get_model() if l > 0)
    wom = [next(w for w in range(n) if x(m, w) in mod) for m in range(n)]
    dog = [next(d for d in range(n) if y(wom[m], d) in mod) for m in range(n)]
    mt = [(m, wom[m], dog[m]) for m in range(n)]
    assert blocking_triples(inst, mt) == []
    return mt


def blocking_triples(inst, mt):
    """directly from the definition; mt = list of triples"""
    n = len(inst[0]); M, W, D = inst
    wom = {m: w for m, w, d in mt}; dogw = {w: d for m, w, d in mt}; mand = {d: m for m, w, d in mt}
    assert len(wom) == n and len(dogw) == n and len(mand) == n
    out = []
    for m in range(n):
        for w in range(n):
            if M[m].index(w) < M[m].index(wom[m]):
                for d in range(n):
                    if W[w].index(d) < W[w].index(dogw[w]) and D[d].index(m) < D[d].index(mand[d]):
                        out.append((m, w, d))
    return out


def is_padding(base, big):
    """big (size n+1) is a padding of base (size n) in the sense of the general lemma: the new agents are the
    last index of each side; every old agent ranks the new agent of the next side last and ranks the old agents
    as in base; the lists of the three new agents are arbitrary complete lists."""
    n = len(base[0])
    if len(big[0]) != n + 1:
        return False
    for s in range(3):
        for i in range(n):
            if big[s][i][-1] != n or big[s][i][:-1] != base[s][i]:
                return False
        if sorted(big[s][n]) != list(range(n + 1)):
            return False
    return True


def pad_with(base, la, lb, lc):
    n = len(base[0])
    return [[l + [n] for l in base[0]] + [list(la)], [l + [n] for l in base[1]] + [list(lb)], [l + [n] for l in base[2]] + [list(lc)]]


def isomorphisms(I, J):
    """All isomorphisms from I to J, the sides kept or rotated (rotation r sends side s of I to side s+r of J).
    An isomorphism renames the agents of each side so that lists are carried to lists, in order.
    Fixing the image of agent 0 of side 0 fixes everything, since its list orders the whole next side."""
    n = len(I[0]); found = []
    for r in range(3):
        Jr = [J[(s + r) % 3] for s in range(3)]
        for a in range(n):
            p0 = {0: a}
            p1 = {I[0][0][k]: Jr[0][a][k] for k in range(n)}            # from the list of agent 0
            # side 1 lists give the map of side 2, side 2 lists give the map of side 0
            w = 0; p2 = {I[1][w][k]: Jr[1][p1[w]][k] for k in range(n)}
            d = 0; p0full = {I[2][d][k]: Jr[2][p2[d]][k] for k in range(n)}
            if p0full[0] != a:
                continue
            P = [p0full, p1, p2]
            ok = all(sorted(P[s].values()) == list(range(n)) for s in range(3))
            if ok:
                for s in range(3):
                    for i in range(n):
                        if [P[(s + 1) % 3][j] for j in I[s][i]] != Jr[s][P[s][i]]:
                            ok = False
            if ok:
                found.append((r, a))
    return found


if __name__ == "__main__":
    import os
    inst = read_instance(sys.argv[1]); n = len(inst[0])
    print(os.path.basename(sys.argv[1]), "size", n)
    if n <= 8:
        print("  enumeration: matchings, weakly stable, with exactly one blocking triple:", enumerate_all(inst))
    print("  search (found, nodes):", search(inst))
    for sv in ("cadical195", "glucose4", "minisat22"):
        print("  formula,", sv, ":", "UNSAT" if sat(inst, sv) is None else "SAT")
