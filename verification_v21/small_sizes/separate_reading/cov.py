"""Second reading, coverage of the class enumeration. Own code; nothing imported from the folder above.

A top graph of size n is T = (tm, tw, td): tm[m] = first choice (a woman) of man m, tw[w] = first choice
(a dog) of woman w, td[d] = first choice (a man) of dog d. The group G acts by renaming inside the three
sides and by rotating the sides: |G| = 3 (n!)^3. T is OPEN if no side has all first choices different
(lemma L2 does not apply) and no man m has td[tw[tm[m]]] == m (lemma L1 does not apply).

Part 1  Burnside count of the classes without rotation, from cycle types, n = 2..6.
Part 2  n = 2, 3, 4: orbits by brute force (union-find over all n^(3n) graphs under generators), with and
        without rotation; number of open graphs and of open classes.
Part 3  n = 5: (a) number of open graphs, counted directly; (b) the graphs T named in the certificate
        files: all open, pairwise non-isomorphic (own isomorphism counter), and the sum of their orbit
        sizes |G| / |Aut(T)| equals the number in (a). Then every open graph is in the orbit of one of them.
Usage: python cov.py <folder with c*.cert.json for n = 5> [<folder for n = 4> <folder for n = 3>]
"""
import sys, json, glob, itertools, math, time
from collections import Counter, defaultdict
import numpy as np
from numba import njit


# ------------------------------------------------------------------ Part 1: Burnside
def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield []
        return
    for k in range(min(n, mx), 0, -1):
        for p in partitions(n - k, k):
            yield [k] + p


def class_size(p, n):          # number of permutations of cycle type p
    z = 1
    for k, c in Counter(p).items():
        z *= k ** c * math.factorial(c)
    return math.factorial(n) // z


def fixed_functions(pa, pb):
    """Number of f: A -> B with tau(f(x)) = f(sigma(x)), sigma of cycle type pa on A, tau of type pb on B:
    each cycle of sigma of length a is sent onto a cycle of tau whose length divides a (b choices of phase)."""
    out = 1
    for a in pa:
        out *= sum(b for b in pb if a % b == 0)
    return out


def burnside_norot(n):
    tot = 0
    P = list(partitions(n))
    for p0 in P:
        for p1 in P:
            for p2 in P:
                tot += (class_size(p0, n) * class_size(p1, n) * class_size(p2, n) *
                        fixed_functions(p0, p1) * fixed_functions(p1, p2) * fixed_functions(p2, p0))
    assert tot % math.factorial(n) ** 3 == 0
    return tot // math.factorial(n) ** 3


# ------------------------------------------------------------------ Part 2: brute force for small n
@njit(cache=True)
def _find(par, x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x


@njit(cache=True)
def orbits_small(n, with_rotation):
    """Union-find over all graphs, coded as base-n numbers of 3n digits (tm, tw, td). Generators: the
    transposition (j j+1) on each side, and optionally the rotation. Returns (classes, open graphs,
    open classes)."""
    N = n ** (3 * n)
    par = np.arange(N)
    T = np.zeros((3, n), np.int64)
    U = np.zeros((3, n), np.int64)
    isopen = np.zeros(N, np.bool_)
    for code in range(N):
        c = code
        for s in range(3):
            for i in range(n):
                T[s, i] = c % n
                c //= n
        # open?
        op = True
        for s in range(3):
            seen = np.zeros(n, np.int64)
            inj = True
            for i in range(n):
                if seen[T[s, i]] == 1:
                    inj = False
                seen[T[s, i]] = 1
            if inj:
                op = False
        for m in range(n):
            if T[2, T[1, T[0, m]]] == m:
                op = False
        isopen[code] = op
        # generators
        for s in range(3):
            for j in range(n - 1):
                # swap agents j and j+1 of side s: side s as source, side s-1 as target
                for s2 in range(3):
                    for i in range(n):
                        U[s2, i] = T[s2, i]
                tmp = U[s, j]; U[s, j] = U[s, j + 1]; U[s, j + 1] = tmp
                sp = (s + 2) % 3
                for i in range(n):
                    if U[sp, i] == j:
                        U[sp, i] = j + 1
                    elif U[sp, i] == j + 1:
                        U[sp, i] = j
                c2 = 0
                for s2 in range(2, -1, -1):
                    for i in range(n - 1, -1, -1):
                        c2 = c2 * n + U[s2, i]
                a = _find(par, code); b = _find(par, c2)
                if a != b:
                    par[a] = b
        if with_rotation:
            c2 = 0
            for s2 in range(2, -1, -1):
                for i in range(n - 1, -1, -1):
                    c2 = c2 * n + T[(s2 + 1) % 3, i]
            a = _find(par, code); b = _find(par, c2)
            if a != b:
                par[a] = b
    ncls = 0; nopen = 0; nopencls = 0
    for code in range(N):
        if isopen[code]:
            nopen += 1
        if _find(par, code) == code:
            ncls += 1
    # a class is open iff its root is open (the property is invariant; checked below on all members)
    rootopen = np.zeros(N, np.int8)
    for code in range(N):
        r = _find(par, code)
        v = 1 if isopen[code] else 2
        if rootopen[r] == 0:
            rootopen[r] = v
        elif rootopen[r] != v:
            return -1, -1, -1          # openness not invariant: would be a bug
    for code in range(N):
        if par[code] == code and rootopen[code] == 1:
            nopencls += 1
    return ncls, nopen, nopencls


# ------------------------------------------------------------------ Part 3: n = 5
def count_open_graphs(n):
    """Direct count: tm, tw, td all non-injective and td(tw(tm(m))) != m for every m."""
    funcs = list(itertools.product(range(n), repeat=n))
    noninj = [f for f in funcs if len(set(f)) < n]
    comp = Counter()
    for tm in noninj:
        for tw in noninj:
            comp[tuple(tw[x] for x in tm)] += 1          # c = tw o tm : men -> dogs
    perms = list(itertools.permutations(range(n)))
    total = 0
    for c, mult in comp.items():
        forb = [set(m for m in range(n) if c[m] == d) for d in range(n)]     # td[d] must avoid forb[d]
        allf = 1
        for d in range(n):
            allf *= n - len(forb[d])
        inj = sum(1 for p in perms if all(p[d] not in forb[d] for d in range(n)))
        total += mult * (allf - inj)
    return total


def rotate(T):
    return [list(T[1]), list(T[2]), list(T[0])]


def count_isos(T, U, n):
    """Number of triples of bijections (a, b, c) of the three sides with U[s][phi_s(i)] = phi_{s+1}(T[s][i]).
    Backtracking; fixing the image of a vertex fixes the images along its forward path."""
    phi = [[-1] * n for _ in range(3)]
    used = [[False] * n for _ in range(3)]
    order = [(s, i) for s in range(3) for i in range(n)]

    def assign(s, i, x, trail):
        """try phi_s(i) = x and follow the path; False on conflict"""
        while True:
            if phi[s][i] != -1:
                return phi[s][i] == x
            if used[s][x]:
                return False
            phi[s][i] = x; used[s][x] = True; trail.append((s, i, x))
            i, x = T[s][i], U[s][x]
            s = (s + 1) % 3

    def rec(k):
        while k < len(order) and phi[order[k][0]][order[k][1]] != -1:
            k += 1
        if k == len(order):
            return 1
        s, i = order[k]
        tot = 0
        for x in range(n):
            if used[s][x]:
                continue
            trail = []
            if assign(s, i, x, trail):
                tot += rec(k + 1)
            for (s2, i2, x2) in trail:
                phi[s2][i2] = -1; used[s2][x2] = False
        return tot
    return rec(0)


def invariant(T, n):
    """cheap isomorphism invariant, rotation-free: per rotation, in-degree multisets of the sides; then min."""
    def one(V):
        return tuple(tuple(sorted(Counter(V[s]).values())) + (n - len(set(V[s])),) for s in range(3))
    a = one(T); b = one(rotate(T)); c = one(rotate(rotate(T)))
    return min(a, b, c)


def is_open(T, n):
    return all(len(set(T[s])) < n for s in range(3)) and all(T[2][T[1][T[0][m]]] != m for m in range(n))


def check_list(folder, n, n_open_graphs):
    Ts = []
    for f in sorted(glob.glob(folder + "/c*.cert.json")):
        D = json.load(open(f))
        assert D["n"] == n and D["class"].startswith("tops:") and D["status"] == "UNSAT", f
        Ts.append(json.loads(D["class"][5:]))
    print("   certificate files: %d" % len(Ts))
    assert all(is_open(T, n) for T in Ts)
    G = 3 * math.factorial(n) ** 3
    tot = 0
    auts = []
    for T in Ts:
        a = count_isos(T, T, n) + count_isos(T, rotate(T), n) + count_isos(T, rotate(rotate(T)), n)
        assert G % a == 0
        auts.append(a); tot += G // a
    # pairwise non-isomorphic (with rotation)
    buckets = defaultdict(list)
    for idx, T in enumerate(Ts):
        buckets[(invariant(T, n), auts[idx])].append(idx)
    pairs = 0; same = 0
    for b in buckets.values():
        for i, j in itertools.combinations(b, 2):
            pairs += 1
            U = Ts[j]
            for _ in range(3):
                if count_isos(Ts[i], U, n) > 0:
                    same += 1
                    break
                U = rotate(U)
    print("   all open: True; isomorphic pairs among them: %d (pairs tested after bucketing: %d)" % (same, pairs))
    print("   sum of orbit sizes |G|/|Aut| = %d ; open graphs = %d ; equal: %s" % (tot, n_open_graphs, tot == n_open_graphs))
    print("   automorphism group orders seen:", dict(sorted(Counter(auts).items())))
    return same == 0 and tot == n_open_graphs


if __name__ == "__main__":
    print("Part 1. Classes without rotation, by Burnside from cycle types")
    for n in range(2, 7):
        print("   n = %d: %d" % (n, burnside_norot(n)))
    print("Part 2. Brute force over all graphs, n = 2, 3, 4")
    small = {}
    for n in (2, 3, 4):
        t = time.time()
        a = orbits_small(n, False); b = orbits_small(n, True)
        small[n] = b
        print("   n = %d: graphs %d; classes without rotation %d, with rotation %d; open graphs %d; open classes "
              "without rotation %d, with rotation %d; direct count of open graphs %d (%.0f s)"
              % (n, n ** (3 * n), a[0], b[0], a[1], a[2], b[2], count_open_graphs(n), time.time() - t))
    print("Part 3. n = 5")
    t = time.time()
    n5 = count_open_graphs(5)
    print("   open graphs of size 5 (direct count): %d of %d (%.0f s)" % (n5, 5 ** 15, time.time() - t))
    ok = check_list(sys.argv[1], 5, n5)
    print("   COVERAGE n = 5:", "confirmed" if ok else "NOT confirmed")
    if len(sys.argv) > 2:
        print("   same test, n = 4:")
        print("   COVERAGE n = 4:", "confirmed" if check_list(sys.argv[2], 4, small[4][1]) else "NOT confirmed")
    if len(sys.argv) > 3:
        print("   same test, n = 3:")
        print("   COVERAGE n = 3:", "confirmed" if check_list(sys.argv[3], 3, small[3][1]) else "NOT confirmed")
