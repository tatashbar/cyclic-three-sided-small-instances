# Plain check from the definition.  No formula, no solver, no pruning.
#
# Model (Lerner arXiv 2107.10102, abstract: a matching is nonstable "if one can find a man, a woman, and a dog,
# which belong to different triples and prefer each other to their current partners"):
#   men rank women, women rank dogs, dogs rank men.  Matching = n disjoint triples (man, woman, dog).
#   Triple (m, w, d) blocks  <=>  m ranks w strictly above his woman, AND w ranks d strictly above her dog,
#   AND d ranks m strictly above its man.   (All three strictly: a triple of the matching never blocks.)
#
# python brute.py all <file>                      enumerate all (n!)^2 matchings, count those with no blocking triple
# python brute.py one <file> "<X>" "<Y>"          test one matching: X[m] = woman of man m, Y[w] = dog of woman w
import sys, time
import numpy as np
try:
    from numba import njit
except ImportError:                                   # plain Python fallback (slow)
    def njit(*args, **kwargs):
        return (lambda f: f) if not (len(args) == 1 and callable(args[0])) else args[0]


def read(path):
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path):
        if line.startswith("#") or ":" not in line:
            continue
        head, lst = line.split(":")
        kind, idx = head.split()
        rows[kind][int(idx)] = [int(v) for v in lst.split()]
    n = len(rows["man"])
    assert len(rows["woman"]) == n and len(rows["dog"]) == n
    rank = np.zeros((3, n, n), np.int64)          # rank[side, agent, other] = position in the list, 0 = first
    for s, kind in enumerate(("man", "woman", "dog")):
        for i in range(n):
            assert sorted(rows[kind][i]) == list(range(n)), "list of %s %d is not a permutation" % (kind, i)
            for pos, other in enumerate(rows[kind][i]):
                rank[s, i, other] = pos
    return n, rank


def blocking_triples_python(n, rank, X, Y):
    """pure Python, the definition word for word; returns the list of blocking triples"""
    assert sorted(X) == list(range(n)) and sorted(Y) == list(range(n))
    Z = [None] * n                                 # Z[d] = man of dog d
    for m in range(n):
        Z[Y[X[m]]] = m
    out = []
    for m in range(n):
        for w in range(n):
            for d in range(n):
                if rank[0, m, w] < rank[0, m, X[m]] and rank[1, w, d] < rank[1, w, Y[w]] and rank[2, d, m] < rank[2, d, Z[d]]:
                    out.append((m, w, d))
    return out


@njit(cache=True)
def _next_perm(a, n):
    i = n - 2
    while i >= 0 and a[i] > a[i + 1]:
        i -= 1
    if i < 0:
        return False
    j = n - 1
    while a[j] < a[i]:
        j -= 1
    a[i], a[j] = a[j], a[i]
    lo, hi = i + 1, n - 1
    while lo < hi:
        a[lo], a[hi] = a[hi], a[lo]
        lo += 1
        hi -= 1
    return True


@njit(cache=True)
def enumerate_all(n, rank):
    """all (n!)^2 matchings; returns (number of matchings, number with no blocking triple, first such X, Y)"""
    X = np.arange(n)
    Z = np.zeros(n, np.int64)
    total = 0
    stable = 0
    fx = np.full(n, -1, np.int64)
    fy = np.full(n, -1, np.int64)
    while True:
        Y = np.arange(n)
        while True:
            total += 1
            for m in range(n):
                Z[Y[X[m]]] = m
            blocked = False
            for m in range(n):
                rm = rank[0, m, X[m]]
                for w in range(n):
                    if rank[0, m, w] < rm:
                        rw = rank[1, w, Y[w]]
                        for d in range(n):
                            if rank[1, w, d] < rw and rank[2, d, m] < rank[2, d, Z[d]]:
                                blocked = True
                                break
                    if blocked:
                        break
                if blocked:
                    break
            if not blocked:
                stable += 1
                if stable == 1:
                    fx[:] = X
                    fy[:] = Y
            if not _next_perm(Y, n):
                break
        if not _next_perm(X, n):
            break
    return total, stable, fx, fy


if __name__ == "__main__":
    mode, path = sys.argv[1], sys.argv[2]
    n, rank = read(path)
    if mode == "one":
        X = [int(v) for v in sys.argv[3].replace(",", " ").split()]
        Y = [int(v) for v in sys.argv[4].replace(",", " ").split()]
        bt = blocking_triples_python(n, rank, X, Y)
        print("%s, size %d: matching X=%s Y=%s has %d blocking triples%s"
              % (path, n, X, Y, len(bt), "" if not bt else ", first (man, woman, dog) = %s" % (bt[0],)))
    else:
        t0 = time.time()
        total, stable, fx, fy = enumerate_all(n, rank)
        print("%s, size %d: %d matchings enumerated, %d with no blocking triple (%.0f s)%s"
              % (path, n, total, stable, time.time() - t0,
                 "" if stable == 0 else "; first: X=%s Y=%s" % (list(fx), list(fy))), flush=True)
