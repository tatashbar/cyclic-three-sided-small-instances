# Independent verifier 1: a check of a cyclic three-sided instance, written separately from the other programs of
# this package, from the definition only.  Included as it was run; only this header comment was changed.
# Usage: python independent_verifier_1.py <instance file> [<instance file> ...]
# Model: men rank women, women rank dogs, dogs rank men (complete lists, best first).
# Matching: n disjoint triples (m, w, d).  A triple (m, w, d) BLOCKS iff m strictly prefers w to
# his woman, w strictly prefers d to her dog, d strictly prefers m to its man (weak stability).
import sys, itertools, random
from pysat.solvers import Cadical153, Glucose4, Minisat22


def read(path):
    men, women, dogs = {}, {}, {}
    for line in open(path, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        head, rest = line.split(":")
        kind, idx = head.split()
        lst = [int(t) for t in rest.split()]
        {"man": men, "woman": women, "dog": dogs}[kind][int(idx)] = lst
    n = len(men)
    assert len(women) == n and len(dogs) == n, "sides differ in size"
    for side in (men, women, dogs):
        assert sorted(side) == list(range(n)), "agent numbering"
        for i in range(n):
            assert sorted(side[i]) == list(range(n)), "a list is not a permutation"
    return n, [men[i] for i in range(n)], [women[i] for i in range(n)], [dogs[i] for i in range(n)]


def ranks(lists):
    n = len(lists)
    r = [[0] * n for _ in range(n)]
    for i in range(n):
        for pos, j in enumerate(lists[i]):
            r[i][j] = pos
    return r


def blocking_count(n, rm, rw, rd, sig, tau):
    # sig[m] = woman of m, tau[w] = dog of w ; man of dog d:
    man_of = [0] * n
    for m in range(n):
        man_of[tau[sig[m]]] = m
    c = 0
    for m in range(n):
        for w in range(n):
            if rm[m][w] < rm[m][sig[m]]:
                for d in range(n):
                    if rw[w][d] < rw[w][tau[w]] and rd[d][m] < rd[d][man_of[d]]:
                        c += 1
    return c


def brute_count(n, M, W, D):
    rm, rw, rd = ranks(M), ranks(W), ranks(D)
    cnt = 0
    for sig in itertools.permutations(range(n)):
        for tau in itertools.permutations(range(n)):
            if blocking_count(n, rm, rw, rd, sig, tau) == 0:
                cnt += 1
    return cnt


def clauses(n, M, W, D):
    rm, rw, rd = ranks(M), ranks(W), ranks(D)
    x = lambda m, w: 1 + m * n + w                 # man m with woman w
    y = lambda w, d: 1 + n * n + w * n + d         # woman w with dog d
    z = lambda d, m: 1 + 2 * n * n + d * n + m     # dog d with man m
    cl = []
    for v in (x, y, z):
        for i in range(n):
            cl.append([v(i, j) for j in range(n)])
            for j in range(n):
                for k in range(j + 1, n):
                    cl.append([-v(i, j), -v(i, k)])
                    cl.append([-v(j, i), -v(k, i)])
        for j in range(n):
            cl.append([v(i, j) for i in range(n)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cl.append([-x(m, w), -y(w, d), z(d, m)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                c = [x(m, w2) for w2 in range(n) if rm[m][w2] <= rm[m][w]]
                c += [y(w, d2) for d2 in range(n) if rw[w][d2] <= rw[w][d]]
                c += [z(d, m2) for m2 in range(n) if rd[d][m2] <= rd[d][m]]
                cl.append(c)
    return cl, x, y


def solve(n, M, W, D, S):
    cl, x, y = clauses(n, M, W, D)
    with S(bootstrap_with=cl) as s:
        if not s.solve():
            return None
        mod = set(l for l in s.get_model() if l > 0)
        sig = [next(w for w in range(n) if x(m, w) in mod) for m in range(n)]
        tau = [next(d for d in range(n) if y(w, d) in mod) for w in range(n)]
        return sig, tau


def sat_count(n, M, W, D):
    cl, x, y = clauses(n, M, W, D)
    cnt = 0
    with Glucose4(bootstrap_with=cl) as s:
        while s.solve():
            mod = set(l for l in s.get_model() if l > 0)
            cnt += 1
            proj = [v for m in range(n) for w in range(n) for v in (x(m, w), y(m, w))]
            s.add_clause([-v if v in mod else v for v in proj])
    return cnt


def selftest():
    rnd = random.Random(12345)
    ok = 0
    for n, reps in ((2, 30), (3, 40), (4, 6)):
        for _ in range(reps):
            M = [rnd.sample(range(n), n) for _ in range(n)]
            W = [rnd.sample(range(n), n) for _ in range(n)]
            D = [rnd.sample(range(n), n) for _ in range(n)]
            a, b = brute_count(n, M, W, D), sat_count(n, M, W, D)
            assert a == b, (n, M, W, D, a, b)
            ok += 1
    print("selftest: number of weakly stable matchings, encoding = brute force on", ok, "random instances (n = 2, 3, 4)")


if __name__ == "__main__":
    selftest()
    for path in sys.argv[1:]:
        n, M, W, D = read(path)
        rm, rw, rd = ranks(M), ranks(W), ranks(D)
        res = []
        for S in (Cadical153, Glucose4, Minisat22):
            r = solve(n, M, W, D, S)
            if r is None:
                res.append(S.__name__ + ": UNSAT")
            else:
                res.append(S.__name__ + ": SAT, blocking triples of returned matching = %d" % blocking_count(n, rm, rw, rd, *r))
        rnd = random.Random(7)
        low = min(blocking_count(n, rm, rw, rd, rnd.sample(range(n), n), rnd.sample(range(n), n)) for _ in range(2000))
        print(path.replace("\\", "/").split("/")[-1], "n =", n, "|", " ; ".join(res), "| least blocking count over 2000 random matchings:", low)
