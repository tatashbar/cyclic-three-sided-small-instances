"""Second reading: checks that use no solver, and tests of my two encoders against them.

1. Size 3 outright: all 6^9 = 10,077,696 instances, each tested against all 36 matchings from the definition.
2. The two open classes of size 3: all 2^9 instances of each class, against the certificate's list. Then, for
   every listed matching in turn: drop it, and compare three answers to "is there an instance of the class
   that blocks all the others?": plain enumeration, encoder 1 (cert_check.py), encoder 2 (cert_check2.py).
3. One open class of size 4: all 6^12 = 2,176,782,336 instances of the class, each against the certificate's
   list, by plain enumeration.
Usage: python anchors.py <cubes3 folder> <one size-4 certificate>
"""
import sys, json, glob, itertools, time
import numpy as np
from numba import njit, prange
from pysat.solvers import Solver
import cert_check, cert_check2


@njit(cache=True)
def stable(R0, R1, R2, wm, dw, md, n):
    for m in range(n):
        lim = R0[m, wm[m]]
        for w in range(n):
            if R0[m, w] < lim:
                limw = R1[w, dw[w]]
                for d in range(n):
                    if R1[w, d] < limw and R2[d, m] < R2[d, md[d]]:
                        return False
    return True


@njit(cache=True)
def all_size3(perms, MW, MD, MM):
    """every instance of size 3: returns the number of instances with NO weakly stable matching"""
    n = 3; P = perms.shape[0]; bad = 0
    R = np.zeros((3, n, n), np.int64)
    idx = np.zeros(9, np.int64)
    total = P ** 9
    for code in range(total):
        c = code
        for k in range(9):
            idx[k] = c % P; c //= P
        for s in range(3):
            for a in range(n):
                p = perms[idx[3 * s + a]]
                for pos in range(n):
                    R[s, a, p[pos]] = pos
        ok = False
        for j in range(MW.shape[0]):
            if stable(R[0], R[1], R[2], MW[j], MD[j], MM[j], n):
                ok = True
                break
        if not ok:
            bad += 1
    return bad


@njit(parallel=True, cache=True)
def class_enum(tab, counts, MW, MD, MM, n, skip):
    """all instances of a class: tab[s, a, j] = j-th admissible list (as ranks) of agent a of side s;
    counts = number of admissible lists per agent (the same for all). Returns the number of instances in
    which no listed matching (other than index skip) is weakly stable."""
    c = counts
    na = 3 * n
    total_inner = c ** (na - 2)
    bad = np.zeros(c * c, np.int64)
    for outer in prange(c * c):
        R = np.zeros((3, n, n), np.int64)
        idx = np.zeros(na, np.int64)
        idx[0] = outer % c; idx[1] = outer // c
        for inner in range(total_inner):
            x = inner
            for k in range(2, na):
                idx[k] = x % c; x //= c
            for s in range(3):
                for a in range(n):
                    for u in range(n):
                        R[s, a, u] = tab[s, a, idx[n * s + a], u]
            ok = False
            for j in range(MW.shape[0]):
                if j != skip and stable(R[0], R[1], R[2], MW[j], MD[j], MM[j], n):
                    ok = True
                    break
            if not ok:
                bad[outer] += 1
    return bad.sum()


def arrays(MS, n):
    MW = np.zeros((len(MS), n), np.int64); MD = np.zeros((len(MS), n), np.int64); MM = np.zeros((len(MS), n), np.int64)
    for j, M in enumerate(MS):
        for (m, w, d) in M:
            MW[j, m] = w; MD[j, w] = d; MM[j, d] = m
    return MW, MD, MM


def class_table(T, n):
    c = len([p for p in itertools.permutations(range(n)) if p[0] == 0])
    tab = np.zeros((3, n, c, n), np.int64)
    for s in range(3):
        for a in range(n):
            ps = [p for p in itertools.permutations(range(n)) if p[0] == T[s][a]]
            for j, p in enumerate(ps):
                for pos, u in enumerate(p):
                    tab[s, a, j, u] = pos
    return tab, c


def sat1(n, T, MS, drop):
    cl, nv, perms, Y = cert_check.build(n, T, MS, drop=drop)
    with Solver(name="cadical153", bootstrap_with=cl) as S:
        return S.solve()


def sat2(n, T, MS, drop):
    cl, nv, o = cert_check2.build(n, T, MS, skip=(drop,))
    with Solver(name="maplechrono", bootstrap_with=cl) as S:
        return S.solve()


if __name__ == "__main__":
    t = time.time()
    perms3 = np.array(list(itertools.permutations(range(3))), np.int64)
    all36 = [[(m, s[m], tt[s[m]]) for m in range(3)] for s in itertools.permutations(range(3)) for tt in itertools.permutations(range(3))]
    bad = all_size3(perms3, *arrays(all36, 3))
    print("1. size 3, all %d instances, all 36 matchings: instances with no weakly stable matching: %d (%.0f s)"
          % (6 ** 9, bad, time.time() - t))
    print("2. the open classes of size 3")
    for f in sorted(glob.glob(sys.argv[1] + "/c*.cert.json")):
        D = json.load(open(f)); n = D["n"]; T = json.loads(D["class"][5:]); MS = D["matchings"]
        tab, c = class_table(T, n)
        A = arrays(MS, n)
        b0 = class_enum(tab, c, *A, n, -1)
        agree = 0; needed = 0
        for drop in range(len(MS)):
            e = class_enum(tab, c, *A, n, drop) > 0
            s1 = sat1(n, T, MS, drop); s2 = sat2(n, T, MS, drop)
            agree += (e == s1 == s2); needed += e
        print("   %s: T=%s, %d instances, %d matchings listed; instances with none of them stable: %d; "
              "dropping one matching: enumeration and both encoders agree in %d of %d cases (%d matchings are needed)"
              % (f.replace("\\", "/").split("/")[-1], T, c ** (3 * n), len(MS), b0, agree, len(MS), needed))
    t = time.time()
    D = json.load(open(sys.argv[2])); n = D["n"]; T = json.loads(D["class"][5:]); MS = D["matchings"]
    tab, c = class_table(T, n)
    b = class_enum(tab, c, *arrays(MS, n), n, -1)
    print("3. size 4, class %s (%s): %d instances by plain enumeration, %d matchings listed; instances with none "
          "of them weakly stable: %d (%.0f s)" % (T, sys.argv[2].replace("\\", "/").split("/")[-1], c ** (3 * n), len(MS), b, time.time() - t))
    b = class_enum(tab, c, *arrays(MS, n), n, 0)
    cl1 = sat1(n, T, MS, 0); cl2 = sat2(n, T, MS, 0)
    print("   control: without the first listed matching, enumeration finds %d instances with none stable; "
          "encoder 1 says %s, encoder 2 says %s" % (b, "SAT" if cl1 else "UNSAT", "SAT" if cl2 else "UNSAT"))
