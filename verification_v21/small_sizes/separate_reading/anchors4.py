"""Second reading: size 4 without a solver (replaces part 3 of anchors.py, which was too slow on the shared
machine and was stopped before it finished).
For EVERY one of the 74 open classes of size 4: (a) 200,000 random instances of the class, (b) one exhaustive
box: the lists of 5 randomly chosen agents are fixed at random and the lists of the other 7 run through all
6^7 = 279,936 combinations. Each instance is tested from the definition against the certificate's list of
matchings; reported: the number of instances in which none of the listed matchings is weakly stable (must be 0).
Control: the same with only the first 3 listed matchings (must find such instances in most classes).
Usage: python anchors4.py <cubes4c folder>"""
import sys, json, glob, itertools, time
import numpy as np
from numba import njit
from anchors import stable, arrays, class_table


@njit(cache=True)
def run(tab, c, MW, MD, MM, n, nrand, seed, nuse):
    np.random.seed(seed)
    na = 3 * n
    R = np.zeros((3, n, n), np.int64)
    idx = np.zeros(na, np.int64)
    bad_rand = 0
    for _ in range(nrand):
        for k in range(na):
            idx[k] = np.random.randint(c)
        for s in range(3):
            for a in range(n):
                for u in range(n):
                    R[s, a, u] = tab[s, a, idx[n * s + a], u]
        ok = False
        for j in range(nuse):
            if stable(R[0], R[1], R[2], MW[j], MD[j], MM[j], n):
                ok = True
                break
        if not ok:
            bad_rand += 1
    # exhaustive box: 5 agents fixed at random, 7 free
    perm = np.random.permutation(na)
    for k in range(na):
        idx[k] = np.random.randint(c)
    nfree = 7
    bad_box = 0
    total = c ** nfree
    for code in range(total):
        x = code
        for q in range(nfree):
            idx[perm[q]] = x % c
            x //= c
        for s in range(3):
            for a in range(n):
                for u in range(n):
                    R[s, a, u] = tab[s, a, idx[n * s + a], u]
        ok = False
        for j in range(nuse):
            if stable(R[0], R[1], R[2], MW[j], MD[j], MM[j], n):
                ok = True
                break
        if not ok:
            bad_box += 1
    return bad_rand, bad_box, total


if __name__ == "__main__":
    t = time.time()
    files = sorted(glob.glob(sys.argv[1] + "/c*.cert.json"))
    tot_rand = tot_box = 0; bad = 0; ctl_classes = 0; ninst = 0
    for q, f in enumerate(files):
        D = json.load(open(f)); n = D["n"]; T = json.loads(D["class"][5:]); MS = D["matchings"]
        tab, c = class_table(T, n)
        A = arrays(MS, n)
        br, bb, total = run(tab, c, *A, n, 200000, 1000 + q, len(MS))
        bad += br + bb; ninst += 200000 + total
        cr, cb, _ = run(tab, c, *A, n, 200000, 1000 + q, min(3, len(MS)))
        ctl_classes += (cr + cb > 0)
    print("size 4, %d classes: %d instances tested from the definition (random and exhaustive boxes); instances in "
          "which no listed matching is weakly stable: %d" % (len(files), ninst, bad))
    print("control (first 3 listed matchings only): such instances found in %d of %d classes (%.0f s)"
          % (ctl_classes, len(files), time.time() - t))
