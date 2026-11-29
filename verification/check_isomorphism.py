# Are two complete instances the same up to renaming the agents within each side and rotating the three sides
# (men -> women -> dogs -> men)?  Exact test, no solver.
# Usage: python check_isomorphism.py <instance> <instance> [<instance> ...]     every pair is tested
#        python check_isomorphism.py selftest
#
# Because every list is a permutation of the next side, an isomorphism is fixed by the rotation r and by the image
# of man 0: his list must go, position by position, onto the list of his image, which fixes the images of all
# women; the list of woman 0 then fixes the images of all dogs, and the list of dog 0 the images of all men.
# So there are 3 n candidate maps, and each is tested against all 3 n lists.
import sys, random
from check_instance import read


def isomorphisms(A, B, n):
    found = []
    for r in range(3):
        for j in range(n):
            f = [None, None, None]                      # f[s][i] = image (in side s + r of B) of agent i of side s of A
            img = j
            ok = True
            for s in (0, 1, 2):                         # the list of agent 0 of side s fixes the map of side s + 1
                t = (s + 1) % 3
                la, lb = A[s][0], B[(s + r) % 3][img]
                g = [None] * n
                for u, v in zip(la, lb):
                    g[u] = v
                f[t] = g
                img = g[0]
            if f[0][0] != j:
                continue
            for s in range(3):
                t = (s + 1) % 3
                for i in range(n):
                    if [f[t][u] for u in A[s][i]] != B[(s + r) % 3][f[s][i]]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                found.append((r, j))
    return found


def renamed(A, n, r, rng):
    p = [list(range(n)) for _ in range(3)]
    for q in p:
        rng.shuffle(q)
    B = [dict(), dict(), dict()]
    for s in range(3):
        for i in range(n):
            B[(s + r) % 3][p[s][i]] = [p[(s + 1) % 3][u] for u in A[s][i]]
    return B


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        rng = random.Random(1)
        good = bad = 0
        for trial in range(200):
            n = rng.choice((3, 5, 13))
            A = [{i: rng.sample(range(n), n) for i in range(n)} for s in range(3)]
            B = renamed(A, n, trial % 3, rng)
            good += bool(isomorphisms(A, B, n))
            s, i = rng.randrange(3), rng.randrange(n)
            B[s][i][0], B[s][i][1] = B[s][i][1], B[s][i][0]          # two entries of one list exchanged
            bad += not isomorphisms(A, B, n)
        print("selftest: %d of 200 renamed and rotated copies recognised; %d of 200 copies with two entries of one "
              "list exchanged rejected" % (good, bad))
        sys.exit(0 if good == 200 and bad == 200 else 1)
    files = sys.argv[1:]
    inst = [read(p) for p in files]
    for a in range(len(files)):
        for b in range(a + 1, len(files)):
            (A, n), (B, m) = inst[a], inst[b]
            if n != m:
                print("%s and %s: different sizes" % (files[a], files[b]))
                continue
            iso = isomorphisms(A, B, n)
            print("%s and %s: %s" % (files[a], files[b],
                                     "ISOMORPHIC (rotation, image of man 0) = %s" % iso if iso else
                                     "NOT isomorphic: none of the %d candidate maps works" % (3 * n)))
    for a in range(len(files)):
        A, n = inst[a]
        print("%s onto itself: %d isomorphism(s) (the identity is one)" % (files[a], len(isomorphisms(A, A, n))))
