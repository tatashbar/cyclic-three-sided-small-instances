"""Controls and robustness. Usage: python run_controls.py <instance file>"""
import sys
import time
import random
import itertools
import numpy as np
from sr_core import read_instance, ranks_of, search_families, histogram_all, all_perms
from sr_sat import sat_count, sat_status

lists, problems = read_instance(sys.argv[1])
assert not problems
n = len(lists[0])
perms = all_perms(n)


def count_A(ls, rot=0):
    R = ranks_of(ls)
    m = len(ls[0])
    out, _ = search_families(R[rot], R[(rot + 1) % 3], R[(rot + 2) % 3], m, 0)
    return int(out[0])


def count_B(ls):
    R = ranks_of(ls)
    m = len(ls[0])
    h = histogram_all(R[0], R[1], R[2], m, perms if m == n else all_perms(m))
    return int(h[:, 0].sum())


# 1. random instances ---------------------------------------------------------------------
print("1. Random instances of size 7 (seed 20261202): the counters must agree and find matchings")
rng = random.Random(20261202)
t = time.time()
counts = []
bad = 0
for it in range(60):
    ls = [[rng.sample(range(n), n) for _ in range(n)] for _ in range(3)]
    a = [count_A(ls, r) for r in range(3)]
    ok = a[0] == a[1] == a[2]
    if it < 20:
        ok = ok and a[0] == count_B(ls)
    if it < 10:
        ok = ok and a[0] == sat_count(ls)
    bad += (not ok)
    counts.append(a[0])
print("   60 instances: disagreements = %d; fewest weakly stable = %d, median = %d, most = %d; "
      "instances with none = %d (%.0f s)" % (bad, min(counts), sorted(counts)[30], max(counts),
                                             sum(c == 0 for c in counts), time.time() - t))
print("   (methods A from three sides on all 60; method B on the first 20; method C on the first 10)")

# 2. small changes ------------------------------------------------------------------------
print("\n2. The instance with one adjacent swap in one list (21 lists x 6 positions = 126 variants)")
res = {}
for s in range(3):
    for i in range(n):
        for pos in range(n - 1):
            ls = [[list(l) for l in side] for side in lists]
            ls[s][i][pos], ls[s][i][pos + 1] = ls[s][i][pos + 1], ls[s][i][pos]
            res[(s, i, pos)] = count_A(ls)
still = sorted(k for k, v in res.items() if v == 0)
print("   variants that now have a weakly stable matching: %d of 126; still none: %d" % (126 - len(still), len(still)))
names = ("man", "woman", "dog")
print("   swaps that keep it unsolvable (side agent: positions swapped):",
      ", ".join("%s %d: %d-%d" % (names[s], i, pos, pos + 1) for s, i, pos in still))
vals = sorted(v for v in res.values() if v)
print("   among the solvable variants: fewest stable matchings %d, most %d" % (vals[0], vals[-1]))
ls = [[list(l) for l in side] for side in lists]
ls[0][0][0], ls[0][0][1] = ls[0][0][1], ls[0][0][0]
print("   one of them (man 0, first two entries swapped): A = %d, B = %d, C = %d"
      % (count_A(ls), count_B(ls), sat_count(ls)))

# 3. other readings of the file -------------------------------------------------------------
print("\n3. Other readings of the same numbers (none of these is the claim)")
inv = [[[l.index(j) for j in range(n)] for l in side] for side in lists]
rev = [[l[::-1] for l in side] for side in lists]
opp = [lists[0], lists[2], lists[1]]  # men's lists read as over dogs, dogs' over women, women's over men
print("   lists read as rank vectors (entry j = rank given to agent j): weakly stable =", count_A(inv))
print("   lists read worst first: weakly stable =", count_A(rev))
print("   opposite direction (men rank dogs, dogs rank women, women rank men, same numbers): weakly stable =", count_A(opp))

# 4. deletions -------------------------------------------------------------------------------
print("\n4. Deleting one man, one woman and one dog (343 instances of size 6)")


def delete(ls, dm, dw, dd):
    gone = (dm, dw, dd)          # side-0 agent, side-1 agent, side-2 agent removed
    new = []
    for s in range(3):
        target_gone = gone[(s + 1) % 3]   # side s ranks side s+1
        ren = {j: (j if j < target_gone else j - 1) for j in range(n) if j != target_gone}
        new.append([[ren[j] for j in ls[s][i] if j != target_gone] for i in range(n) if i != gone[s]])
    return new


t = time.time()
dele = {}
for dm, dw, dd in itertools.product(range(n), repeat=3):
    dele[(dm, dw, dd)] = count_A(delete(lists, dm, dw, dd))
unsolv = [k for k, v in dele.items() if v == 0]
kmin = min(dele, key=dele.get)
print("   deletions with NO weakly stable matching: %d of 343" % len(unsolv))
print("   fewest weakly stable matchings: %d, deleting man %d, woman %d, dog %d; most: %d (%.0f s)"
      % (dele[kmin], kmin[0], kmin[1], kmin[2], max(dele.values()), time.time() - t))
p6 = all_perms(n - 1)
chk = [kmin, (0, 0, 0), (3, 3, 3), (6, 5, 4), (4, 2, 6)]
okB = all(dele[k] == count_B(delete(lists, *k)) for k in chk)
okC = all(dele[k] == sat_count(delete(lists, *k)) for k in chk)
print("   five of them recounted by methods B and C: agree =", okB and okC)

# 5. symmetries -------------------------------------------------------------------------------
print("\n5. Symmetries")
same = [(names[s], i, j) for s in range(3) for i in range(n) for j in range(i + 1, n) if lists[s][i] == lists[s][j]]
print("   agents of one side with identical lists:", same)


def isomorphisms(src, dst):
    """All triples of renamings (f0, f1, f2) with dst[s][f_s(i)] = f_{s+1}(src[s][i]) entrywise.
    The image of side-0 agent 0 fixes everything: f1 from the list of agent 0, f2 from the list
    of side-1 agent 0, f0 from the list of side-2 agent 0."""
    found = []
    for a in range(n):
        f1 = {src[0][0][p]: dst[0][a][p] for p in range(n)}
        f2 = {src[1][0][p]: dst[1][f1[0]][p] for p in range(n)}
        f0 = {src[2][0][p]: dst[2][f2[0]][p] for p in range(n)}
        if f0[0] != a:
            continue
        f = (f0, f1, f2)
        if all(dst[s][f[s][i]] == [f[(s + 1) % 3][j] for j in src[s][i]] for s in range(3) for i in range(n)):
            found.append(f)
    return found


auts = isomorphisms(lists, lists)
print("   automorphisms that keep the sides (including the identity):", len(auts))
r1 = [lists[1], lists[2], lists[0]]
r2 = [lists[2], lists[0], lists[1]]
print("   isomorphisms onto the instance with the sides rotated once / twice:",
      len(isomorphisms(lists, r1)), "/", len(isomorphisms(lists, r2)))
sw = [[list(l) for l in side] for side in lists]
sw[2] = [[{3: 4, 4: 3}.get(j, j) for j in l] for l in sw[2]]
print("   exchanging men 3 and 4 (identical lists) changes the dogs' lists in %d of 7 dogs" %
      sum(a != b for a, b in zip(sw[2], lists[2])))
tops = [[l[0] for l in side] for side in lists]
print("   first choices: men -> women %s; women -> dogs %s; dogs -> men %s" % tuple(tops))
never_top = [[j for j in range(n) if j not in tops[s]] for s in range(3)]
print("   nobody's first choice: women %s, dogs %s, men %s" % tuple(never_top))
last = [[l[-1] for l in side] for side in lists]
print("   last choices: men -> women %s; women -> dogs %s; dogs -> men %s" % tuple(last))
