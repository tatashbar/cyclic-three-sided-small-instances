"""Extra checks: (i) the core found at the top of the instance against Lerner's graph H (Fig. 8 of
arXiv 2107.10102; edge lists as rebuilt from its figures), (ii) a slow
recheck of its unsolvability and of all its neighbours, (iii) "ideal" triples."""
import sys, itertools
import numpy as np
from sr_core import read_instance
from run_cores import solvable, solvable_slow, BIG

lists, _ = read_instance(sys.argv[1])
n = 7
# Lerner's H: vertex v has side v % 3 (0 man, 1 woman, 2 dog) and index v // 3; lists best first
H = {0: [1, 7], 1: [2, 5], 2: [3], 3: [4, 1], 4: [5, 8, 2], 5: [0, 3], 6: [4], 7: [8], 8: [0, 6]}
Hrank = {(v, u): r for v, l in H.items() for r, u in enumerate(l)}
# core found by run_cores.py: agents 0,1,2 of each side with these prefix lengths
lens = {(0, 0): 1, (0, 1): 2, (0, 2): 2, (1, 0): 2, (1, 1): 2, (1, 2): 1, (2, 0): 1, (2, 1): 3, (2, 2): 2}
core = {(s, i, lists[s][i][r]): r for (s, i), L in lens.items() for r in range(L)}   # (side, i, j) -> rank
print("core edges:", len(core), "| Lerner H edges:", len(Hrank))
iso = 0
for rot in range(3):
    for pm in itertools.permutations(range(3)):
        for pw in itertools.permutations(range(3)):
            for pd in itertools.permutations(range(3)):
                p = (pm, pw, pd)
                img = {}
                for (s, i, j), r in core.items():
                    s2 = (s + rot) % 3
                    v = 3 * p[s][i] + s2
                    u = 3 * p[(s + 1) % 3][j] + (s2 + 1) % 3
                    img[(v, u)] = r
                iso += (img == Hrank)
print("renamings (within sides, with rotation of the sides) that carry the core onto Lerner's H with equal ranks:", iso)

def pos_of(edges):
    pos = np.full((3, 3, 3), BIG, np.int64)
    for (s, i, j), r in edges.items():
        pos[s, i, j] = r
    return pos
p = pos_of(core)
print("core unsolvable: compiled routine %s, plain routine %s" % (not solvable(p), not solvable_slow(p.tolist())))
# remove the last entry of one list: must become solvable (truncation-minimal), both routines
res = []
for (s, i), L in lens.items():
    e = {k: r for k, r in core.items() if not (k[0] == s and k[1] == i and r == L - 1)}
    q = pos_of(e)
    a, b = solvable(q), solvable_slow(q.tolist())
    res.append((a, b))
print("after cutting the last entry of one list (9 cases): solvable (compiled, plain):", res)
fam = [(m, w, d) for m in range(3) for w in range(3) for d in range(3)
       if (0, m, w) in core and (1, w, d) in core and (2, d, m) in core]
print("families inside the core:", len(fam), fam)

ideal = [(m, lists[0][m][0], lists[1][lists[0][m][0]][0]) for m in range(n)
         if lists[2][lists[1][lists[0][m][0]][0]][0] == m]
print("triples in which each member is the first choice of the previous one:", ideal)
