"""Separate reading of the instance of size 7. Written from the definition only
(Pashkovich-Poirrier 2018, Section 1; Lerner 2021, Section 2):

  instance: n men, n women, n dogs; every man has a strict complete list of the women,
            every woman of the dogs, every dog of the men (best first);
  matching: n disjoint triples (man, woman, dog) covering everybody;
  blocking triple (m, w, d): m strictly prefers w to his woman, w strictly prefers d to her dog,
            d strictly prefers m to its man;
  weakly stable: no blocking triple.

No code is shared with the other programs of the package.

Three different counting methods:
  A. search_families: builds the matching family by family (side-0 agent k gets a side-1 and a
     side-2 partner), and abandons a partial matching as soon as three already-placed agents block.
     Can be run from each of the three sides (rotation of the roles).
  B. histogram_all: no pruning; every pair of permutations, number of blocking triples of each.
  C. sat_count (in sr_sat.py): a clause encoding and a solver.
"""
import itertools
import re
import numpy as np
from numba import njit, prange

SIDES = ("man", "woman", "dog")


def read_instance(path):
    """Returns (lists, problems). lists[s][i] = preference list of agent i of side s."""
    found = {s: {} for s in SIDES}
    problems = []
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            mt = re.fullmatch(r"(man|woman|dog)\s+(\d+)\s*:\s*([\d\s]+)", line)
            if not mt:
                problems.append("unreadable line: " + line)
                continue
            side, idx, body = mt.group(1), int(mt.group(2)), [int(t) for t in mt.group(3).split()]
            if idx in found[side]:
                problems.append("duplicate %s %d" % (side, idx))
            found[side][idx] = body
    n = len(found["man"])
    for s in SIDES:
        if sorted(found[s]) != list(range(n)):
            problems.append("side %s: agents %s, expected 0..%d" % (s, sorted(found[s]), n - 1))
        for i, lst in found[s].items():
            if sorted(lst) != list(range(n)):
                problems.append("%s %d: not a permutation of 0..%d: %s" % (s, i, n - 1, lst))
    lists = [[found[s][i] for i in range(n)] for s in SIDES]
    return lists, problems


def ranks_of(lists):
    """rank[s][i][j] = position of j in the list of agent i of side s (0 = best)."""
    n = len(lists[0])
    R = np.zeros((3, n, n), dtype=np.int64)
    for s in range(3):
        for i in range(n):
            for pos, j in enumerate(lists[s][i]):
                R[s, i, j] = pos
    return R


# ---------------------------------------------------------------- method A
def search_families_py(R0, R1, R2, n, bound):
    """Plain Python. Side-0 agents 0..n-1 are placed in turn; agent k receives side-1 agent b and
    side-2 agent c. p0[a] = side-1 partner of a, p1[b] = side-2 partner of b, p2[c] = side-0
    partner of c. A triple (x, y, z) of placed agents blocks iff
        R0[x][y] < R0[x][p0[x]] and R1[y][z] < R1[y][p1[y]] and R2[z][x] < R2[z][p2[z]].
    Whether a triple of placed agents blocks never changes later, so the number of blocking
    triples among placed agents can only grow: a branch with more than `bound` is abandoned.
    Returns (count[0..bound] = number of complete matchings with exactly j blocking triples,
             number of nodes visited)."""
    p0 = [-1] * n
    p1 = [-1] * n
    p2 = [-1] * n
    used1 = [False] * n
    used2 = [False] * n
    out = [0] * (bound + 1)
    nodes = [0]

    def new_blocks(k, b, c):
        # blocking triples among placed agents that contain a, b or c (a = k)
        cnt = 0
        placed0 = range(k + 1)
        placed1 = [y for y in range(n) if used1[y]]
        placed2 = [z for z in range(n) if used2[z]]
        for x in placed0:
            rx = R0[x]
            bx = rx[p0[x]]
            for y in placed1:
                if rx[y] >= bx:
                    continue
                ry = R1[y]
                by = ry[p1[y]]
                for z in placed2:
                    if x != k and y != b and z != c:
                        continue
                    if ry[z] < by and R2[z][x] < R2[z][p2[z]]:
                        cnt += 1
        return cnt

    def rec(k, blocks):
        if k == n:
            out[blocks] += 1
            return
        for b in range(n):
            if used1[b]:
                continue
            for c in range(n):
                if used2[c]:
                    continue
                p0[k] = b
                p1[b] = c
                p2[c] = k
                used1[b] = True
                used2[c] = True
                nodes[0] += 1
                tot = blocks + new_blocks(k, b, c)
                if tot <= bound:
                    rec(k + 1, tot)
                used1[b] = False
                used2[c] = False
        p0[k] = -1

    rec(0, 0)
    return out, nodes[0]


@njit(cache=True)
def _blocks_among_placed(R0, R1, R2, n, k, p0, p1, p2, used1, used2):
    """All blocking triples among placed agents (side-0 agents 0..k), recounted from scratch."""
    cnt = 0
    for x in range(k + 1):
        bx = R0[x, p0[x]]
        for y in range(n):
            if not used1[y] or R0[x, y] >= bx:
                continue
            by = R1[y, p1[y]]
            for z in range(n):
                if used2[z] and R1[y, z] < by and R2[z, x] < R2[z, p2[z]]:
                    cnt += 1
    return cnt


@njit(cache=True)
def search_families(R0, R1, R2, n, bound):
    """Compiled version of method A, written as a loop with an explicit stack and with the
    blocking triples recounted from scratch at every node (a different inner routine from the
    plain Python version)."""
    p0 = -np.ones(n, np.int64)
    p1 = -np.ones(n, np.int64)
    p2 = -np.ones(n, np.int64)
    used1 = np.zeros(n, np.bool_)
    used2 = np.zeros(n, np.bool_)
    choice = -np.ones(n, np.int64)
    out = np.zeros(bound + 1, np.int64)
    nodes = 0
    k = 0
    while k >= 0:
        if choice[k] >= 0:  # undo the previous choice at this depth
            b = choice[k] // n
            c = choice[k] % n
            used1[b] = False
            used2[c] = False
        nxt = choice[k] + 1
        placed = False
        while nxt < n * n:
            b = nxt // n
            c = nxt % n
            if not used1[b] and not used2[c]:
                p0[k] = b
                p1[b] = c
                p2[c] = k
                used1[b] = True
                used2[c] = True
                nodes += 1
                tot = _blocks_among_placed(R0, R1, R2, n, k, p0, p1, p2, used1, used2)
                if tot <= bound:
                    if k == n - 1:
                        out[tot] += 1
                    else:
                        placed = True
                        break
                used1[b] = False
                used2[c] = False
            nxt += 1
        if placed:
            choice[k] = nxt
            k += 1
            choice[k] = -1
        else:
            choice[k] = -1
            k -= 1
    return out, nodes


# ---------------------------------------------------------------- method B
@njit(parallel=True, cache=True)
def histogram_all(R0, R1, R2, n, perms):
    """No pruning. For every pair (s, t) of permutations: man m has woman s[m], woman w has dog
    t[w]. Returns hist[j] = number of matchings with exactly j blocking triples (j capped at
    n^3), and for each s the least count seen (to recover a witness)."""
    P = perms.shape[0]
    hist = np.zeros((P, n * n * n + 1), np.int64)
    for i in prange(P):
        s = perms[i]
        manof_w = np.zeros(n, np.int64)
        for m in range(n):
            manof_w[s[m]] = m
        dogof = np.zeros(n, np.int64)
        manof_d = np.zeros(n, np.int64)
        for j in range(P):
            t = perms[j]
            for w in range(n):
                dogof[w] = t[w]
                manof_d[t[w]] = manof_w[w]
            cnt = 0
            for m in range(n):
                lim_m = R0[m, s[m]]
                for w in range(n):
                    if R0[m, w] < lim_m:
                        lim_w = R1[w, dogof[w]]
                        for d in range(n):
                            if R1[w, d] < lim_w and R2[d, m] < R2[d, manof_d[d]]:
                                cnt += 1
            hist[i, cnt] += 1
    return hist


def all_perms(n):
    return np.array(list(itertools.permutations(range(n))), dtype=np.int64)


def blocking_triples(lists, women_of_men, dogs_of_women):
    """Direct check of one matching from the lists themselves (no rank arrays)."""
    n = len(women_of_men)
    man_of_dog = {dogs_of_women[women_of_men[m]]: m for m in range(n)}
    res = []
    for m in range(n):
        lm = lists[0][m]
        for w in range(n):
            if lm.index(w) < lm.index(women_of_men[m]):
                lw = lists[1][w]
                for d in range(n):
                    if lw.index(d) < lw.index(dogs_of_women[w]):
                        ld = lists[2][d]
                        if ld.index(m) < ld.index(man_of_dog[d]):
                            res.append((m, w, d))
    return res
