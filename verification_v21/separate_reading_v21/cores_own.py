"""Size-3 instances with incomplete lists (the 'cores'), reader's own code.
Definition (published note, Section 2): an agent lists only some agents of the next side; a matching is a set of
disjoint triples (m, w, d) in which each agent is on the list of the previous one; agents may stay unmatched,
which they like less than any listed agent; a triple blocks if each of its agents strictly prefers the agent
offered by the triple to its present state."""
import itertools, json
import numpy as np
from numba import njit

UN = 9   # rank of "unmatched" / not listed

@njit(cache=True)
def unsolvable3(rk):
    """rk[s, i, j] = position of agent j (next side) in the list of agent i of side s, or 9 if not listed.
    True if no matching (partial matchings included) is weakly stable."""
    wom = np.zeros(3, np.int64); dg = np.zeros(3, np.int64)
    for c0 in range(10):
        for c1 in range(10):
            for c2 in range(10):
                codes = (c0, c1, c2)
                usedw = 0; usedd = 0; ok = True
                curm = np.full(3, UN); curw = np.full(3, UN); curd = np.full(3, UN)
                for m in range(3):
                    c = codes[m]
                    if c == 0:
                        continue
                    w = (c - 1) // 3; d = (c - 1) % 3
                    if (usedw >> w) & 1 or (usedd >> d) & 1 or rk[0, m, w] == UN or rk[1, w, d] == UN or rk[2, d, m] == UN:
                        ok = False; break
                    usedw |= 1 << w; usedd |= 1 << d
                    curm[m] = rk[0, m, w]; curw[w] = rk[1, w, d]; curd[d] = rk[2, d, m]
                if not ok:
                    continue
                blocked = False
                for m in range(3):
                    for w in range(3):
                        if rk[0, m, w] < curm[m]:
                            for d in range(3):
                                if rk[1, w, d] < curw[w] and rk[2, d, m] < curd[d]:
                                    blocked = True
                if not blocked:
                    return False
    return True

@njit(cache=True)
def scan_tops(n, L, combos):
    """L[s, i, k] = k-th entry of the list of agent i of side s (complete instance of size n).
    For every choice of 3 agents per side and every way of cutting the nine lists to beginnings that contain
    only chosen agents, test the resulting size-3 instance. Returns (instances tested, list of unsolvable ones
    as rows: 9 chosen indices, 9 cut lengths)."""
    nc = combos.shape[0]; tested = 0
    out = np.zeros((1000, 18), np.int64); no = 0
    rk = np.full((3, 3, 3), UN)
    pre = np.zeros((3, 3, 3), np.int64); mx = np.zeros((3, 3), np.int64); cut = np.zeros((3, 3), np.int64)
    for a in range(nc):
        for b in range(nc):
            for c in range(nc):
                ch = (combos[a], combos[b], combos[c])
                for s in range(3):
                    nxt = ch[(s + 1) % 3]
                    for i in range(3):
                        ln = 0
                        for k in range(n):
                            e = L[s, ch[s][i], k]; loc = -1
                            for t in range(3):
                                if nxt[t] == e: loc = t
                            if loc < 0: break
                            pre[s, i, ln] = loc; ln += 1
                        mx[s, i] = ln
                cut[:, :] = 0
                while True:
                    rk[:, :, :] = UN
                    for s in range(3):
                        for i in range(3):
                            for k in range(cut[s, i]):
                                rk[s, i, pre[s, i, k]] = k
                    tested += 1
                    if unsolvable3(rk):
                        for s in range(3):
                            for i in range(3):
                                out[no, 3 * s + i] = ch[s][i]; out[no, 9 + 3 * s + i] = cut[s, i]
                        no += 1
                    # next cut vector
                    s = 0; i = 0; done = True
                    for q in range(9):
                        s = q // 3; i = q % 3
                        if cut[s, i] < mx[s, i]:
                            cut[s, i] += 1; done = False
                            for q2 in range(q):
                                cut[q2 // 3, q2 % 3] = 0
                            break
                    if done: break
    return tested, out[:no]

def core_from_json(c):
    """cores3.json: agent v has side v % 3 and index v // 3; returns lists[s][i] = list of local indices of the next side"""
    lists = [[None] * 3 for _ in range(3)]
    for v, l in c["lists"].items():
        v = int(v); assert all(u % 3 == (v % 3 + 1) % 3 for u in l)
        lists[v % 3][v // 3] = [u // 3 for u in l]
    return lists

def rk_of(lists):
    rk = np.full((3, 3, 3), UN)
    for s in range(3):
        for i in range(3):
            for k, j in enumerate(lists[s][i]): rk[s, i, j] = k
    return rk

def iso3(A, B):
    """isomorphisms between two size-3 instances with incomplete lists: renaming within sides, sides kept or rotated"""
    res = []
    for r in range(3):
        Br = [B[(s + r) % 3] for s in range(3)]
        for P in itertools.product(itertools.permutations(range(3)), repeat=3):
            if all([P[(s + 1) % 3][j] for j in A[s][i]] == Br[s][P[s][i]] for s in range(3) for i in range(3)):
                res.append((r, P))
    return res

def minimal(lists):
    """cutting the last entry of any one list gives a solvable instance"""
    for s in range(3):
        for i in range(3):
            if lists[s][i]:
                c = [[l[:] for l in side] for side in lists]; c[s][i] = c[s][i][:-1]
                if unsolvable3(rk_of(c)): return False
    return True
