"""Second, independent check of the size-3 classification (no SAT, no code shared with classify3.py).

Claim checked: every size-3 3DSMI-CYC instance (incomplete strict lists) without a weakly stable matching
contains, as list prefixes, an image of one of the cores in cores3.json under renaming within genders
and cyclic rotation of genders.

Method: brute force over all 16^9 instances, reduced by renaming: man 0's list is (), (w0), (w0,w1) or
(w0,w1,w2) after renaming women; then woman 0's list is canonical in the same way after renaming dogs.
Every instance is a renaming of one in this set. For each instance: is there a weakly stable matching
(all 172 matchings tried)? If not: does it contain some core image as prefixes?
Agent numbering: side s (0 men, 1 women, 2 dogs), index i; agent id = 3*i + s as in cores3.json.
A list code c in 0..15 encodes an ordered subset of {0,1,2} (indices of the next side).
"""
import itertools, json, sys, time
import numpy as np
from numba import njit, prange

LISTS = [()] + [(a,) for a in range(3)] + list(itertools.permutations(range(3), 2)) + list(itertools.permutations(range(3), 3))
assert len(LISTS) == 16
CODE = {l: k for k, l in enumerate(LISTS)}
RANK = np.full((16, 3), 9, np.int64)          # RANK[c][x] = position of x in list c, 9 = unacceptable
for k, l in enumerate(LISTS):
    for p, x in enumerate(l): RANK[k, x] = p
PREFIX = np.zeros((16, 16), np.bool_)          # PREFIX[a][b]: list a is a prefix of list b
for a, la in enumerate(LISTS):
    for b, lb in enumerate(LISTS):
        PREFIX[a, b] = lb[:len(la)] == la

# triples (m,w,d) as indices 0..26 = 9m+3w+d ; matchings = sets of disjoint triples
TR = [(m, w, d) for m in range(3) for w in range(3) for d in range(3)]
MAT = []
for k in (3, 2, 1, 0):
    for S in itertools.combinations(range(27), k):
        ts = [TR[t] for t in S]
        if all(len(set(x[j] for x in ts)) == k for j in range(3)):
            MAT.append(S)
assert len(MAT) == 172
MATT = np.full((172, 3), -1, np.int64)
for i, S in enumerate(MAT):
    for j, t in enumerate(S): MATT[i, j] = t

@njit(cache=True)
def has_stable(codes, RANK, MATT):
    # codes[s*3+i] = list code of agent (s,i)
    fam = np.zeros(27, np.bool_)
    for m in range(3):
        for w in range(3):
            for d in range(3):
                if RANK[codes[m], w] < 9 and RANK[codes[3 + w], d] < 9 and RANK[codes[6 + d], m] < 9:
                    fam[9 * m + 3 * w + d] = True
    R = np.empty(9, np.int64)
    for i in range(MATT.shape[0]):
        ok = True
        for j in range(3):
            t = MATT[i, j]
            if t >= 0 and not fam[t]:
                ok = False
        if not ok:
            continue
        for a in range(9):
            R[a] = 9
        for j in range(3):
            t = MATT[i, j]
            if t >= 0:
                m = t // 9; w = (t // 3) % 3; d = t % 3
                R[m] = RANK[codes[m], w]; R[3 + w] = RANK[codes[3 + w], d]; R[6 + d] = RANK[codes[6 + d], m]
        blocked = False
        for t in range(27):
            if fam[t]:
                m = t // 9; w = (t // 3) % 3; d = t % 3
                if RANK[codes[m], w] < R[m] and RANK[codes[3 + w], d] < R[3 + w] and RANK[codes[6 + d], m] < R[6 + d]:
                    blocked = True
                    break
        if not blocked:
            return True
    return False

@njit(cache=True)
def contains_core(codes, IMG, PREFIX):
    for k in range(IMG.shape[0]):
        ok = True
        for a in range(9):
            if not PREFIX[IMG[k, a], codes[a]]:
                ok = False
                break
        if ok:
            return True
    return False

@njit(parallel=True, cache=True)
def sweep(m0s, w0s, RANK, MATT, IMG, PREFIX):
    # outer index over (man0, woman0, man1) ; inner loops over the other 6 agents
    n_outer = len(m0s) * len(w0s) * 16
    unsolv = np.zeros(n_outer, np.int64)
    bad = np.zeros(n_outer, np.int64)
    for o in prange(n_outer):
        a = o // (len(w0s) * 16); b = (o // 16) % len(w0s); c = o % 16
        codes = np.empty(9, np.int64)
        codes[0] = m0s[a]; codes[3] = w0s[b]; codes[1] = c
        for c2 in range(16):
            codes[2] = c2
            for c4 in range(16):
                codes[4] = c4
                for c5 in range(16):
                    codes[5] = c5
                    for c6 in range(16):
                        codes[6] = c6
                        for c7 in range(16):
                            codes[7] = c7
                            for c8 in range(16):
                                codes[8] = c8
                                if not has_stable(codes, RANK, MATT):
                                    unsolv[o] += 1
                                    if not contains_core(codes, IMG, PREFIX):
                                        bad[o] += 1
    return unsolv, bad

def core_images(path):
    cores = json.load(open(path))
    imgs = set()
    for c in cores:
        L = {int(v): l for v, l in c['lists'].items()}      # agent id v: side v%3, index v//3
        for rot in range(3):
            for p in itertools.product(itertools.permutations(range(3)), repeat=3):
                img = [None] * 9
                for v, l in L.items():
                    s, i = v % 3, v // 3
                    s2 = (s + rot) % 3; i2 = p[s2][i]
                    ns = (s2 + 1) % 3
                    img[3 * s2 + i2] = CODE[tuple(p[ns][u // 3] for u in l)]
                imgs.add(tuple(img))
    return np.array(sorted(imgs), np.int64)

if __name__ == '__main__':
    IMG = core_images('cores3.json')
    print('core images', len(IMG), flush=True)
    canon = [CODE[()], CODE[(0,)], CODE[(0, 1)], CODE[(0, 1, 2)]]
    m0s = np.array(canon, np.int64); w0s = np.array(canon, np.int64)
    if len(sys.argv) > 1 and sys.argv[1] == 'test':   # small timing test: man0 fixed, woman0 fixed
        m0s = m0s[3:]; w0s = w0s[3:]
    t = time.time()
    u, b = sweep(m0s, w0s, RANK, MATT, IMG, PREFIX)
    print('instances', len(m0s) * len(w0s) * 16 ** 7, 'unsolvable', int(u.sum()), 'without a core', int(b.sum()),
          f'{time.time() - t:.0f}s', flush=True)
