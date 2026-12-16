"""Proposition K: which list entries of the two instances of size 7 are needed. No solver is used.

1. For each system of tops below, all 25,401,600 matchings are enumerated. For each one a triple is found whose three
   members are offered an agent of their top and have a partner that stands lower in the top or outside it. Such a triple
   blocks in every instance whose lists begin with these tops, whatever the order of the remaining entries.
2. The files witnesses_*.txt give, for each shorter choice named in them, an instance whose lists begin with the shorter
   tops and equal the printed lists otherwise, with a weakly stable matching. Both are checked from the definition.
   Since each system of tops that is not at least as long as one of the systems of step 1 is contained in one of these
   choices (this is checked here too), the systems of step 1 are the only minimal ones.
Usage: python -I check_tops_n7.py        (about a quarter of a minute; needs numpy and numba)"""
import itertools, math, os
import numpy as np
from numba import njit

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..', '..')
SIDES = ('man', 'woman', 'dog'); n = 7
CASES = [('I_7 (Table 1)', os.path.join(ROOT, 'verification_n7', 'instance_n7.txt'), 'witnesses_I7.txt',
          [(5, 6, 5, 6, 6, 5, 5, 5, 5, 5, 4, 6, 6, 3, 5, 5, 4, 6, 6, 5, 2),
           (6, 6, 5, 6, 6, 5, 5, 5, 5, 5, 4, 6, 6, 3, 5, 5, 4, 6, 5, 5, 2)]),
         ('second instance (Table 2)', os.path.join(ROOT, 'verification_v21', 'second_n7', 'instance_n7_core5.txt'),
          'witnesses_second.txt', [(6, 5, 5, 5, 6, 5, 4, 5, 5, 6, 5, 6, 3, 5, 5, 5, 5, 6, 5, 5, 3)])]


def read(path):
    L = {}
    for line in open(path, encoding='utf-8'):
        if line.strip() and not line.startswith('#'):
            a, b = line.split(':'); s, i = a.split(); L[SIDES.index(s), int(i)] = [int(v) for v in b.split()]
    assert len(L) == 21 and all(sorted(v) == list(range(n)) for v in L.values())
    return [[L[s, i] for i in range(n)] for s in range(3)]


@njit
def unblocked(rank, P):
    """Number of matchings without a triple whose three members all get a strictly smaller rank value."""
    count = 0; inv = np.empty(7, np.int64)
    for a in range(len(P)):
        for b in range(len(P)):
            sg = P[a]; ta = P[b]
            for m in range(7): inv[ta[sg[m]]] = m
            found = False
            for m in range(7):
                for w in range(7):
                    if rank[0, m, w] < rank[0, m, sg[m]]:
                        for d in range(7):
                            if rank[1, w, d] < rank[1, w, ta[w]] and rank[2, d, m] < rank[2, d, inv[d]]:
                                found = True; break
                    if found: break
                if found: break
            if not found: count += 1
    return count


def main():
    P = np.array(list(itertools.permutations(range(n))))
    for name, path, wit, systems in CASES:
        L = read(path); print(name)
        for T in systems:
            rank = np.empty((3, n, n), np.int64)
            for s in range(3):
                for i in range(n):
                    for k, j in enumerate(L[s][i]): rank[s, i, j] = min(k, T[7 * s + i])   # outside the top: one value
            c = unblocked(rank, P); free = math.prod(math.factorial(n - t) for t in T)
            print(f'  tops {T[:7]} {T[7:14]} {T[14:]}: {sum(T)} of 147 entries; matchings without a certainly blocking '
                  f'triple: {c}; instances beginning with these tops: {free}')
            assert c == 0
        bounds = []
        for line in open(os.path.join(HERE, wit), encoding='utf-8'):
            if line.startswith('#') or not line.strip(): continue
            short, women, dogs = [p.strip() for p in line.split(';')]
            K = [[list(v) for v in side] for side in L]; cut = {}
            for part in short.split(','):
                h, lst = part.split(':'); s, i, k = h.split(); s = SIDES.index(s); i = int(i); k = int(k); new = [int(v) for v in lst.split()]
                assert sorted(new) == list(range(n)) and new[:k] == L[s][i][:k]
                K[s][i] = new; cut[7 * s + i] = k
            sg = [int(v) for v in women.split()]; ta = [int(v) for v in dogs.split()]
            assert sorted(sg) == sorted(ta) == list(range(n))
            man = {ta[sg[m]]: m for m in range(n)}
            for m, w, d in itertools.product(range(n), repeat=3):
                assert not (K[0][m].index(w) < K[0][m].index(sg[m]) and K[1][w].index(d) < K[1][w].index(ta[w])
                            and K[2][d].index(m) < K[2][d].index(man[d]))
            bounds.append(cut)
        single = [0] * 21; pairs = []
        for c in bounds:
            if len(c) == 1: a, k = next(iter(c.items())); single[a] = max(single[a], k + 1)
            else: pairs.append(c)
        # minimal length vectors that avoid all the shorter choices
        mins = [tuple(single)]
        for c in pairs:
            new = set()
            for T in mins:
                if any(T[a] > k for a, k in c.items()): new.add(T); continue
                for a, k in c.items(): U = list(T); U[a] = k + 1; new.add(tuple(U))
            mins = [T for T in new if not any(U != T and all(u <= t for u, t in zip(U, T)) for U in new)]
        assert sorted(mins) == sorted(systems)
        print(f'  {len(bounds)} shorter choices, each with an instance that has a weakly stable matching: all correct; '
              f'the {len(systems)} system(s) above are exactly the minimal ones')


if __name__ == '__main__':
    main()
