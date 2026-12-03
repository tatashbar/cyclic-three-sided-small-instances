"""Which unsolvable cores of size 3 sit at the top of the lists of the instance?

A core at the top (Section 2 of the note; a subgraph H of the preference graph G "with the
same ranks", ranks in H consecutive from one): 3 men, 3 women, 3 dogs and, for each of these 9
agents v, a number len(v) >= 0 such that the first len(v) entries of v's list are among the
chosen agents. H = those 9 agents with those prefixes as (incomplete) lists.

H is unsolvable (problem with incomplete lists, Lerner 2021, Section 2; Biro-McDermid): a matching
is a set of disjoint families (m, w, d) with w on m's list, d on w's list, m on d's list; agents
may stay single (worse than any listed partner); a family (m, w, d) of H blocks if each of the
three strictly prefers its member of the family to its present state. Unsolvable = every
matching, including partial ones, is blocked.

Usage: python run_cores.py <instance file>
"""
import sys
import itertools
import numpy as np
from numba import njit
from sr_core import read_instance

BIG = 99


@njit(cache=True)
def solvable(pos):
    """pos[s, i, j] = rank of local agent j (side s+1) in the truncated list of local agent i
    (side s), BIG if absent. Returns True iff some matching (possibly partial) has no blocking
    family. Enumerates all sets of disjoint families by a walk over the 27 possible families."""
    fam = np.zeros((27, 3), np.int64)
    nf = 0
    for m in range(3):
        for w in range(3):
            if pos[0, m, w] < BIG:
                for d in range(3):
                    if pos[1, w, d] < BIG and pos[2, d, m] < BIG:
                        fam[nf, 0] = m
                        fam[nf, 1] = w
                        fam[nf, 2] = d
                        nf += 1
    if nf == 0:
        return True
    # every subset of families, as a 0/1 vector, kept only if pairwise disjoint
    chosen = np.zeros(nf, np.int64)
    R = np.empty((3, 3), np.int64)
    idx = 0
    # depth-first walk: state = (index, take or not)
    stack_take = np.zeros(nf + 1, np.int64)
    used = np.zeros((3, 3), np.int64)
    k = 0
    stack_take[0] = -1
    while k >= 0:
        if k == nf:
            # evaluate this matching
            for s in range(3):
                for i in range(3):
                    R[s, i] = BIG
            for f in range(nf):
                if chosen[f] == 1:
                    m = fam[f, 0]; w = fam[f, 1]; d = fam[f, 2]
                    R[0, m] = pos[0, m, w]
                    R[1, w] = pos[1, w, d]
                    R[2, d] = pos[2, d, m]
            blocked = False
            for f in range(nf):
                m = fam[f, 0]; w = fam[f, 1]; d = fam[f, 2]
                if pos[0, m, w] < R[0, m] and pos[1, w, d] < R[1, w] and pos[2, d, m] < R[2, d]:
                    blocked = True
                    break
            if not blocked:
                return True
            k -= 1
            continue
        # undo previous decision at depth k
        if stack_take[k] == 1:
            used[0, fam[k, 0]] = 0
            used[1, fam[k, 1]] = 0
            used[2, fam[k, 2]] = 0
            chosen[k] = 0
        stack_take[k] += 1
        if stack_take[k] == 0:          # do not take family k
            chosen[k] = 0
            k += 1
            if k <= nf:
                stack_take[k] = -1
        elif stack_take[k] == 1:        # take family k if free
            if used[0, fam[k, 0]] == 0 and used[1, fam[k, 1]] == 0 and used[2, fam[k, 2]] == 0:
                used[0, fam[k, 0]] = 1
                used[1, fam[k, 1]] = 1
                used[2, fam[k, 2]] = 1
                chosen[k] = 1
                k += 1
                if k <= nf:
                    stack_take[k] = -1
            else:
                stack_take[k] = 2
                k -= 1
        else:
            k -= 1
    return False


def solvable_slow(pos):
    """Independent plain-Python version used to test `solvable` on random inputs: men choose
    'single' or a (woman, dog) pair."""
    opts = [None] + [(w, d) for w in range(3) for d in range(3)]
    fams = [(m, w, d) for m in range(3) for w in range(3) for d in range(3)
            if pos[0][m][w] < BIG and pos[1][w][d] < BIG and pos[2][d][m] < BIG]
    for ch in itertools.product(opts, repeat=3):
        ws = [c[0] for c in ch if c]
        ds = [c[1] for c in ch if c]
        if len(set(ws)) < len(ws) or len(set(ds)) < len(ds):
            continue
        if any(c and (0, m, c[0]) and (m, c[0], c[1]) not in fams for m, c in enumerate(ch)):
            continue
        R = [[BIG] * 3 for _ in range(3)]
        for m, c in enumerate(ch):
            if c:
                R[0][m] = pos[0][m][c[0]]
                R[1][c[0]] = pos[1][c[0]][c[1]]
                R[2][c[1]] = pos[2][c[1]][m]
        if not any(pos[0][m][w] < R[0][m] and pos[1][w][d] < R[1][w] and pos[2][d][m] < R[2][d]
                   for (m, w, d) in fams):
            return True
    return False


def main():
    lists, problems = read_instance(sys.argv[1])
    assert not problems
    n = len(lists[0])

    # self-test of the solvability routine on random truncated size-3 instances
    import random
    rng = random.Random(7)
    dis = 0
    uns = 0
    for _ in range(3000):
        pos = np.full((3, 3, 3), BIG, np.int64)
        for s in range(3):
            for i in range(3):
                l = rng.sample(range(3), rng.choice((1, 2, 2, 3, 3)))
                for r, j in enumerate(l):
                    pos[s, i, j] = r
        a = solvable(pos)
        b = solvable_slow(pos.tolist())
        dis += (a != b)
        uns += (not a)
    print("self-test of the size-3 routine against a plain version: 3000 random cases, "
          "disagreements = %d (unsolvable among them: %d)" % (dis, uns))

    triples = list(itertools.combinations(range(n), 3))
    found = []      # (men, women, dogs, lens)
    tested = 0
    for M in triples:
        for W in triples:
            for D in triples:
                sets = (M, W, D)
                # longest prefix inside the chosen set, per agent
                maxlen = []
                for s in range(3):
                    tgt = sets[(s + 1) % 3]
                    for i in sets[s]:
                        L = 0
                        for j in lists[s][i]:
                            if j in tgt:
                                L += 1
                            else:
                                break
                        maxlen.append(L)
                # quick necessary condition: at least one family with full prefixes
                if sum(maxlen) < 9:
                    # fewer than 9 edges in all: still test (cheap), no shortcut taken
                    pass
                for lens in itertools.product(*[range(L + 1) for L in maxlen]):
                    pos = np.full((3, 3, 3), BIG, np.int64)
                    q = 0
                    for s in range(3):
                        tgt = sets[(s + 1) % 3]
                        for a, i in enumerate(sets[s]):
                            for r in range(lens[q]):
                                pos[s, a, tgt.index(lists[s][i][r])] = r
                            q += 1
                    tested += 1
                    if not solvable(pos):
                        found.append((M, W, D, lens))
    print("choices of 3 men, 3 women, 3 dogs: %d; truncated top structures tested: %d" % (len(triples) ** 3, tested))
    print("unsolvable ones:", len(found))
    by_set = {}
    for M, W, D, lens in found:
        by_set.setdefault((M, W, D), []).append(lens)
    for (M, W, D), ls in by_set.items():
        print("  men %s, women %s, dogs %s: %d unsolvable truncations" % (M, W, D, len(ls)))
        minimal = [l for l in ls if not any(o != l and all(x <= y for x, y in zip(o, l)) for o in ls)]
        for l in minimal:
            print("    minimal: list lengths men %s women %s dogs %s, edges = %d" % (l[0:3], l[3:6], l[6:9], sum(l)))
            for s, nm in enumerate(("man", "woman", "dog")):
                for a, i in enumerate((M, W, D)[s]):
                    print("      %s %d: %s" % (nm, i, lists[s][i][:l[3 * s + a]]))
    keys = list(by_set)
    disjoint = [(a, b) for a in keys for b in keys if a < b and all(not set(a[s]) & set(b[s]) for s in range(3))]
    print("pairs of unsolvable cores on disjoint agent sets:", len(disjoint))
    sharing = [(a, b) for a in keys for b in keys if a < b]
    print("distinct agent sets carrying an unsolvable core:", len(keys))


if __name__ == "__main__":
    main()
