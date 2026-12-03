"""Representatives of all top graphs of size n (each agent -> its first choice) up to renaming within the
sides and rotation of the sides, with lemma flags.

Top graph T = [tm, tw, td]: tm[m] = top woman of man m, tw[w] = top dog of woman w, td[d] = top man of dog d.
Coverage argument (every graph is isomorphic to a listed one):
  - rename men so that tm is non-decreasing, then rename women so that fibre sizes |tm^-1(w)| are
    non-increasing in w and, inside a fibre, men stay sorted (always possible): tm is a "canonical type";
  - two women with equal fibre sizes can be swapped together with their fibres (tm keeps its form), so we
    may also require tw to be non-decreasing on each block of women with equal fibre size;
  - tw on the other women and td arbitrary.
The generated graphs are then reduced to one per class by an exact canonical form (components = cycles of rooted
in-trees; colours = sides; minimum over the 3 rotations). Duplicates would only cost time; the canonical
form is only used to drop duplicates, never to drop a class.
Lemmas (both proved in the paper): L1: some man m has td[tw[tm[m]]] == m (a 3-cycle) -> solvable if
size n-1 is; L2: one side has all first choices different -> solvable.
Usage: python topclasses.py n out.json [open|norot [part parts]]
"""
import sys, json, itertools

def canon(T, n, rot=0):
    # vertices (s, i); edge (s,i) -> (s+1, T[s][i]); colour (s + rot) % 3
    nxt = {(s, i): ((s + 1) % 3, T[s][i]) for s in range(3) for i in range(n)}
    V = list(nxt)
    # find cycle vertices
    oncyc = set()
    for v in V:
        seen = []; x = v; S = set()
        while x not in S: S.add(x); seen.append(x); x = nxt[x]
        # x is on a cycle
        y = x
        while True:
            oncyc.add(y); y = nxt[y]
            if y == x: break
    kids = {v: [] for v in V}
    for v in V:
        if v not in oncyc: kids[nxt[v]].append(v)
    memo = {}
    def tree(v):
        if v in memo: return memo[v]
        r = ((v[0] + rot) % 3, tuple(sorted(tree(c) for c in kids[v])))
        memo[v] = r; return r
    comps = []; done = set()
    for v in V:
        if v in oncyc and v not in done:
            cyc = [v]; y = nxt[v]
            while y != v: cyc.append(y); y = nxt[y]
            done.update(cyc)
            seq = [tree(x) for x in cyc]
            comps.append(min(tuple(seq[k:] + seq[:k]) for k in range(len(seq))))
    return tuple(sorted(comps))

def full_canon(T, n):
    return min(canon(T, n, r) for r in range(3))

def L1(T, n): return any(T[2][T[1][T[0][m]]] == m for m in range(n))
def L2(T, n): return any(len(set(T[s])) == n for s in range(3))

def tm_types(n):
    # partitions of n into fibre sizes (non-increasing), padded with zeros to n women
    def parts(r, mx):
        if r == 0: yield []; return
        for k in range(min(r, mx), 0, -1):
            for p in parts(r - k, k): yield [k] + p
    for p in parts(n, n):
        sizes = p + [0] * (n - len(p))
        tm = [w for w in range(n) for _ in range(sizes[w])]
        yield tm, sizes

if __name__ == '__main__':
    # optional: only open graphs (L1, L2 are invariant under renaming and rotation, so filtering before
    # the canonical form loses no open class); optional part j of P (by tm type index)
    n = int(sys.argv[1]); seen = {}; cand = 0
    only_open = len(sys.argv) > 3 and sys.argv[3] == 'open'
    NOROT = len(sys.argv) > 3 and sys.argv[3] == 'norot'   # all graphs, classes WITHOUT rotation (Burnside check)
    part, parts = (int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else (0, 1)
    for ti, (tm, sizes) in enumerate(tm_types(n)):
        if ti % parts != part: continue
        blocks = [[w for w in range(n) if sizes[w] == s] for s in sorted(set(sizes), reverse=True)]
        # tw: non-decreasing on each block
        per_block = [list(itertools.combinations_with_replacement(range(n), len(b))) for b in blocks]
        for choice in itertools.product(*per_block):
            tw = [None] * n
            for b, vals in zip(blocks, choice):
                for w, v in zip(b, vals): tw[w] = v
            for td in itertools.product(range(n), repeat=n):
                T = [tm, tw, list(td)]
                if only_open and (L1(T, n) or L2(T, n)): continue
                cand += 1
                c = canon(T, n, 0) if NOROT else full_canon(T, n)
                if c not in seen: seen[c] = T
    reps = list(seen.values())
    out = [{'T': T, 'L1': L1(T, n), 'L2': L2(T, n)} for T in reps]
    json.dump(out, open(sys.argv[2], 'w'))
    print(f'n={n}: generated {cand}, classes {len(reps)}, with L1 {sum(o["L1"] for o in out)}, '
          f'with L2 {sum(o["L2"] for o in out)}, open (neither) {sum(1 for o in out if not o["L1"] and not o["L2"])}')
