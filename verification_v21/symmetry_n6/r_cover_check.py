"""Independent check that the 25 first-choice functions in runs/r_tops6.json cover class R at size 6.
In class R man i, woman i and dog i share one list; let t(i) be its first entry. Excluded (solvable):
  L1: a top 3-cycle, i.e. t(t(t(i))) = i for some i (m_i -> w_t(i) -> d_t(t(i)) -> m_t(t(t(i))));
  L2 (E5): a side whose first choices are all different, i.e. t is a permutation.
Every remaining t must be conjugate (t -> s t s^-1, one renaming s of indices on all three sides, which keeps
class R) to exactly one of the 25 listed functions. Written separately from r_topclasses.py (brute force)."""
import itertools, json
n = 6
listed = [tuple(t) for t in json.load(open('runs/r_tops6.json'))]
perms = list(itertools.permutations(range(n)))
def canon(t):
    best = None
    for s in perms:
        inv = [0] * n
        for i in range(n): inv[s[i]] = i
        c = tuple(s[t[inv[j]]] for j in range(n))
        if best is None or c < best: best = c
    return best
need = set(); total = 0
for t in itertools.product(range(n), repeat=n):
    if any(t[t[t[i]]] == i for i in range(n)) or len(set(t)) == n: continue
    total += 1; need.add(canon(t))
have = [canon(t) for t in listed]
ok_listed = all(not any(t[t[t[i]]] == i for i in range(n)) and len(set(t)) < n for t in listed)
print('functions surviving L1, L2:', total, ' conjugacy classes:', len(need), ' listed:', len(listed),
      ' listed pairwise non-conjugate:', len(set(have)) == len(have), ' listed all survive L1, L2:', ok_listed,
      ' cover:', set(have) == need)
