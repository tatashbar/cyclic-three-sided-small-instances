"""Counterexample-guided search over SYMMETRIC instances of size n (question 3 of the probe).

Classes (agents are numbered side*n + i; side 0 men, 1 women, 2 dogs):
  C2: invariant under g(s,i) = (s, i+n/2 mod n)      (free action of Z2, needs n even)
  C3: invariant under g(s,i) = (s, i+n/3 mod n)      (free action of Z3, needs 3 | n)
  R : invariant under the rotation t(s,i) = (s+1 mod 3, i): man i, woman i, dog i have the same list
      (as lists of indices), i.e. the instance is isomorphic to its side rotation with t^3 = id.
Proof that these classes cover every size-6 instance with a non-trivial automorphism: (S1) to (S3) and the split of class R, Section 4 of the paper.

Outer formula (PySAT CaDiCaL 1.5.3): for each orbit representative a and each pair x < y of agents on
the next side, a variable "a prefers x to y"; transitivity clauses. The preference of any agent is read
from its representative through the group element that maps the representative to it.
Inner: for the proposed instance, cs.find_stable gives a weakly stable matching mu (if none: FOUND).
For mu and all its images under the group, the clause "this matching is blocked" is added, with shared
blocking atoms B(m,w,d | partners) -> (m prefers w to his woman) & (w prefers d ...) & (d prefers m ...).
Outer UNSAT: every instance of the class has one of the recorded matchings weakly stable.

Usage: python sym_engine.py n CLASS out_prefix time_limit_s
"""
import sys, json, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool
sys.path.insert(0, __import__('os').path.dirname(__file__))
from cs import find_stable, blocking

n = int(sys.argv[1]); CL = sys.argv[2]; out = sys.argv[3]; tlim = float(sys.argv[4])
A = 3 * n
def ag(s, i): return s * n + i
def side(a): return a // n
def idx(a): return a % n

if CL == 'C2':
    gen = lambda a: ag(side(a), (idx(a) + n // 2) % n)
elif CL == 'C3':
    gen = lambda a: ag(side(a), (idx(a) + n // 3) % n)
elif CL == 'R':
    gen = lambda a: ag((side(a) + 1) % 3, idx(a))
else:
    raise SystemExit('class?')
# group elements as permutation lists
G = [list(range(A))]
while True:
    h = [gen(G[-1][a]) for a in range(A)]
    if h == G[0]: break
    G.append(h)
ginv = [[0] * A for _ in G]
for k, h in enumerate(G):
    for a in range(A): ginv[k][h[a]] = a
# representative of each agent and group element mapping rep -> agent
rep = {}; how = {}
for a in range(A):
    if a in rep: continue
    for k, h in enumerate(G):
        b = h[a]
        if b not in rep: rep[b] = a; how[b] = k
reps = sorted(set(rep.values()))
for k, h in enumerate(G):   # sanity: group preserves sides cyclically
    for a in range(A):
        assert side(h[(a + n) % A if False else a]) in range(3)
pool = IDPool()
def P(r, x, y):
    """literal: representative r prefers x to y (x != y, both on next side of r)"""
    if x < y: return pool.id(('P', r, x, y))
    return -pool.id(('P', r, y, x))
def pref(a, x, y):
    r = rep[a]; k = how[a]
    hi = ginv[k]
    return P(r, hi[x], hi[y])
S = Cadical153(); nclauses = 0
def add(cl):
    global nclauses
    S.add_clause(cl); nclauses += 1
for r in reps:
    nxt = [ag((side(r) + 1) % 3, j) for j in range(n)]
    for x, y, z in itertools.permutations(nxt, 3):
        add([-P(r, x, y), -P(r, y, z), P(r, x, z)])

# ---- normalisation by renaming inside the class (proved in the paper, (S4) of Section 4) ----
RT = None
for _a in sys.argv[5:]:
    if _a.startswith('tops='): RT = json.loads(_a[5:])
NORM = (len(sys.argv) <= 5 or sys.argv[5] != 'nonorm') and RT is None
def top_is(a, x):
    for y in range(n):
        yy = ag(side(x), y)
        if yy != x: add([pref(a, x, yy)])
if NORM and n == 6:
    M0, W0, D0 = ag(0, 0), ag(1, 0), ag(2, 0)
    if CL in ('C3', 'C2'):
        top_is(W0, D0)          # woman 0's first dog is dog 0
        top_is(D0, M0)          # dog 0's first man is man 0
    if CL == 'C3':
        # stabiliser of 0 in the centraliser: shifts of the odd orbit {1,3,5}
        for a, sd in ((M0, 1), (W0, 2), (D0, 0)):
            for y in (3, 5): add([pref(a, ag(sd, 1), ag(sd, y))])
    if CL == 'C2':
        # stabiliser of 0: maps orbits {1,4},{2,5} to themselves or swapped, with shifts
        for a, sd in ((M0, 1), (W0, 2), (D0, 0)):
            for y in (2, 4, 5): add([pref(a, ag(sd, 1), ag(sd, y))])
            add([pref(a, ag(sd, 2), ag(sd, 5))])
    if CL == 'R':
        # renaming by one permutation pi of indices on all sides: agent 0's list is 1 > 2 > 3 > 4 > 5 (0 anywhere)
        for y in range(1, 5): add([pref(M0, ag(1, y), ag(1, y + 1))])

if RT is not None:
    assert CL == 'R'
    for i in range(n):       # man i's first woman is t(i); women and dogs follow by the class symmetry
        for y in range(n):
            if y != RT[i]: add([pref(ag(0, i), ag(1, RT[i]), ag(1, y))])

# ---- incremental inner solver: pair variables, preferences passed as assumptions ----
ipool = IDPool(); INN = Cadical153()
X = lambda m, w: ipool.id(('X', m, w)); Y = lambda w, d: ipool.id(('Y', w, d)); Z = lambda d, m: ipool.id(('Z', d, m))
Q = lambda a, x, y: ipool.id(('Q', a, x, y)) if x < y else -ipool.id(('Q', a, y, x))
for V in (X, Y, Z):
    for i in range(n):
        INN.add_clause([V(i, j) for j in range(n)]); INN.add_clause([V(j, i) for j in range(n)])
        for j, k in itertools.combinations(range(n), 2):
            INN.add_clause([-V(i, j), -V(i, k)]); INN.add_clause([-V(j, i), -V(k, i)])
for m in range(n):
    for w in range(n):
        for d in range(n):
            INN.add_clause([-X(m, w), -Y(w, d), Z(d, m)])
for m in range(n):
    for w in range(n):
        for d in range(n):
            for w0 in range(n):
                if w0 == w: continue
                for d0 in range(n):
                    if d0 == d: continue
                    for m0 in range(n):
                        if m0 == m: continue
                        INN.add_clause([-X(m, w0), -Y(w, d0), -Z(d, m0), -Q(ag(0, m), ag(1, w), ag(1, w0)),
                                        -Q(ag(1, w), ag(2, d), ag(2, d0)), -Q(ag(2, d), ag(0, m), ag(0, m0))])
def inner(L):
    assum = []
    for s_ in range(3):
        for i in range(n):
            lst = L[s_][i]; a = ag(s_, i); nx = (s_ + 1) % 3
            for p in range(n):
                for q in range(p + 1, n):
                    x, y = ag(nx, lst[p]), ag(nx, lst[q])
                    assum.append(Q(a, x, y))
    if not INN.solve(assumptions=assum): return []
    mod = set(l for l in INN.get_model() if l > 0)
    mu = []
    for m in range(n):
        for w in range(n):
            if X(m, w) in mod:
                for d in range(n):
                    if Y(w, d) in mod: mu.append((m, w, d))
    return [mu]

def lists_from_model(model):
    pos = set(l for l in model if l > 0)
    def val(lit): return (lit in pos) if lit > 0 else (-lit not in pos)
    L = [[None] * n for _ in range(3)]
    for a in range(A):
        s = side(a); nxt = [ag((s + 1) % 3, j) for j in range(n)]
        # sort by number of agents beaten
        score = {x: sum(1 for y in nxt if y != x and val(pref(a, x, y))) for x in nxt}
        L[s][idx(a)] = [idx(x) for x in sorted(nxt, key=lambda x: -score[x])]
    return L

recorded = []
def block_clause(mu):
    # mu: triples of indices; convert to agents
    pw = {}; pd = {}; pm = {}
    for (m, w, d) in mu:
        M, W, D = ag(0, m), ag(1, w), ag(2, d)
        pw[M] = W; pd[W] = D; pm[D] = M
    cl = []
    for M in range(0, n):
        for W in range(n, 2 * n):
            if pw[M] == W: continue
            for D in range(2 * n, 3 * n):
                if pd[W] == D or pm[D] == M: continue
                key = ('B', M, W, D, pw[M], pd[W], pm[D])
                new = key not in pool.obj2id
                b = pool.id(key)
                if new:
                    add([-b, pref(M, W, pw[M])]); add([-b, pref(W, D, pd[W])]); add([-b, pref(D, M, pm[D])])
                cl.append(b)
    add(cl)

def image(mu, h):
    """image of a matching (index triples) under group element h (agent permutation)."""
    tri = []
    for (m, w, d) in mu:
        a = [h[ag(0, m)], h[ag(1, w)], h[ag(2, d)]]
        a.sort(key=side)            # rotation permutes sides; re-sort into (man, woman, dog)
        tri.append(tuple(idx(x) for x in a))
    return sorted(tri)

t0 = time.time(); it = 0
logf = open(out + '.log', 'w')
while True:
    if time.time() - t0 > tlim:
        print('TIMEOUT', it, len(recorded), file=logf, flush=True); print('TIMEOUT'); break
    if not S.solve():
        msg = 'UNSAT class=%s n=%d rounds=%d matchings=%d time=%.1fs vars=%d clauses=%d' % (
            CL, n, it, len(recorded), time.time() - t0, pool.top, nclauses)
        print(msg, file=logf, flush=True); print(msg)
        json.dump(recorded, open(out + '.matchings.json', 'w'))
        break
    L = lists_from_model(S.get_model())
    mus = inner(L)
    if not mus:
        msg = 'FOUND class=%s n=%d rounds=%d time=%.1fs' % (CL, n, it, time.time() - t0)
        print(msg, file=logf, flush=True); print(msg)
        json.dump(L, open(out + '.FOUND.json', 'w'))
        break
    mu = sorted(mus[0])
    seen = set()
    for h in G:
        im = tuple(image(mu, h))
        if im in seen: continue
        seen.add(im)
        assert not blocking(L, list(im)), 'image not stable: symmetry bug'
        recorded.append([list(t) for t in im]); block_clause(list(im))
    it += 1
    if it % 50 == 0:
        print('  it=%d matchings=%d t=%.0fs vars=%d' % (it, len(recorded), time.time() - t0, pool.top), file=logf, flush=True)
