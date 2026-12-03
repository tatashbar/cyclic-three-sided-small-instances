"""Counterexample-guided search, size n, complete lists, with a size-3 core fixed at the top of nine lists.

Usage: python t2_engine.py n core.json core_index out_prefix [time_limit_s] [k_per_iter]

Outer formula (preferences): P(s,i,x,y) = agent i of side s strictly prefers x to y (transitive order).
Core: core agent v (side v%3, index v//3) has list prefix H[v]: H[v][0] > H[v][1] > ... > everyone else.
Symmetry breaking (stated in Section 2 of the paper, without a written proof): free women sorted by their top dog, then free men sorted by
their top woman (both achievable by renaming free agents of that side).
Each round: solve outer; for the proposed instance list up to k weakly stable matchings (inner SAT);
for each, add "this matching is blocked". Outer UNSAT: every instance in the class has one of the
recorded matchings weakly stable. Certificate: out_prefix.matchings.json + out_prefix.cnf + out_prefix.drat
"""
import sys, json, time, itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool

n = int(sys.argv[1]); cores = json.load(open(sys.argv[2])); ci = int(sys.argv[3]); out = sys.argv[4]
tlim = float(sys.argv[5]) if len(sys.argv) > 5 else 1e9
kper = int(sys.argv[6]) if len(sys.argv) > 6 else 1
H = {int(v): lst for v, lst in cores[ci]['lists'].items()} if ci >= 0 else {}   # ci = -1: no core

pool = IDPool()
clauses = []
def add(cl): clauses.append(cl); S.add_clause(cl)
S = Cadical153()

def P(s, i, x, y):
    assert x != y
    if x < y: return pool.id(('p', s, i, x, y))
    return -pool.id(('p', s, i, y, x))
for s in range(3):
    for i in range(n):
        for a, b, c in itertools.permutations(range(n), 3):
            add([-P(s, i, a, b), -P(s, i, b, c), P(s, i, a, c)])
for v, lst in H.items():
    s, i = v % 3, v // 3
    pre = [u // 3 for u in lst]
    for k, x in enumerate(pre):
        for y in range(n):
            if y != x and y not in pre[:k]:
                add([P(s, i, x, y)])
def top(s, i, x):
    """aux -> x is the top of agent (s,i)"""
    key = ('top', s, i, x)
    new = key not in pool.obj2id
    t = pool.id(key)
    if new:
        for y in range(n):
            if y != x: add([-t, P(s, i, x, y)])
        add([t] + [-P(s, i, x, y) for y in range(n) if y != x])  # top <- all
    return t
import os
EMBED = os.environ.get('EMBED')   # padding mode: path of a smaller instance (txt) whose relative orders are fixed
if EMBED:
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(EMBED):
        if line[0] != "#" and ":" in line:
            head, lst = line.split(":"); kind, idx = head.split()
            rows[kind][int(idx)] = [int(v) for v in lst.split()]
    E = [rows["man"], rows["woman"], rows["dog"]]
    for s in range(3):
        for i, lst in E[s].items():
            for a in range(len(lst)):
                for b in range(a + 1, len(lst)):
                    add([P(s, i, lst[a], lst[b])])   # old agent keeps the order of old agents
    print('embedded', EMBED, 'size', len(E[0]), flush=True)
FREE = list(range(3, n)) if not EMBED else []   # no renaming normalisation in padding mode
for s in (1, 0):   # women then men
    for a, b in zip(FREE, FREE[1:]):
        for x in range(n):
            for y in range(x):
                add([-top(s, a, x), -top(s, b, y)])   # top(a) <= top(b)

def tau(m, w, d, w1, d1, m1):
    """atom <-> (m prefers w to w1) & (w prefers d to d1) & (d prefers m to m1)"""
    key = ('t', m, w, d, w1, d1, m1)
    new = key not in pool.obj2id
    t = pool.id(key)
    if new:
        ls = [P(0, m, w, w1), P(1, w, d, d1), P(2, d, m, m1)]
        for l in ls: add([-t, l])
        add([t] + [-l for l in ls])
    return t

def blocked_clause(M):
    W = {m: w for m, w, d in M}; D = {w: d for m, w, d in M}; Mm = {d: m for m, w, d in M}
    return [tau(m, w, d, W[m], D[w], Mm[d]) for m in range(n) for w in range(n) for d in range(n)
            if w != W[m] and d != D[w] and m != Mm[d]]

def inner(model, k):
    pos = set(l for l in model if l > 0)
    def pref(s, i, x, y):
        v = P(s, i, x, y); return (v in pos) if v > 0 else (-v not in pos)
    q = IDPool(); C = Cadical153()
    mw = lambda m, w: q.id(('mw', m, w)); wd = lambda w, d: q.id(('wd', w, d)); dm = lambda d, m: q.id(('dm', d, m))
    for f in (mw, wd, dm):
        for a in range(n):
            C.add_clause([f(a, b) for b in range(n)]); C.add_clause([f(b, a) for b in range(n)])
            for b, c in itertools.combinations(range(n), 2):
                C.add_clause([-f(a, b), -f(a, c)]); C.add_clause([-f(b, a), -f(c, a)])
    # consistency: m-w and w-d => d-m
    for m in range(n):
        for w in range(n):
            for d in range(n):
                C.add_clause([-mw(m, w), -wd(w, d), dm(d, m)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                for w1 in range(n):
                    if w1 == w or not pref(0, m, w, w1): continue
                    for d1 in range(n):
                        if d1 == d or not pref(1, w, d, d1): continue
                        for m1 in range(n):
                            if m1 == m or not pref(2, d, m, m1): continue
                            C.add_clause([-mw(m, w1), -wd(w, d1), -dm(d, m1)])
    res = []
    while len(res) < k and C.solve():
        mp = set(l for l in C.get_model() if l > 0)
        W = {m: w for m in range(n) for w in range(n) if mw(m, w) in mp}
        D = {w: d for w in range(n) for d in range(n) if wd(w, d) in mp}
        M = [(m, W[m], D[W[m]]) for m in range(n)]
        res.append(M)
        C.add_clause([-mw(m, W[m]) for m in range(n)] + [-wd(w, D[w]) for w in range(n)])
    return res

if __name__ == '__main__':
    t0 = time.time(); matchings = []; it = 0
    status = 'STOPPED'
    if len(sys.argv) > 7 and sys.argv[7] == 'seed':
        # seed: every matching that matches the core agents among themselves (indices 0..2 of each side)
        # and the free agents among themselves
        C3 = [(0, 1, 2)]; F = list(range(3, n))
        for pw in itertools.permutations(range(3)):
            for pd in itertools.permutations(range(3)):
                for qw in itertools.permutations(F):
                    for qd in itertools.permutations(F):
                        M = [(m, pw[m], pd[pw[m]]) for m in range(3)] + \
                            [(m, qw[m - 3], qd[qw[m - 3] - 3]) for m in F]
                        add(blocked_clause(M)); matchings.append(M)
        print('seeded', len(matchings), flush=True)
    while time.time() - t0 < tlim:
        if not S.solve():
            status = 'UNSAT'; break
        Ms = inner(S.get_model(), kper)
        if not Ms:
            status = 'FOUND'; break
        for M in Ms:
            add(blocked_clause(M)); matchings.append(M)
        it += 1
        if it % 100 == 0:
            print(f'  it={it} matchings={len(matchings)} t={time.time()-t0:.0f}s vars={pool.top}', flush=True)
    print(f'n={n} core={ci} {status} rounds={it} matchings={len(matchings)} time={time.time()-t0:.1f}s', flush=True)
    json.dump({'n': n, 'core': ci, 'H': {str(k): v for k, v in H.items()}, 'embed': EMBED, 'status': status, 'matchings': matchings},
              open(out + '.matchings.json', 'w'))
    if status == 'FOUND':
        pos = set(l for l in S.get_model() if l > 0)
        L = {}
        for s in range(3):
            for i in range(n):
                L[f'{s},{i}'] = sorted(range(n), key=lambda x: -sum(
                    1 for y in range(n) if y != x and ((P(s, i, x, y) in pos) if P(s, i, x, y) > 0 else (-P(s, i, x, y) not in pos))))
        json.dump(L, open(out + '.FOUND.json', 'w'))
    if status == 'UNSAT':
        with open(out + '.cnf', 'w') as f:
            f.write(f'p cnf {pool.top} {len(clauses)}\n')
            for cl in clauses: f.write(' '.join(map(str, cl)) + ' 0\n')
        Pf = Cadical153(bootstrap_with=clauses, with_proof=True)
        assert not Pf.solve()
        with open(out + '.drat', 'w') as f:
            for line in Pf.get_proof(): f.write(line + '\n')
        print('proof written', flush=True)
