"""Second, separately written check of a cube_engine.py certificate (.cert.json). Shares no code with it.

Checks:
 1. every matching is a perfect matching;
 2. the split tree covers the root: each split node has exactly one child per agent not yet in the split
    agent's prefix, and the children's prefixes equal the parent's except that agent's, extended by one;
 3. the root is the stated class (N1, or the stated first choices);
 4. every leaf is closed: an own one-hot CNF (as check_t1.py: X(s,a,u,k) = agent a of side s has u at
    position k), with the root class and "every listed matching is blocked", is UNSAT under the
    assumptions X(s,a,pre[j],j) for the leaf's prefixes. One formula, one solver call per leaf (Glucose 4).
Usage: python check_cube.py FILE.cert.json   (env CHECK_SOLVER=cd153: CaDiCaL 1.5.3 instead of Glucose 4.1)
"""
import sys, json, itertools, time
from pysat.solvers import Glucose4
from pysat.formula import IDPool

import gzip
D = json.load(gzip.open(sys.argv[1], 'rt') if sys.argv[1].endswith('.gz') else open(sys.argv[1])); n = D['n']; MS = D['matchings']; nodes = D['nodes']; cls = D['class']
assert D['status'] == 'UNSAT', D['status']
pool = IDPool(); cl = []
X = lambda s, a, u, k: pool.id(('x', s, a, u, k))
for s in range(3):
    for a in range(n):
        for k in range(n):
            cl.append([X(s, a, u, k) for u in range(n)])
            for u, u2 in itertools.combinations(range(n), 2): cl.append([-X(s, a, u, k), -X(s, a, u2, k)])
        for u in range(n):
            cl.append([X(s, a, u, k) for k in range(n)])
            for k, k2 in itertools.combinations(range(n), 2): cl.append([-X(s, a, u, k), -X(s, a, u, k2)])
root = nodes[0]['pre']
if cls == 'N1':
    for k in range(n):
        cl.append([X(1, 0, k, k)]); cl.append([X(2, 0, k, k)])
    for u in range(1, n):
        for u2 in range(u + 1, n):
            for k in range(n):
                cl.append([-X(0, 0, u2, k)] + [X(0, 0, u, j) for j in range(k)])
    assert all(v == [] for key, v in root.items() if key not in ('1,0', '2,0')), 'root prefixes'
    assert root['1,0'] == list(range(n)) and root['2,0'] == list(range(n))
elif cls.startswith('tops:'):
    T = json.loads(cls[5:])
    for s in range(3):
        for a in range(n):
            cl.append([X(s, a, T[s][a], 0)])
            assert root[f'{s},{a}'] == [T[s][a]], 'root prefixes'
    if D.get('symb'):
        # symmetry breaking of the engine (sibling leaves), recomputed here from the class: groups of women,
        # then of men, with the same first choice and ranked first by nobody; second choices non-decreasing
        groups = []
        for s in (1, 0):
            indeg = {a: sum(1 for b in range(n) if T[(s - 1) % 3][b] == a) for a in range(n)}
            for t in range(n):
                g = [a for a in range(n) if T[s][a] == t and indeg[a] == 0]
                if len(g) > 1: groups.append([s, g])
        assert groups == D['symb'], 'symmetry groups differ'
        for s, g in groups:
            for a, b in zip(g, g[1:]):
                for x in range(n):
                    for y in range(x):
                        cl.append([-X(s, a, x, 1), -X(s, b, y, 1)])
elif cls.startswith('path:'):
    K = int(cls.split(':')[1]); L0 = list(range(1, K + 1)) + [0] + list(range(K + 1, n))
    for s, L in ((0, list(range(n))), (1, list(range(n))), (2, L0)):
        for k, u in enumerate(L): cl.append([X(s, 0, u, k)])
        assert root[f'{s},0'] == L
    assert all(v == [] for key, v in root.items() if key not in ('0,0', '1,0', '2,0'))
else:
    raise SystemExit('class?')
def before(s, a, u, u2):
    key = ('b', s, a, u, u2)
    if key not in pool.obj2id:
        b = pool.id(key)
        for k in range(n):
            cl.append([-b, -X(s, a, u2, k)] + [X(s, a, u, j) for j in range(k)])
    return pool.id(key)
for M in MS:
    assert len(M) == n and all(sorted(t[j] for t in M) == list(range(n)) for j in range(3)), 'not perfect'
    W = {t[0]: t[1] for t in M}; Dg = {t[1]: t[2] for t in M}; Mn = {t[2]: t[0] for t in M}
    lits = []
    for m in range(n):
        for w in range(n):
            for d in range(n):
                if w == W[m] or d == Dg[w] or m == Mn[d]: continue
                key = ('blk', m, w, d, W[m], Dg[w], Mn[d])
                if key not in pool.obj2id:
                    t = pool.id(key)
                    cl.append([-t, before(0, m, w, W[m])]); cl.append([-t, before(1, w, d, Dg[w])])
                    cl.append([-t, before(2, d, m, Mn[d])])
                lits.append(pool.id(key))
    cl.append(lits)
# tree coverage
leaves = []
for nd in nodes:
    if nd['children'] is None:
        assert nd.get('closed'), f'node {nd["id"]} neither split nor closed'
        leaves.append(nd); continue
    s_a = nd['split']; p = nd['pre'][s_a]
    kids = [nodes[c] for c in nd['children']]
    ext = sorted(k['pre'][s_a][-1] for k in kids)
    assert ext == sorted(u for u in range(n) if u not in p), f'children of {nd["id"]} do not cover'
    for k in kids:
        assert k['pre'][s_a][:-1] == p and len(k['pre'][s_a]) == len(p) + 1
        assert all(k['pre'][o] == nd['pre'][o] for o in nd['pre'] if o != s_a)
reach = set(); st = [0]
while st:
    v = st.pop(); reach.add(v); st += nodes[v]['children'] or []
assert reach == set(range(len(nodes))), 'unreachable nodes'
import os
from pysat.solvers import Cadical153
S = (Cadical153 if os.environ.get('CHECK_SOLVER') == 'cd153' else Glucose4)(bootstrap_with=cl); t0 = time.time(); bad = 0
for nd in leaves:
    A = []
    for key, p in nd['pre'].items():
        s, a = map(int, key.split(','))
        A += [X(s, a, u, j) for j, u in enumerate(p)]
    if S.solve(assumptions=A): bad += 1; print('leaf NOT closed:', nd['id'])
print(f'{sys.argv[1]}: n={n} class={cls[:40]} matchings={len(MS)} nodes={len(nodes)} leaves={len(leaves)} '
      f'clauses={len(cl)} -> {"ALL LEAVES UNSAT, tree covers the root (certificate confirmed)" if not bad else str(bad) + " LEAVES SAT: NOT CONFIRMED"} {time.time()-t0:.1f}s')
