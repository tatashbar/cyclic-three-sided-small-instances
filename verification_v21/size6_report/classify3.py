"""Classify the prefix-minimal size-3 incomplete instances (3DSMI-CYC) with no weakly stable matching.

Agents 0..8, gender g(v) = v % 3 (0 man, 1 woman, 2 dog); v ranks agents of gender g(v)+1 mod 3.
A list is an ordered subset of the three agents of the next gender (incomplete lists allowed).
Matching: disjoint families (m,w,d) with m->w, w->d, d->m all acceptable; unmatched = worst.
Blocking: a family whose three agents each strictly prefer the new partner (single = worst).

Loop: SAT finds an unsolvable instance avoiding (as list prefixes) every core found so far under all
648 symmetries (renaming within each gender, cyclic rotation of genders); it is truncated to a
prefix-minimal core (checked by brute force), canonicalised, recorded and excluded. UNSAT at the end
means: every unsolvable size-3 instance has one of the recorded cores, up to symmetry, as list prefixes.
Outputs: cores3.json, classify3.cnf (final formula), classify3.drat (proof of its unsatisfiability).
"""
import itertools, json, sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool

V = range(9)
def g(v): return v % 3
def nxt(v): return [u for u in V if g(u) == (g(v) + 1) % 3]
TRIPLES = [(m, w, d) for m in V if g(m) == 0 for w in V if g(w) == 1 for d in V if g(d) == 2]

def all_matchings():
    res = []
    for k in range(4):
        for S in itertools.combinations(TRIPLES, k):
            ag = [a for t in S for a in t]
            if len(set(ag)) == len(ag):
                res.append(S)
    return res
MATCHINGS = all_matchings()
assert len(MATCHINGS) == 172

# ---------- brute force on a concrete instance: lists = {v: [u1,u2,..]} ----------
def stable_matchings(L):
    acc = lambda a, b: b in L[a]
    rk = lambda a, b: L[a].index(b) if b in L[a] else 99
    fam = [t for t in TRIPLES if acc(t[0], t[1]) and acc(t[1], t[2]) and acc(t[2], t[0])]
    out = []
    for M in MATCHINGS:
        if not all(t in fam for t in M): continue
        part = {}
        for (m, w, d) in M: part[m], part[w], part[d] = w, d, m
        R = lambda a: rk(a, part[a]) if a in part else 99
        if not any(rk(m, w) < R(m) and rk(w, d) < R(w) and rk(d, m) < R(d) for (m, w, d) in fam):
            out.append(M)
    return out

# ---------- symmetries ----------
def symmetries():
    res = []
    G = [[v for v in V if g(v) == k] for k in range(3)]
    for rot in range(3):
        for p0 in itertools.permutations(range(3)):
            for p1 in itertools.permutations(range(3)):
                for p2 in itertools.permutations(range(3)):
                    P = (p0, p1, p2)
                    s = {}
                    for v in V:
                        k, i = g(v), v // 3
                        k2 = (k + rot) % 3
                        s[v] = 3 * P[k2][i] + k2
                    res.append(s)
    return res
SYMS = symmetries()
assert len(SYMS) == 648 and all(sorted(s.values()) == list(V) for s in SYMS)

def apply(s, L): return {s[v]: [s[u] for u in L[v]] for v in V}
def canon(L):
    return min(json.dumps([apply(s, L)[v] for v in V]) for s in SYMS)

# ---------- SAT model ----------
pool = IDPool()
def r(v, u, k): return pool.id(('r', v, u, k))
def acc(v, u): return pool.id(('acc', v, u))
clauses = []
for v in V:
    for u in nxt(v):
        clauses.append([-acc(v, u)] + [r(v, u, k) for k in range(3)])
        for k in range(3):
            clauses.append([-r(v, u, k), acc(v, u)])
        for k1, k2 in itertools.combinations(range(3), 2):
            clauses.append([-r(v, u, k1), -r(v, u, k2)])
    for k in range(3):
        for u1, u2 in itertools.combinations(nxt(v), 2):
            clauses.append([-r(v, u1, k), -r(v, u2, k)])
        if k > 0:
            for u in nxt(v):   # position k used => position k-1 used
                clauses.append([-r(v, u, k)] + [r(v, x, k - 1) for x in nxt(v)])

def better(v, u, x):
    """aux -> v strictly prefers u to x (x None = single)."""
    key = ('b', v, u, x)
    new = key not in pool.obj2id
    b = pool.id(key)
    if new:
        clauses.append([-b, acc(v, u)])
        if x is not None:
            # b -> (not acc(v,x)) or exists k<k': r(v,u,k) & r(v,x,k')
            alts = []
            for k in range(3):
                for k2 in range(k + 1, 3):
                    a = pool.id(('lt', v, u, x, k, k2))
                    clauses.append([-a, r(v, u, k)]); clauses.append([-a, r(v, x, k2)])
                    alts.append(a)
            clauses.append([-b, -acc(v, x)] + alts)
    return b

for M in MATCHINGS:
    part = {}
    for (m, w, d) in M: part[m], part[w], part[d] = w, d, m
    lits = []
    for (m, w, d) in M:   # M not a matching: some edge of some family missing
        nf = pool.id(('nf', m, w, d))
        lits.append(nf)
    for (m, w, d) in TRIPLES:
        if part.get(m) == w or part.get(w) == d or part.get(d) == m: continue
        bl = pool.id(('bl', M, (m, w, d)))
        for (a, b) in ((m, w), (w, d), (d, m)):
            clauses.append([-bl, better(a, b, part.get(a))])
        lits.append(bl)
    clauses.append(lits)
for (m, w, d) in TRIPLES:
    clauses.append([-pool.id(('nf', m, w, d)), -acc(m, w), -acc(w, d), -acc(d, m)])

def model_to_lists(model):
    pos = set(l for l in model if l > 0)
    L = {}
    for v in V:
        lst = [None] * 3
        for u in nxt(v):
            for k in range(3):
                if r(v, u, k) in pos: lst[k] = u
        L[v] = [u for u in lst if u is not None]
    return L

def minimise(L):
    L = {v: list(L[v]) for v in V}
    changed = True
    while changed:
        changed = False
        for v in V:
            if L[v]:
                T = dict(L); T[v] = L[v][:-1]
                if not stable_matchings(T):
                    L = T; changed = True
    return L

def exclusion_clauses(H):
    out = []
    for s in SYMS:
        Hs = apply(s, H)
        out.append([-r(v, u, k) for v in V for k, u in enumerate(Hs[v])])
    return out

if __name__ == '__main__':
    S = Cadical153(bootstrap_with=clauses)
    cores = []
    while S.solve():
        L = model_to_lists(S.get_model())
        assert not stable_matchings(L), L
        H = minimise(L)
        assert not stable_matchings(H)
        c = canon(H)
        assert c not in [x['canon'] for x in cores]
        cores.append({'lists': H, 'canon': c, 'edges': sum(len(H[v]) for v in V)})
        print('core', len(cores), 'edges', cores[-1]['edges'], H, flush=True)
        ex = exclusion_clauses(H)
        clauses.extend(ex)
        for cl in ex: S.add_clause(cl)
    print('UNSAT: classification complete,', len(cores), 'cores')
    json.dump([{'lists': {str(v): c['lists'][v] for v in V}, 'edges': c['edges']} for c in cores],
              open('cores3.json', 'w'), indent=1)
    with open('classify3.cnf', 'w') as f:
        f.write(f'p cnf {pool.top} {len(clauses)}\n')
        for cl in clauses: f.write(' '.join(map(str, cl)) + ' 0\n')
    P = Cadical153(bootstrap_with=clauses, with_proof=True)
    assert not P.solve()
    with open('classify3.drat', 'w') as f:
        for line in P.get_proof(): f.write(line + '\n')
    print('proof lines', len(P.get_proof()))
