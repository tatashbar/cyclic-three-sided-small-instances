"""Counterexample-guided search with adaptive splitting (cube and conquer) in ONE incremental outer solver.

Usage: python cube_engine.py n out_prefix CLASS conf_budget node_rounds k time_limit_s [fix]
  CLASS = path:K: see t6_engine.py (idea 1); 'fix': inner only uses matchings containing (0,0,0).
  CLASS = N1 (all instances, normalisation N1; not used for the certificates published with the paper) or tops:[[..],[..],[..]] (a class of first
          choices, no renaming).
A node of the search is a set of list prefixes: agent (s,i) ranks pre[(s,i)] first, in that order, above
everyone else. The root has the prefixes given by CLASS. At a node the outer solver (CaDiCaL 1.9.5, with the
node's prefixes as assumptions) proposes an instance in which every recorded matching is blocked; the inner
solver lists up to k weakly stable matchings of it, each becomes a permanent clause "this matching is
blocked" (valid everywhere: a counterexample blocks every matching). A node closes when the outer solver
says UNSAT under its assumptions. If a call exceeds conf_budget conflicts or the node used node_rounds
rounds, the node is split: one agent (shortest prefix first) gets its next list entry fixed, one child per
possible entry. The children cover the node. Output out_prefix.cert.json: matchings, split tree, leaves.
"""
import sys, json, time, itertools
from pysat.solvers import Cadical195, Cadical153
from pysat.formula import IDPool

n = int(sys.argv[1]); out = sys.argv[2]; CLASS = sys.argv[3]; BUD = int(sys.argv[4]); NR = int(sys.argv[5])
kper = int(sys.argv[6]); tlim = float(sys.argv[7])
R = range(n)
pool = IDPool(); S = Cadical195(); nclauses = 0
def add(cl):
    global nclauses
    S.add_clause(cl); nclauses += 1
def P(s, i, x, y):
    if x < y: return pool.id(('p', s, i, x, y))
    return -pool.id(('p', s, i, y, x))
for s in range(3):
    for i in R:
        for a, b, c in itertools.permutations(R, 3):
            add([-P(s, i, a, b), -P(s, i, b, c), P(s, i, a, c)])
def fix_list(s, i, lst):
    for a in range(len(lst)):
        for b in range(a + 1, len(lst)):
            add([P(s, i, lst[a], lst[b])])
root = {(s, i): [] for s in range(3) for i in R}
if CLASS == 'N1':
    fix_list(1, 0, list(R)); fix_list(2, 0, list(R)); fix_list(0, 0, list(range(1, n)))
    root[(1, 0)] = list(R); root[(2, 0)] = list(R)
elif CLASS.startswith('tops:'):
    TOPS = json.loads(CLASS[5:])
    for s in range(3):
        for i in R: root[(s, i)] = [TOPS[s][i]]
elif CLASS.startswith('path:'):      # idea 1: man 0 -> woman 0 -> dog 0, dog 0 has K men above man 0 (N2)
    K = int(CLASS.split(':')[1])
    L0 = list(range(1, K + 1)) + [0] + list(range(K + 1, n))
    fix_list(0, 0, list(R)); fix_list(1, 0, list(R)); fix_list(2, 0, L0)
    root[(0, 0)] = list(R); root[(1, 0)] = list(R); root[(2, 0)] = L0
else:
    raise SystemExit('class?')
import os
PHASE = os.environ.get('PHASE') == '1'
FIX = len(sys.argv) > 8 and sys.argv[8] == 'fix'   # inner: only matchings containing (0,0,0)
def above(s, i, prefix):
    """literal: the last element of prefix is above every agent not in prefix (aux, one direction)"""
    x = prefix[-1]; rest = [y for y in R if y not in prefix]
    key = ('ab', s, i, x, tuple(sorted(rest)))
    new = key not in pool.obj2id
    a = pool.id(key)
    if new:
        for y in rest: add([-a, P(s, i, x, y)])
    return a
def assumptions(pre):
    lits = []
    for (s, i), p in pre.items():
        for j in range(len(p)):
            if len(p) == n and (s, i) in ((0, 0), (1, 0), (2, 0)) and CLASS != 'tops' and not CLASS.startswith('tops'): break   # fixed by units
            lits.append(above(s, i, p[:j + 1]))
    return lits

def tau(m, w, d, w1, d1, m1):
    key = ('t', m, w, d, w1, d1, m1)
    new = key not in pool.obj2id
    t = pool.id(key)
    if new:
        ls = [P(0, m, w, w1), P(1, w, d, d1), P(2, d, m, m1)]
        for l in ls: add([-t, l])
        add([t] + [-l for l in ls])
    return t
INERT = os.environ.get('INERT') == '1'
def closures(pos, M):
    """sub-matchings of M closed upward: with every agent, the triples of all agents it prefers to its partner"""
    pref = lambda s, i, x, y: (P(s, i, x, y) in pos) if P(s, i, x, y) > 0 else (-P(s, i, x, y) not in pos)
    part = [{m: w for m, w, d in M}, {w: d for m, w, d in M}, {d: m for m, w, d in M}]
    tri = [{m: t for t in M for m in [t[0]]}, {t[1]: t for t in M}, {t[2]: t for t in M}]
    out = set()
    for t0 in M:
        P_ = {t0}; todo = [t0]
        while todo:
            t = todo.pop()
            for s in range(3):
                a = t[s]; nxt = (s + 1) % 3
                for b in R:
                    if b != part[s][a] and pref(s, a, b, part[s][a]):
                        u = tri[nxt][b]
                        if u not in P_: P_.add(u); todo.append(u)
        out.add(tuple(sorted(P_)))
    return out
def inert_clause(Pm):
    """clause 'the partial matching Pm is not inert' (Lemma E; option not used for the published certificates)"""
    A = [set(t[s] for t in Pm) for s in range(3)]
    part = [{m: w for m, w, d in Pm}, {w: d for m, w, d in Pm}, {d: m for m, w, d in Pm}]
    lits = []
    for s in range(3):
        for a in A[s]:
            for b in R:
                if b not in A[(s + 1) % 3]: lits.append(P(s, a, b, part[s][a]))
    for m in A[0]:
        for w in A[1]:
            for d in A[2]:
                if w != part[0][m] and d != part[1][w] and m != part[2][d]:
                    lits.append(tau(m, w, d, part[0][m], part[1][w], part[2][d]))
    return lits
# INERT=2: a second incremental solver that finds a smallest inert partial matching of the proposed instance
if os.environ.get('INERT') == '2':
    from pysat.card import CardEnc, EncType
    Z = Cadical153(); zq = IDPool()
    zp = lambda s, i, x, y: zq.id(('p', s, i, x, y)) if x < y else -zq.id(('p', s, i, y, x))
    yv = lambda m, w, d: zq.id(('y', m, w, d))
    TR = [(m, w, d) for m in R for w in R for d in R]
    pmw = lambda m, w: zq.id(('pmw', m, w)); pwd = lambda w, d: zq.id(('pwd', w, d)); pdm = lambda d, m: zq.id(('pdm', d, m))
    inn = lambda s, a: zq.id(('in', s, a))
    for (m, w, d) in TR:
        for v in (pmw(m, w), pwd(w, d), pdm(d, m)): Z.add_clause([-yv(m, w, d), v])
    for m in R:
        for w in R: Z.add_clause([-pmw(m, w)] + [yv(m, w, d) for d in R])
    for w in R:
        for d in R: Z.add_clause([-pwd(w, d)] + [yv(m, w, d) for m in R])
    for d in R:
        for m in R: Z.add_clause([-pdm(d, m)] + [yv(m, w, d) for w in R])
    for s_, f in ((0, lambda a: [yv(a, w, d) for w in R for d in R]), (1, lambda a: [yv(m, a, d) for m in R for d in R]),
                  (2, lambda a: [yv(m, w, a) for m in R for w in R])):
        for a in R:
            ys = f(a)
            Z.add_clause([-inn(s_, a)] + ys)
            for y_ in ys: Z.add_clause([-y_, inn(s_, a)])
            for y1, y2 in itertools.combinations(ys, 2): Z.add_clause([-y1, -y2])
    Z.add_clause([yv(*t) for t in TR])                 # nonempty
    # upward closed: a in triple with partner p, a prefers b to p -> b is in
    for (m, w, d) in TR:
        for w2 in R:
            if w2 != w: Z.add_clause([-yv(m, w, d), -zp(0, m, w2, w), inn(1, w2)])
        for d2 in R:
            if d2 != d: Z.add_clause([-yv(m, w, d), -zp(1, w, d2, d), inn(2, d2)])
        for m2 in R:
            if m2 != m: Z.add_clause([-yv(m, w, d), -zp(2, d, m2, m), inn(0, m2)])
    # no internal blocking triple
    for m in R:
        for w in R:
            for d in R:
                for w1 in R:
                    if w1 == w: continue
                    for d1 in R:
                        if d1 == d: continue
                        for m1 in R:
                            if m1 == m: continue
                            Z.add_clause([-pmw(m, w1), -pwd(w, d1), -pdm(d, m1),
                                          -zp(0, m, w, w1), -zp(1, w, d, d1), -zp(2, d, m, m1)])
    tot = CardEnc.atmost([yv(*t) for t in TR], bound=n, vpool=zq, encoding=EncType.seqcounter)
    # sequential counter with bound n; to bound by k we add "at most k" per k separately with selectors
    KSEL = {}
    for k_ in range(1, n):
        c = CardEnc.atmost([yv(*t) for t in TR], bound=k_, vpool=zq, encoding=EncType.seqcounter)
        sel_ = zq.id(('ksel', k_)); KSEL[k_] = sel_
        for cl in c.clauses: Z.add_clause([-sel_] + cl)
    def smallest_inert(pos, maxk):
        assum = [zq.id(('p',) + v) * (1 if pool.id(('p',) + v) in pos else -1) for v in PV]
        for k_ in range(1, maxk + 1):
            if Z.solve(assumptions=assum + [KSEL[k_]]):
                mp = set(l for l in Z.get_model() if l > 0)
                return [t for t in TR if yv(*t) in mp]
        return None
def blocked_clause(M):
    W = {m: w for m, w, d in M}; D = {w: d for m, w, d in M}; Mm = {d: m for m, w, d in M}
    return [tau(m, w, d, W[m], D[w], Mm[d]) for m in R for w in R for d in R
            if w != W[m] and d != D[w] and m != Mm[d]]

q = IDPool(); C = Cadical153()
def ip(s, i, x, y):
    if x < y: return q.id(('p', s, i, x, y))
    return -q.id(('p', s, i, y, x))
mw = lambda m, w: q.id(('mw', m, w)); wd = lambda w, d: q.id(('wd', w, d)); dm = lambda d, m: q.id(('dm', d, m))
for f in (mw, wd, dm):
    for a in R:
        C.add_clause([f(a, b) for b in R]); C.add_clause([f(b, a) for b in R])
        for b, c in itertools.combinations(R, 2):
            C.add_clause([-f(a, b), -f(a, c)]); C.add_clause([-f(b, a), -f(c, a)])
for m in R:
    for w in R:
        for d in R:
            C.add_clause([-mw(m, w), -wd(w, d), dm(d, m)])
            for w1 in R:
                if w1 == w: continue
                for d1 in R:
                    if d1 == d: continue
                    for m1 in R:
                        if m1 == m: continue
                        C.add_clause([-mw(m, w1), -wd(w, d1), -dm(d, m1),
                                      -ip(0, m, w, w1), -ip(1, w, d, d1), -ip(2, d, m, m1)])
PV = [(s, i, x, y) for s in range(3) for i in R for x, y in itertools.combinations(R, 2)]
nsel = 0
MAXTOP = os.environ.get('MAXTOP') == '1'
if MAXTOP and CLASS.startswith('tops:'):
    from pysat.card import CardEnc, EncType
    _T = json.loads(CLASS[5:])
    TOPIND = [mw(m, _T[0][m]) for m in R] + [wd(w, _T[1][w]) for w in R] + [dm(d, _T[2][d]) for d in R]
    TOPSEL = {}
    for b_ in range(1, 3 * n + 1):
        sel_ = q.id(('topsel', b_)); TOPSEL[b_] = sel_
        for cl in CardEnc.atleast(TOPIND, bound=b_, vpool=q, encoding=EncType.seqcounter).clauses:
            C.add_clause([-sel_] + cl)
def inner(model, k):
    global nsel
    pos = set(l for l in model if l > 0)
    assum = [q.id(('p',) + v) * (1 if pool.id(('p',) + v) in pos else -1) for v in PV]
    nsel += 1; sel = q.id(('sel', nsel)); res = []
    if PHASE:   # prefer matchings that give agents their first choices in the proposed instance
        pref = lambda s, i, x, y: (P(s, i, x, y) in pos) if P(s, i, x, y) > 0 else (-P(s, i, x, y) not in pos)
        tp = lambda s, i: next(x for x in R if all(pref(s, i, x, y) for y in R if y != x))
        C.set_phases([mw(m, tp(0, m)) for m in R] + [wd(w, tp(1, w)) for w in R] + [dm(d, tp(2, d)) for d in R])
    if MAXTOP and CLASS.startswith('tops:') and C.solve(assumptions=assum):
        # first matching: the largest number of agents with their first choice (class tops are fixed)
        best = None; b = 0
        while b + 1 <= 3 * n and C.solve(assumptions=assum + [TOPSEL[b + 1]]):
            mp = set(l for l in C.get_model() if l > 0)
            best = mp; b = sum(1 for g in TOPIND if g in mp)
        if best is not None and os.environ.get('MAXTOP2') == '1':
            # second level: keep >= b first choices, maximise the number of agents with first OR second choice
            prf = lambda s, i, x, y: (P(s, i, x, y) in pos) if P(s, i, x, y) > 0 else (-P(s, i, x, y) not in pos)
            def two(s, i):
                L = sorted(R, key=lambda x: -sum(1 for y in R if y != x and prf(s, i, x, y))); return L[:2]
            Hs = []
            for (s_, f_) in ((0, mw), (1, wd), (2, dm)):
                for a in R:
                    nsel += 1; h = q.id(('h2', nsel)); Hs.append(h)
                    C.add_clause([-h] + [f_(a, x) for x in two(s_, a)])
            c = sum(1 for (s_, f_) in ((0, mw), (1, wd), (2, dm)) for a in R if any(f_(a, x) in best for x in two(s_, a)))
            while c + 1 <= 3 * n:
                nsel += 1; sl = q.id(('h2sel', nsel))
                for cl in CardEnc.atleast(Hs, bound=c + 1, vpool=q, encoding=EncType.seqcounter).clauses:
                    C.add_clause([-sl] + cl)
                ok = C.solve(assumptions=assum + ([TOPSEL[b]] if b else []) + [sl])
                if ok: best = set(l for l in C.get_model() if l > 0)
                C.add_clause([-sl])
                if not ok: break
                c = sum(1 for (s_, f_) in ((0, mw), (1, wd), (2, dm)) for a in R if any(f_(a, x) in best for x in two(s_, a)))
        if best is not None:
            W = {m: w for m in R for w in R if mw(m, w) in best}
            D = {w: d for w in R for d in R if wd(w, d) in best}
            M = [(m, W[m], D[W[m]]) for m in R]; res.append(M)
            C.add_clause([-sel] + [-mw(m, W[m]) for m in R] + [-wd(w, D[w]) for w in R])
    while len(res) < k and C.solve(assumptions=assum + [sel] + ([mw(0, 0), wd(0, 0)] if FIX else [])):
        mp = set(l for l in C.get_model() if l > 0)
        W = {m: w for m in R for w in R if mw(m, w) in mp}
        D = {w: d for w in R for d in R if wd(w, d) in mp}
        M = [(m, W[m], D[W[m]]) for m in R]
        res.append(M)
        C.add_clause([-sel] + [-mw(m, W[m]) for m in R] + [-wd(w, D[w]) for w in R])
    C.add_clause([-sel])
    return res
def lists_of(model):
    pos = set(l for l in model if l > 0)
    pref = lambda s, i, x, y: (P(s, i, x, y) in pos) if P(s, i, x, y) > 0 else (-P(s, i, x, y) not in pos)
    return {f'{s},{i}': sorted(R, key=lambda x: -sum(1 for y in R if y != x and pref(s, i, x, y)))
            for s in range(3) for i in R}

if __name__ == '__main__':
    t0 = time.time(); matchings = []; rounds = 0; status = 'UNSAT'
    NSEED = int(os.environ.get('SEED', '0'))
    if NSEED and CLASS.startswith('tops:'):   # seed: matchings giving the most agents their first choice
        TT = json.loads(CLASS[5:]); sc = []
        for pw in itertools.permutations(R):
            a = sum(1 for m in R if pw[m] == TT[0][m])
            for pd in itertools.permutations(R):
                b = a + sum(1 for w in R if pd[w] == TT[1][w])
                M = [(m, pw[m], pd[pw[m]]) for m in R]
                sc.append((-(b + sum(1 for (m, w, d) in M if TT[2][d] == m)), M))
        sc.sort(key=lambda x: x[0])
        for _, M in sc[:NSEED]:
            add(blocked_clause(M)); matchings.append(M)
        print('seeded', NSEED, 'best score', -sc[0][0], 'cut-off score', -sc[NSEED - 1][0], flush=True)
    nodes = [{'id': 0, 'pre': {f'{s},{i}': p for (s, i), p in root.items()}, 'children': None, 'split': None}]
    stack = [0]; leaves = 0; maxdepth = 0; last = 0
    while stack:
        if time.time() - t0 > tlim: status = 'STOPPED'; break
        nid = stack.pop(); node = nodes[nid]
        pre = {tuple(map(int, k.split(','))): v for k, v in node['pre'].items()}
        A = assumptions(pre); r_node = 0; split = False
        while True:
            S.conf_budget(BUD)
            r = S.solve_limited(assumptions=A)
            if r is False:
                node['closed'] = True; leaves += 1; break
            if r is None or r_node >= NR:
                split = True; break
            Ms = inner(S.get_model(), kper)
            if not Ms:
                status = 'FOUND'; json.dump(lists_of(S.get_model()), open(out + '.FOUND.json', 'w')); break
            if os.environ.get('INERT') == '2':
                pos = set(l for l in S.get_model() if l > 0)
                Pm = smallest_inert(pos, n - 1)
                if Pm is not None:
                    add(inert_clause(Pm)); matchings.append([list(t) for t in Pm])
                else:
                    for M in Ms:
                        add(blocked_clause(M)); matchings.append(M)
            elif INERT:
                pos = set(l for l in S.get_model() if l > 0); seenP = set()
                for M in Ms:
                    cl_ = sorted(closures(pos, M), key=len)
                    for Pm in cl_[:1]:          # a smallest closed sub-matching of M
                        if Pm not in seenP:
                            seenP.add(Pm); add(inert_clause(list(Pm))); matchings.append([list(t) for t in Pm])
            else:
                for M in Ms:
                    add(blocked_clause(M)); matchings.append(M)
            r_node += 1; rounds += 1
        if status == 'FOUND': break
        if split:
            cand = [k for k in pre if len(pre[k]) < n - 1]
            s, i = min(cand, key=lambda k: (len(pre[k]), k))
            node['split'] = f'{s},{i}'; node['children'] = []
            for x in R:
                if x in pre[(s, i)]: continue
                child = {kk: list(v) for kk, v in node['pre'].items()}
                child[f'{s},{i}'] = pre[(s, i)] + [x]
                cid = len(nodes); nodes.append({'id': cid, 'pre': child, 'children': None, 'split': None,
                                                 'depth': node.get('depth', 0) + 1})
                node['children'].append(cid); stack.append(cid)
                maxdepth = max(maxdepth, node.get('depth', 0) + 1)
        if time.time() - last > 60:
            last = time.time()
            print(f'  t={time.time()-t0:.0f}s nodes={len(nodes)} leaves={leaves} open={len(stack)} '
                  f'matchings={len(matchings)} depth={maxdepth}', flush=True)
    T = time.time() - t0
    print(f'n={n} {CLASS} {status} nodes={len(nodes)} leaves={leaves} depth={maxdepth} rounds={rounds} '
          f'matchings={len(matchings)} time={T:.1f}s', flush=True)
    json.dump({'n': n, 'class': CLASS, 'fix000': FIX, 'inert': INERT, 'status': status, 'time': T, 'budget': BUD, 'node_rounds': NR, 'k': kper,
               'nodes': nodes, 'matchings': matchings}, open(out + '.cert.json', 'w'))
