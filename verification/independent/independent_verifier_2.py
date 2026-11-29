# Separately written verifier for three-sided stable matching with cyclic preferences (complete lists).
#
# Written from the definition in E. Yu. Lerner, arXiv 2107.10102v3, Section 2, formula (1), without reading the
# other programs of this package: own file reader, own formulas, own refutation checker.
#
# Definition. n men, n women, n dogs; every man ranks all women, every woman all dogs, every dog all men (lists are
# best first). A matching is n disjoint triples (man, woman, dog). A triple (m, w, d) BLOCKS a matching if m ranks w
# strictly above his woman, w ranks d strictly above her dog, and d ranks m strictly above its man. A matching
# without blocking triple is (weakly) stable.
#
# Needs: Python 3, python-sat, numpy; numba is optional (the refutation checker is then plain Python, slower);
# z3-solver is optional (option --z3).
#
# Usage:
#   python independent_verifier_2.py selftest
#       formulas against plain enumeration on small instances; tests of the refutation checker
#   python independent_verifier_2.py instance FILE [FILE ...] [--z3] [--least]
#       for each complete instance: validity of the file; formula A under three solvers; the refutation of one
#       solver re-checked by the checker below; with --least also the least number of blocking triples over all
#       matchings (MaxSAT), the optimal matching being re-counted by the direct test
#   python independent_verifier_2.py structure TOPSFILE [--z3] [--minimal]
#       TOPSFILE gives only the top of each list (same format, shorter or empty lists). Claim tested: no instance
#       whose lists begin with these tops has a stable matching. With --minimal: each non-empty top shortened by
#       its last entry, one at a time; a completion and a stable matching are then looked for and re-tested directly
#   python independent_verifier_2.py chain FILE_LARGEST ... FILE_SMALLEST
#       each instance is the previous one with one man, one woman and one dog deleted, lists keeping their order
#   python independent_verifier_2.py refutation FORMULA.cnf PROOF.drat
#       the refutation checker below applied to any formula (DIMACS) and proof (DRAT text; deletion lines ignored)
#
# File format: lines "man i: ...", "woman i: ...", "dog i: ..." ; lines starting with # are comments.
import sys, itertools, random

import numpy as np
try:
    from numba import njit
except ImportError:                      # plain Python fallback
    def njit(*a, **k):
        return (lambda f: f) if not (a and callable(a[0])) else a[0]


# ------------------------------------------------------------------ reading and the definition
def parse(path):
    P = {'man': {}, 'woman': {}, 'dog': {}}
    for line in open(path, encoding='utf-8'):
        line = line.strip()
        if not line or line.startswith('#'):
            continue
        head, body = line.split(':')
        kind, idx = head.split()
        if kind not in P:
            raise ValueError("unknown kind of agent: " + kind)
        if int(idx) in P[kind]:
            raise ValueError("agent given twice: " + head)
        P[kind][int(idx)] = [int(v) for v in body.split()]
    return P


def validate(P, complete=True):
    """three sides of equal size n, agents 0..n-1, every list without repetition and inside 0..n-1;
    if complete: every list a permutation of 0..n-1. Returns n and the three tables of lists."""
    n = len(P['man'])
    out = []
    for kind in ('man', 'woman', 'dog'):
        if sorted(P[kind].keys()) != list(range(n)):
            raise ValueError("%s: the agents are not 0..%d" % (kind, n - 1))
        lists = [P[kind][i] for i in range(n)]
        for i, L in enumerate(lists):
            if len(set(L)) != len(L) or any(v < 0 or v >= n for v in L):
                raise ValueError("%s %d: repeated or out-of-range entry" % (kind, i))
            if complete and sorted(L) != list(range(n)):
                raise ValueError("%s %d: the list is not a permutation of 0..%d" % (kind, i, n - 1))
        out.append(lists)
    return n, out[0], out[1], out[2]


def ranks(lists):
    n = len(lists)
    R = [[0] * n for _ in range(n)]
    for i, L in enumerate(lists):
        for pos, v in enumerate(L):
            R[i][v] = pos                # smaller = better
    return R


def blocking_triples(n, M, W, D, s, t):
    """the definition: s[m] = woman of man m, t[w] = dog of woman w"""
    rM, rW, rD = ranks(M), ranks(W), ranks(D)
    man_of = [0] * n
    for m in range(n):
        man_of[t[s[m]]] = m
    return [(m, w, d) for m in range(n) for w in range(n) for d in range(n)
            if rM[m][w] < rM[m][s[m]] and rW[w][d] < rW[w][t[w]] and rD[d][m] < rD[d][man_of[d]]]


def enumerate_stable(n, M, W, D, forbid=()):
    """all stable matchings by plain enumeration of the (n!)^2 matchings; forbid: man-woman pairs not allowed"""
    res = set()
    for s in itertools.permutations(range(n)):
        if any((m, s[m]) in forbid for m in range(n)):
            continue
        for t in itertools.permutations(range(n)):
            if not blocking_triples(n, M, W, D, s, t):
                res.add((s, t))
    return res


# ------------------------------------------------------------------ formula A (complete instance)
# variables x[m][w], y[w][d], z[d][m] (three permutation matrices; z is forced to be the composition);
# one clause per triple (m, w, d): m has w or a woman he ranks above w, or w has d or a dog she ranks above d,
# or d has m or a man it ranks above m  (the negation of "three strict gains").
def matching_clauses(n):
    X = lambda m, w: 1 + m * n + w
    Y = lambda w, d: 1 + n * n + w * n + d
    Z = lambda d, m: 1 + 2 * n * n + d * n + m
    cl = []
    for V in (X, Y, Z):
        for i in range(n):
            cl.append([V(i, j) for j in range(n)])
            cl.append([V(j, i) for j in range(n)])
            for j in range(n):
                for k in range(j + 1, n):
                    cl.append([-V(i, j), -V(i, k)])
                    cl.append([-V(j, i), -V(k, i)])
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cl.append([-X(m, w), -Y(w, d), Z(d, m)])
    return cl, X, Y, Z


def formula_A(n, M, W, D):
    cl, X, Y, Z = matching_clauses(n)
    hard = len(cl)
    for m in range(n):
        for w in range(n):
            for d in range(n):
                cl.append([X(m, w2) for w2 in M[m][:M[m].index(w) + 1]] +
                          [Y(w, d2) for d2 in W[w][:W[w].index(d) + 1]] +
                          [Z(d, m2) for m2 in D[d][:D[d].index(m) + 1]])
    return cl, 3 * n * n, hard


# ------------------------------------------------------------------ formula S (system of tops)
# A gain is DEFINITE if the agent offered is on the top of the list and the present partner is lower on the top or
# not on it. A matching is stable for SOME completion of the tops if and only if no triple consists of three
# definite gains: such a triple blocks under every completion; conversely complete each list by putting the
# partner first among the agents that are not on the top, then every strict gain is a definite gain.
# Hence "no completion has a stable matching" is the unsatisfiability of: matching constraints + one clause for
# each triple (m, w, d) with w on top(m), d on top(w), m on top(d), of the same shape as in formula A.
def formula_S(n, TM, TW, TD):
    cl, X, Y, Z = matching_clauses(n)
    nt = 0
    for m in range(n):
        for w in TM[m]:
            for d in TW[w]:
                if m in TD[d]:
                    cl.append([X(m, w2) for w2 in TM[m][:TM[m].index(w) + 1]] +
                              [Y(w, d2) for d2 in TW[w][:TW[w].index(d) + 1]] +
                              [Z(d, m2) for m2 in TD[d][:TD[d].index(m) + 1]])
                    nt += 1
    return cl, 3 * n * n, nt


def decode(n, model):
    pos = set(v for v in model if v > 0)
    s = tuple(next(w for w in range(n) if 1 + m * n + w in pos) for m in range(n))
    t = tuple(next(d for d in range(n) if 1 + n * n + w * n + d in pos) for w in range(n))
    return s, t


def completion_with_partner_first(n, tops, partner):
    out = []
    for i in range(n):
        rest = [v for v in range(n) if v not in tops[i]]
        if partner[i] in rest:
            rest.remove(partner[i]); rest = [partner[i]] + rest
        out.append(list(tops[i]) + rest)
    return out


def witness_blocking(n, TM, TW, TD, s, t):
    """builds the completion of the proof above for the matching (s, t) and returns its blocking triples"""
    man_of = [0] * n
    for m in range(n):
        man_of[t[s[m]]] = m
    M = completion_with_partner_first(n, TM, s)
    W = completion_with_partner_first(n, TW, t)
    D = completion_with_partner_first(n, TD, man_of)
    for L in (M, W, D):
        assert all(sorted(l) == list(range(n)) for l in L)
    return blocking_triples(n, M, W, D, s, t)


def enumerate_structure(n, TM, TW, TD, forbid=()):
    """matchings stable for at least one completion: plain enumeration of ALL completions and ALL matchings"""
    def comps(tops):
        per = []
        for i in range(n):
            rest = [v for v in range(n) if v not in tops[i]]
            per.append([list(tops[i]) + list(p) for p in itertools.permutations(rest)])
        return list(itertools.product(*per))
    res = set()
    cW, cD = comps(TW), comps(TD)
    for M in comps(TM):
        for W in cW:
            for D in cD:
                for s in itertools.permutations(range(n)):
                    if any((m, s[m]) in forbid for m in range(n)):
                        continue
                    for t in itertools.permutations(range(n)):
                        if (s, t) not in res and not blocking_triples(n, M, W, D, s, t):
                            res.add((s, t))
    return res


# ------------------------------------------------------------------ solvers
def solve(cl, name):
    from pysat.solvers import Solver
    with Solver(name=name, bootstrap_with=cl) as S:
        ok = S.solve()
        return ok, (S.get_model() if ok else None)


def refutation(cl):
    from pysat.solvers import Solver
    with Solver(name='glucose4', bootstrap_with=cl, with_proof=True) as S:
        if S.solve():
            return None
        return [[int(x) for x in p.split()][:-1] for p in S.get_proof() if not p.startswith('d')]


def all_models(n, cl, forbid=()):
    from pysat.solvers import Solver
    res = set()
    with Solver(name='glucose4', bootstrap_with=cl) as S:
        for (m, w) in forbid:
            S.add_clause([-(1 + m * n + w)])
        while S.solve():
            s, t = decode(n, S.get_model())
            assert (s, t) not in res
            res.add((s, t))
            S.add_clause([-(1 + m * n + s[m]) for m in range(n)] + [-(1 + n * n + w * n + t[w]) for w in range(n)])
    return res


def z3_unsat(cl, nv):
    import z3
    xs = [None] + [z3.Bool("v%d" % i) for i in range(1, nv + 1)]
    S = z3.Solver()
    for c in cl:
        S.add(z3.Or([xs[l] if l > 0 else z3.Not(xs[-l]) for l in c]))
    r = S.check()
    assert r in (z3.sat, z3.unsat)
    return r == z3.unsat


# ------------------------------------------------------------------ refutation checker (reverse unit propagation)
# Every lemma of the proof must give a conflict by unit propagation when its literals are assumed false, given the
# formula and the earlier lemmas; the proof must end in a conflict without assumptions. Deletion lines are ignored
# (every clause kept is implied by the formula, so this is sound). Two watched literals per clause.
@njit(cache=True)
def _val(val, l):
    v = val[abs(l)]
    return v if l > 0 else -v


@njit(cache=True)
def _propagate(lits, start, head, nxt, val, trail, qhead, tsize):
    while qhead < tsize:
        p = trail[qhead]; qhead += 1
        fl = -p
        idx = 2 * fl if fl > 0 else -2 * fl + 1
        prev = -1
        cur = head[idx]
        while cur >= 0:
            c = cur // 2; k = cur % 2
            s = start[c]
            nx = nxt[cur]
            other = lits[s + 1 - k]
            if _val(val, other) == 1:
                prev = cur; cur = nx
                continue
            found = False
            for j in range(s + 2, start[c + 1]):
                if _val(val, lits[j]) != -1:
                    nl = lits[j]
                    lits[j] = lits[s + k]; lits[s + k] = nl
                    if prev < 0:
                        head[idx] = nx
                    else:
                        nxt[prev] = nx
                    ni = 2 * nl if nl > 0 else -2 * nl + 1
                    nxt[cur] = head[ni]; head[ni] = cur
                    found = True
                    break
            if found:
                cur = nx
                continue
            if _val(val, other) == -1:
                return True, tsize, qhead
            val[abs(other)] = 1 if other > 0 else -1
            trail[tsize] = other; tsize += 1
            prev = cur; cur = nx
    return False, tsize, qhead


@njit(cache=True)
def _attach(c, lits, start, head, nxt, val, trail, tsize):
    s = start[c]; e = start[c + 1]
    nf = 0
    for j in range(s, e):
        if _val(val, lits[j]) != -1:
            t = lits[s + nf]; lits[s + nf] = lits[j]; lits[j] = t
            nf += 1
            if nf == 2:
                break
    if nf == 0:
        return 2, tsize
    if nf == 1:
        l = lits[s]
        if _val(val, l) == 0:
            val[abs(l)] = 1 if l > 0 else -1
            trail[tsize] = l; tsize += 1
        return 1, tsize
    for k in range(2):
        l = lits[s + k]
        i = 2 * l if l > 0 else -2 * l + 1
        nxt[2 * c + k] = head[i]; head[i] = 2 * c + k
    return 0, tsize


@njit(cache=True)
def _check(nv, start, lits, n_orig):
    ncl = len(start) - 1
    head = -np.ones(2 * nv + 4, dtype=np.int64)
    nxt = -np.ones(2 * ncl + 2, dtype=np.int64)
    val = np.zeros(nv + 2, dtype=np.int8)
    trail = np.zeros(nv + 2, dtype=np.int64)
    tsize = 0; qhead = 0
    for c in range(ncl):
        s = start[c]; e = start[c + 1]
        if c >= n_orig:
            sat = False
            for j in range(s, e):
                if _val(val, lits[j]) == 1:
                    sat = True
            if not sat:
                t0 = tsize; q0 = qhead
                for j in range(s, e):
                    l = lits[j]
                    if _val(val, l) == 0:
                        val[abs(l)] = -1 if l > 0 else 1
                        trail[tsize] = -l; tsize += 1
                conf, tsize, q2 = _propagate(lits, start, head, nxt, val, trail, qhead, tsize)
                for j in range(t0, tsize):
                    val[abs(trail[j])] = 0
                tsize = t0; qhead = q0
                if not conf:
                    return -(c - n_orig) - 1
        st, tsize = _attach(c, lits, start, head, nxt, val, trail, tsize)
        if st == 2:
            return 1
        conf, tsize, qhead = _propagate(lits, start, head, nxt, val, trail, qhead, tsize)
        if conf:
            return 1
    return 0


def check_refutation(nv, clauses, lemmas):
    """True if the lemmas are a valid refutation of the clauses"""
    allc = [list(c) for c in clauses] + [list(c) for c in lemmas]
    start = np.zeros(len(allc) + 1, dtype=np.int64)
    for i, c in enumerate(allc):
        start[i + 1] = start[i] + len(c)
    lits = np.zeros(max(1, int(start[-1])), dtype=np.int64)
    k = 0
    for c in allc:
        for l in c:
            lits[k] = l; k += 1
    return _check(nv, start, lits, len(clauses)) == 1


def read_dimacs(path):
    nv = 0; cls = []
    for line in open(path):
        if line[:1] in 'pc':
            if line[:1] == 'p':
                nv = int(line.split()[2])
            continue
        v = [int(x) for x in line.split()]
        if v:
            cls.append(v[:-1])
    return nv, cls


def read_proof(path):
    return [[int(x) for x in line.split()][:-1] for line in open(path) if line.strip() and not line.startswith('d')]


# ------------------------------------------------------------------ self-test
def rand_instance(n, rng):
    f = lambda: [rng.sample(range(n), n) for _ in range(n)]
    return f(), f(), f()


def selftest(seed=1):
    rng = random.Random(seed)
    # (1) formula A against plain enumeration: the whole set of models, with and without forbidden pairs
    cnt = empty = tot = 0
    insts = []
    for combo in itertools.product(list(itertools.permutations(range(2))), repeat=6):
        c = [list(p) for p in combo]
        insts.append((2, c[0:2], c[2:4], c[4:6]))
    insts += [(3,) + rand_instance(3, rng) for _ in range(300)] + [(4,) + rand_instance(4, rng) for _ in range(40)]
    for n, M, W, D in insts:
        for forbid in ((), set(rng.sample([(m, w) for m in range(n) for w in range(n)], rng.randint(1, n * n - n)))):
            b = enumerate_stable(n, M, W, D, forbid)
            a = all_models(n, formula_A(n, M, W, D)[0], forbid)
            assert a == b, "formula A differs from plain enumeration"
            cnt += 1; empty += (len(b) == 0); tot += len(b)
    print("selftest 1: formula A, %d cases of sizes 2 to 4 (half with forbidden pairs): the set of models equals the set of "
          "stable matchings found by plain enumeration in every case; %d cases with none; %d matchings in all" % (cnt, empty, tot))
    # (2) formula S against plain enumeration of all completions and all matchings, size 3
    cnt = empty = tot = 0
    n = 3
    while cnt < 100:
        lens = [rng.choice((0, 1, 1, 3)) for _ in range(9)]
        ncomp = 1
        for L in lens:
            ncomp *= (6 if L == 0 else 2 if L == 1 else 1)
        if ncomp > 300:
            continue
        tops = [rng.sample(range(n), n)[:L] for L in lens]
        TM, TW, TD = tops[:3], tops[3:6], tops[6:]
        forbid = set(rng.sample([(m, w) for m in range(n) for w in range(n)], rng.randint(2, 6))) if cnt % 2 else ()
        b = enumerate_structure(n, TM, TW, TD, forbid)
        a = all_models(n, formula_S(n, TM, TW, TD)[0], forbid)
        assert a == b, "formula S differs from plain enumeration over all completions"
        for (s, t) in list(b)[:5]:
            assert witness_blocking(n, TM, TW, TD, s, t) == []
        cnt += 1; empty += (len(b) == 0); tot += len(b)
    print("selftest 2: formula S, %d systems of tops of size 3 (half with forbidden pairs): the set of models equals the set of "
          "matchings stable for at least one completion (plain enumeration of all completions) in every case; %d cases with none; "
          "%d matchings in all" % (cnt, empty, tot))
    # (3) the refutation checker: accepts real refutations, rejects truncated ones and proofs against weakened formulas
    def php(h):
        v = lambda p, k: 1 + p * h + k
        cl = [[v(p, k) for k in range(h)] for p in range(h + 1)]
        cl += [[-v(p, k), -v(q, k)] for k in range(h) for p in range(h + 1) for q in range(p + 1, h + 1)]
        return cl, (h + 1) * h
    cases = [php(6), php(7)]
    for _ in range(6):
        nv = 100
        cases.append(([[rng.choice((-1, 1)) * v for v in rng.sample(range(1, nv + 1), 3)] for _ in range(520)], nv))
    good = bad = 0
    for cl, nv in cases:
        lem = refutation(cl)
        if lem is None:
            continue
        good += check_refutation(nv, cl, lem)
        bad += (not check_refutation(nv, cl, lem[1::2][-3:]))
        weak = [c for i, c in enumerate(cl) if i % 3]
        if solve(weak, 'glucose4')[0]:
            bad += (not check_refutation(nv, weak, lem))
    print("selftest 3: refutation checker: %d real refutations accepted; %d corrupted inputs rejected "
          "(truncated proofs, and proofs used against a satisfiable formula)" % (good, bad))


# ------------------------------------------------------------------ commands
def cmd_instance(files, use_z3, least):
    for path in files:
        n, M, W, D = validate(parse(path), complete=True)
        cl, nv, hard = formula_A(n, M, W, D)
        out = ["%s: valid complete instance of size %d; formula A with %d variables, %d clauses" % (path, n, nv, len(cl))]
        sat = False
        for sv in ('cadical153', 'glucose4', 'minisat22'):
            ok, model = solve(cl, sv)
            if ok:
                s, t = decode(n, model)
                out.append("%s: STABLE MATCHING, blocking triples by the direct test: %d" % (sv, len(blocking_triples(n, M, W, D, s, t))))
                sat = True
            else:
                out.append("%s: unsatisfiable" % sv)
        if not sat:
            lem = refutation(cl)
            out.append("refutation of %d lemmas: %s" % (len(lem), "ACCEPTED by the checker" if check_refutation(nv, cl, lem) else "NOT ACCEPTED"))
            if use_z3:
                out.append("z3: %s" % ("unsatisfiable" if z3_unsat(cl, nv) else "SATISFIABLE"))
            if least:
                from pysat.formula import WCNF
                from pysat.examples.rc2 import RC2
                w = WCNF()
                for c in cl[:hard]:
                    w.append(c)
                for c in cl[hard:]:
                    w.append(c, weight=1)
                with RC2(w) as rc:
                    model = rc.compute(); cost = rc.cost
                s, t = decode(n, model)
                bt = blocking_triples(n, M, W, D, s, t)
                out.append("least number of blocking triples over all matchings: %d (the matching found has %d by the direct test: "
                           "women of the men %s, dogs of the women %s)" % (cost, len(bt), list(s), list(t)))
        print("; ".join(out), flush=True)


def cmd_structure(path, use_z3, minimal):
    n, TM, TW, TD = validate(parse(path), complete=False)
    cl, nv, nt = formula_S(n, TM, TW, TD)
    ne = sum(len(x) for T in (TM, TW, TD) for x in T)
    out = ["%s: size %d, %d prescribed entries of %d; formula S with %d variables, %d clauses, of which %d for triples"
           % (path, n, ne, 3 * n * n, nv, len(cl), nt)]
    sat = False
    for sv in ('cadical153', 'glucose4', 'minisat22'):
        ok, model = solve(cl, sv)
        if ok:
            s, t = decode(n, model)
            out.append("%s: A COMPLETION HAS A STABLE MATCHING (blocking triples in the completion built: %d)"
                       % (sv, len(witness_blocking(n, TM, TW, TD, s, t))))
            sat = True
        else:
            out.append("%s: unsatisfiable (no completion has a stable matching)" % sv)
    if not sat:
        lem = refutation(cl)
        out.append("refutation of %d lemmas: %s" % (len(lem), "ACCEPTED by the checker" if check_refutation(nv, cl, lem) else "NOT ACCEPTED"))
        if use_z3:
            out.append("z3: %s" % ("unsatisfiable" if z3_unsat(cl, nv) else "SATISFIABLE"))
    print("; ".join(out), flush=True)
    if minimal:
        tried = found = 0
        for side in range(3):
            for i in range(n):
                tt = [[list(x) for x in T] for T in (TM, TW, TD)]
                if not tt[side][i]:
                    continue
                tried += 1
                tt[side][i] = tt[side][i][:-1]
                ok, model = solve(formula_S(n, *tt)[0], 'cadical153')
                if ok:
                    s, t = decode(n, model)
                    assert witness_blocking(n, tt[0], tt[1], tt[2], s, t) == []
                    found += 1
        print("  one top shortened by its last entry: %d non-empty tops; in %d of them a completion with a stable matching exists "
              "(each completion and matching re-tested by the direct test)" % (tried, found), flush=True)


def cmd_chain(files):
    insts = [validate(parse(f), complete=True) for f in files]
    for (k, M, W, D), (k1, M1, W1, D1), f, f1 in zip(insts, insts[1:], files, files[1:]):
        def side(L, drop_agent, drop_entry):
            return [[v - (v > drop_entry) for v in L[i] if v != drop_entry] for i in range(k) if i != drop_agent]
        hits = [(a, b, c) for a in range(k) for b in range(k) for c in range(k)
                if k1 == k - 1 and side(M, a, b) == M1 and side(W, b, c) == W1 and side(D, c, a) == D1]
        print("%s (size %d) -> %s (size %d): %s" % (f, k, f1, k1, ("deleting (man, woman, dog) = %s gives exactly the smaller instance"
              % " or ".join(map(str, hits))) if hits else "NOT obtained by deleting one agent of each side"), flush=True)


if __name__ == '__main__':
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    opts = set(a for a in sys.argv[1:] if a.startswith('--'))
    if not args:
        print(__doc__ or "see the comments at the top of this file")
    elif args[0] == 'selftest':
        selftest()
    elif args[0] == 'instance':
        cmd_instance(args[1:], '--z3' in opts, '--least' in opts)
    elif args[0] == 'structure':
        cmd_structure(args[1], '--z3' in opts, '--minimal' in opts)
    elif args[0] == 'chain':
        cmd_chain(args[1:])
    elif args[0] == 'refutation':
        nv, cls = read_dimacs(args[1])
        lem = read_proof(args[2])
        print("%s (%d variables, %d clauses), %s (%d lemmas): %s" % (args[1], nv, len(cls), args[2], len(lem),
              "ACCEPTED by the checker" if check_refutation(nv, cls, lem) else "NOT ACCEPTED"))
    else:
        raise SystemExit("unknown command; see the comments at the top of this file")
