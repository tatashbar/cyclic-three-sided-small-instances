"""Functions for the Lean proof kit (three-sided cyclic stable matching, one instance of size n).
Nothing here is trusted by Lean: the Lean kernel re-checks every unit propagation step of the certificate, and
Lean itself proves that the tops are beginnings of the lists.

Literal codes as in the Lean files: variable v (0-based), positive literal 2v, negative literal 2v+1.
Variables: x(m,w) = n*m+w, y(w,d) = n^2+n*w+d, z(d,m) = 2n^2+n*d+m  (z(d,m): the dog of m's woman is d).
"""
import random

SIDES = (("man", "men"), ("woman", "women"), ("dog", "dogs"))


def upto(lst, b):
    out = []
    for a in lst:
        out.append(a)
        if a == b:
            break
    return out


def formula(n, T, block_only=False):
    """Mirror of <NS>.formula for the tops T = {"man": [...], "woman": [...], "dog": [...]}
    (same clauses, same order, same literal order)."""
    men, women, dogs = T["man"], T["woman"], T["dog"]
    R = range(n)
    xv = lambda m, w: n * m + w
    yv = lambda w, d: n * n + n * w + d
    zv = lambda d, m: 2 * n * n + n * d + m
    F = []

    def exactly_one(V):
        F.extend([[2 * V(a, b) for b in R] for a in R])
        F.extend([[2 * V(a, b) for a in R] for b in R])
        F.extend([[2 * V(a, b) + 1, 2 * V(a, c) + 1] for a in R for b in R for c in R if b < c])
        F.extend([[2 * V(a, b) + 1, 2 * V(c, b) + 1] for b in R for a in R for c in R if a < c])

    if not block_only:
        exactly_one(xv)
        exactly_one(yv)
        exactly_one(lambda m, d: zv(d, m))
        F.extend([[2 * xv(m, w) + 1, 2 * yv(w, d) + 1, 2 * zv(d, m)] for m in R for w in R for d in R])
    F.extend([[2 * xv(m, v) for v in upto(men[m], w)] + [2 * yv(w, v) for v in upto(women[w], d)]
              + [2 * zv(d, v) for v in upto(dogs[d], m)] for m in R for w in men[m] for d in women[w]
              if m in dogs[d]])
    return F


def to_dimacs(l):
    return -(l // 2 + 1) if l % 2 else l // 2 + 1


def from_dimacs(x):
    return 2 * (x - 1) if x > 0 else 2 * (-x - 1) + 1


def satisfiable(F, name="glucose4"):
    from pysat.solvers import Solver
    with Solver(name=name, bootstrap_with=[[to_dimacs(l) for l in c] for c in F]) as s:
        return s.solve()


def trim_tops(n, L, log=print):
    """Greedy: for one list after the other (men, women, dogs; agents in order) the shortest beginning for which
    the formula of the tops is still unsatisfiable, the other tops as they are at that moment (binary search:
    a shorter top gives fewer definite gains, hence a weaker formula).  Each step is a SAT solver call; the
    result is not trusted (the Lean kernel checks a refutation of the final formula) and not claimed minimal."""
    T = {k: [list(l) for l in L[k]] for k in L}
    base = formula(n, {"man": [[]] * n, "woman": [[]] * n, "dog": [[]] * n})
    assert not satisfiable(base + formula(n, T, True)), "the instance has a weakly stable matching?"
    calls = 0
    for side, _ in SIDES:
        for i in range(n):
            full = L[side][i]
            lo, hi = 0, len(T[side][i])          # invariant: length hi is unsatisfiable
            while lo < hi:
                mid = (lo + hi) // 2
                T[side][i] = full[:mid]
                calls += 1
                if satisfiable(base + formula(n, T, True)):
                    lo = mid + 1
                else:
                    hi = mid
            T[side][i] = full[:hi]
        log("tops after the %s lists: %d entries (%d solver calls so far)"
            % (side, sum(len(l) for k in T for l in T[k]), calls))
    assert not satisfiable(base + formula(n, T, True))
    return T


def solve(F, name, seed=None):
    """A refutation (list of lemmas, DRUP order) from a solver of python-sat."""
    from pysat.solvers import Solver
    cl = [[to_dimacs(l) for l in c] for c in F]
    if seed is not None:
        rnd = random.Random(seed)
        order = list(range(len(cl)))
        rnd.shuffle(order)
        cl = [cl[i] for i in order]
    with Solver(name=name, bootstrap_with=cl, with_proof=True) as s:
        assert s.solve() is False, "satisfiable?"
        proof = s.get_proof()
    lemmas = []
    for line in proof:
        line = line.strip()
        if not line or line.startswith("d"):
            continue
        nums = [int(t) for t in line.split()]
        assert nums[-1] == 0
        lemmas.append([from_dimacs(x) for x in nums[:-1]])
    return lemmas


class Prop:
    """Unit propagation with two watched literals and reasons; assignment reset for every lemma."""

    def __init__(self, nlit):
        self.cl = []
        self.watch = [[] for _ in range(nlit)]
        self.units = []
        self.empty = None
        self.val = [0] * nlit          # val[l] = 1: literal l true (then val[l^1] = -1)

    def add(self, c):
        i = len(self.cl)
        c = list(dict.fromkeys(c))
        self.cl.append(c)
        if len(c) == 0:
            self.empty = i
        elif len(c) == 1:
            self.units.append(i)
        else:
            self.watch[c[0]].append(i)
            self.watch[c[1]].append(i)
        return i

    def rup(self, lemma):
        """Returns the list of hints (clause ids, in the order in which they become unit; the last one is
        falsified), or None when unit propagation gives no conflict."""
        val, cl, watch = self.val, self.cl, self.watch
        trail, reason = [], {}

        def setlit(l, why):
            val[l] = 1
            val[l ^ 1] = -1
            trail.append(l)
            reason[l] = why

        confl = None
        try:
            for l in lemma:
                if val[l] == 1:
                    return []          # tautology: never produced by the solvers used here
                if val[l] == 0:
                    setlit(l ^ 1, -1)
            for i in self.units:
                l = cl[i][0]
                if val[l] == -1:
                    confl = i
                    break
                if val[l] == 0:
                    setlit(l, i)
            q = 0
            while confl is None and q < len(trail):
                f = trail[q] ^ 1       # literal that became false
                q += 1
                ws = watch[f]
                j = 0
                keep = []
                while j < len(ws):
                    i = ws[j]
                    j += 1
                    c = cl[i]
                    if c[0] == f:
                        c[0], c[1] = c[1], c[0]
                    if val[c[0]] == 1:
                        keep.append(i)
                        continue
                    for k in range(2, len(c)):
                        if val[c[k]] != -1:
                            c[1], c[k] = c[k], c[1]
                            watch[c[1]].append(i)
                            break
                    else:
                        keep.append(i)
                        if val[c[0]] == -1:
                            confl = i
                            keep.extend(ws[j:])
                            break
                        setlit(c[0], i)
                watch[f] = keep
            if confl is None:
                return None
            need = set()
            hints = [confl]
            for l in cl[confl]:
                need.add(l ^ 1)
            for l in reversed(trail):
                if l in need and reason[l] >= 0:
                    hints.append(reason[l])
                    for k in cl[reason[l]]:
                        if k != l:
                            need.add(k ^ 1)
            hints.reverse()
            return hints
        finally:
            for l in trail:
                val[l] = 0
                val[l ^ 1] = 0


def certificate(F, lemmas):
    """Forward check with hints, then keep only the lemmas the empty clause depends on.
    Returns a list of (clause, hints) with ids renumbered: formula 0..len(F)-1, kept lemmas after that."""
    P = Prop(2 * (max(max(c) for c in F if c) // 2 + 1))
    for c in F:
        P.add(c)
    nf = len(F)
    hints = {}
    last = None
    for c in lemmas:
        h = P.rup(c)
        assert h is not None, "lemma not implied by unit propagation"
        i = P.add(c)
        hints[i] = h
        if not c:
            last = i
            break
    assert last is not None, "no empty clause"
    need = {last}
    for i in range(last, nf - 1, -1):
        if i in need:
            need.update(h for h in hints[i] if h >= nf)
    ren = {}
    out = []
    for i in range(nf, last + 1):
        if i in need:
            ren[i] = nf + len(out)
            out.append((lemmas[i - nf], [ren.get(h, h) for h in hints[i]]))
    return out


def check(F, cert):
    """Plain re-check of a certificate, written as the Lean checker works (bit masks).
    Returns, for every lemma, the hints with the literal that is left: [(clause number, literal), ...]."""
    db = [sum(1 << l for l in set(c)) for c in F]
    out = []
    for c, hs in cert:
        C = sum(1 << l for l in set(c))
        Fm = C
        ok = False
        row = []
        for h in hs:
            D = db[h]
            r = D ^ (D & Fm)
            if r == 0:
                ok = True
                row.append((h, 0))
                break
            l = r.bit_length() - 1
            assert r == 1 << l, "hint is not unit"
            row.append((h, l))
            Fm |= 1 << (l ^ 1)
        assert ok
        db.append(C)
        out.append(row)
    assert db[-1] == 0
    return out


def best_certificate(F, specs, log=print):
    """specs: solver[:seed] ...; the certificate with the fewest hints is kept."""
    best = None
    for spec in specs:
        name, _, seed = spec.partition(":")
        cert = certificate(F, solve(F, name, int(seed) if seed else None))
        ann = check(F, cert)
        cert = [(c, row) for (c, _), row in zip(cert, ann)]
        size = sum(len(h) for _, h in cert)
        log("%-14s kept %5d lemmas | hints %7d | longest hint list %5d"
            % (spec, len(cert), size, max(len(h) for _, h in cert)))
        if best is None or size < best[0]:
            best = (size, spec, cert)
    return best


def certificate_lean(ns, F, size, spec, cert):
    """Text of <NS>/Certificate.lean."""
    assert len(F) + len(cert) <= 16384, "more than 2^14 clauses: the checker's clause numbers have 14 bits"
    rows = []
    for c, hs in cert:
        C = sum(1 << l for l in set(c))
        assert all(h < 16384 and l < 2048 for h, l in hs)
        H = sum((h + (l << 14)) << (25 * i) for i, (h, l) in enumerate(hs))
        rows.append("  (%d, %d, %d)" % (C, len(hs), H))
    head = ("/-\nThe certificate: %d lemmas, %d hints in total.  Each entry is (C, n, H): the lemma clause as a bit mask over\n"
            "literal codes, the number of hints, and the hints packed 25 bits each, first hint lowest (14 bits: number\n"
            "of a clause; 11 bits: the literal of that clause that is left, 0 for the last hint).\n"
            "Written by the kit (cyc3kit.py) from a refutation found by the SAT solver %s; clause numbers: the formula\n"
            "0..%d in the order of %s.formula, then the lemmas in order.  This file is DATA: nothing about it is\n"
            "assumed, the Lean kernel re-does every step (%s.cert_ok).\n-/\nnamespace %s\n\n"
            "def cert : List (Nat × Nat × Nat) := [\n" % (len(cert), size, spec.split(":")[0], len(F) - 1, ns, ns, ns))
    return head + ",\n".join(rows) + "]\n\nend %s\n" % ns
