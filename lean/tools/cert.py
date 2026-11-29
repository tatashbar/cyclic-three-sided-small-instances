"""Certificate generator for the Lean proof (size-14 instance of 3DSM-CYC).  Nothing here is trusted by Lean:
the Lean kernel re-checks every unit propagation step of the certificate.

Literal codes as in the Lean files: variable v (0-based), positive literal 2v, negative literal 2v+1.
Variables: x(m,w) = 14m+w, y(w,d) = 196+14w+d, z(d,m) = 392+14d+m  (z(d,m): the dog of m's woman is d).

The formula is the one of the prescribed tops (structure file): stability clauses only for the triples
(m, w, d) with w on the top of m, d on the top of w, m on the top of d.

usage: python cert.py stats <structure file> [solver ...]        sizes of the trimmed certificates
       python cert.py emit <structure file> <formula file from Lean> <out.lean> solver[:seed] ...
"""
import sys, os, time, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

N = 14


def load_instance(path):
    """The prescribed tops, as lists of indices (reader: make_tops.parse_structure)."""
    from make_tops import parse_structure
    T = parse_structure(path)
    return T["man"], T["woman"], T["dog"]


def upto(lst, b):
    out = []
    for a in lst:
        out.append(a)
        if a == b:
            break
    return out


def formula(men, women, dogs):
    """Mirror of Cyc3.formula (same clauses, same order, same literal order)."""
    R = range(N)
    xv = lambda m, w: 14 * m + w
    yv = lambda w, d: 196 + 14 * w + d
    zv = lambda d, m: 392 + 14 * d + m
    F = []

    def exactly_one(V):
        F.extend([[2 * V(a, b) for b in R] for a in R])
        F.extend([[2 * V(a, b) for a in R] for b in R])
        F.extend([[2 * V(a, b) + 1, 2 * V(a, c) + 1] for a in R for b in R for c in R if b < c])
        F.extend([[2 * V(a, b) + 1, 2 * V(c, b) + 1] for b in R for a in R for c in R if a < c])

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


def solve(F, name, seed=None):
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
    P = Prop(2 * 3 * N * N)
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
            out.append((P.cl[i] if False else lemmas[i - nf], [ren.get(h, h) for h in hints[i]]))
    return out


def check(F, cert):
    """Plain re-check of a certificate, written as the Lean checker works (bit masks)."""
    # returns, for every lemma, the hints with the literal that is left: [(clause number, literal), ...]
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


if __name__ == "__main__":
    if sys.argv[1] == "stats":
        men, women, dogs = load_instance(sys.argv[2])
        F = formula(men, women, dogs)
        print(len(F), "clauses", flush=True)
        for spec in sys.argv[3:]:
            name, _, seed = spec.partition(":")
            t0 = time.time()
            lem = solve(F, name, int(seed) if seed else None)
            t1 = time.time()
            cert = certificate(F, lem)
            check(F, cert)
            print("%-14s %6d lemmas from the solver (%.0f s) | kept %5d | hints %7d | longest hint list %5d | "
                  "literals in kept lemmas %6d | %.0f s" % (spec, len(lem), t1 - t0, len(cert),
                  sum(len(h) for _, h in cert), max(len(h) for _, h in cert), sum(len(c) for c, _ in cert),
                  time.time() - t1), flush=True)
    elif sys.argv[1] == "emit":
        # python cert.py emit <instance> <formula_from_lean.txt> <out.lean> solver[:seed] ...   (smallest is kept)
        men, women, dogs = load_instance(sys.argv[2])
        F = [[int(t) for t in line.split()] for line in open(sys.argv[3]) if line.strip()]
        assert F == formula(men, women, dogs), "the formula computed by Lean differs from the Python mirror"
        print(len(F), "clauses, identical to the formula computed by Lean", flush=True)
        best = None
        for spec in sys.argv[5:]:
            name, _, seed = spec.partition(":")
            cert = certificate(F, solve(F, name, int(seed) if seed else None))
            ann = check(F, cert)
            cert = [(c, row) for (c, _), row in zip(cert, ann)]
            size = sum(len(h) for _, h in cert)
            print("%-14s kept %5d lemmas | hints %7d" % (spec, len(cert), size), flush=True)
            if best is None or size < best[0]:
                best = (size, spec, cert)
        size, spec, cert = best
        assert len(F) + len(cert) <= 16384
        rows = []
        for c, hs in cert:
            C = sum(1 << l for l in set(c))
            assert all(h < 16384 and l < 2048 for h, l in hs)
            H = sum((h + (l << 14)) << (25 * i) for i, (h, l) in enumerate(hs))
            rows.append("  (%d, %d, %d)" % (C, len(hs), H))
        head = ("/-\nThe certificate: %d lemmas, %d hints in total.  Each entry is (C, n, H): the lemma clause as a bit mask over\n"
                "literal codes, the number of hints, and the hints packed 25 bits each, first hint lowest (14 bits: number\n"
                "of a clause; 11 bits: the literal of that clause that is left, 0 for the last hint).\n"
                "Written by tools/cert.py from a refutation found by the SAT solver %s; clause numbers: the formula\n"
                "0..%d in the order of Cyc3.formula, then the lemmas in order.  This file is DATA: nothing about it is\n"
                "assumed, the Lean kernel re-does every step (Cyc3.cert_ok).\n-/\nnamespace Cyc3\n\n"
                "def cert : List (Nat × Nat × Nat) := [\n" % (len(cert), size, spec.split(":")[0], len(F) - 1))
        open(sys.argv[4], "w", encoding="utf-8", newline="\n").write(head + ",\n".join(rows) + "]\n\nend Cyc3\n")
        print("written", sys.argv[4], "from", spec, ":", len(cert), "lemmas,", size, "hints")
