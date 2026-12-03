"""Second reading: does the formula written by ../check_sym_sat.py say what is claimed?

The formula is taken exactly as that script writes it (option cnf=FILE; the same file that was given to CaDiCaL
and to Lean's checker). Its first 648 variables are the positions: variable 1 + ((s*6+i)*6+x)*6+k means "agent
i of side s has agent x at place k". Everything else here is my own code.

Test 1 (class part; formula written with all matchings dropped). For concrete instances L, given as
   assumptions on all position variables, the formula must be satisfiable exactly when L is in the class:
   symmetric and in the normal form of S4 (C2, C3), resp. with three equal lists per index and first choices t (R).
   Tried on: random class instances brought to normal form by my own implementation of the renamings of S4
   (this also tests that S4's normal form can always be reached); random symmetric instances not in normal
   form; random instances; class instances with one swap in one list.
Test 2 (matching part; formula written with the first j matchings). For random class instances L the formula
   under the assumptions for L must be satisfiable exactly when L blocks every one of these j matchings
   (tested from the definition).
Usage: python formula_test.py CLASS <matchings.json> [tops=JSON]
"""
import sys, os, json, random, itertools, subprocess
from pysat.formula import CNF
from pysat.solvers import Solver

n = 6
HERE = os.path.dirname(os.path.abspath(__file__))
UP = os.path.dirname(HERE)
CL = sys.argv[1]; MATCH = os.path.abspath(sys.argv[2]); TOPS = None
for a in sys.argv[3:]:
    if a.startswith("tops="): TOPS = json.loads(a[5:])
REC = json.load(open(MATCH))
rng = random.Random(20261203)
P = lambda s, i, x, k: 1 + ((s * 6 + i) * 6 + x) * 6 + k


def their_cnf(keep):
    """the formula of check_sym_sat.py with the first `keep` matchings"""
    out = os.path.join(HERE, "tmp_%s_%d.cnf" % (CL, keep))
    args = [sys.executable, "check_sym_sat.py", CL, MATCH]
    if len(REC) - keep > 0:
        args.append(str(len(REC) - keep))
    if TOPS is not None:
        args.append("tops=" + json.dumps(TOPS, separators=(",", ":")))
    args.append("cnf=" + out)
    subprocess.run(args, cwd=UP, check=True, stdout=subprocess.DEVNULL)
    f = CNF(from_file=out)
    os.remove(out)
    return f


def assume(L):
    return [P(s, i, L[s][i][k], k) for s in range(3) for i in range(n) for k in range(n)]


# ---------------------------------------------------------------- my own class definitions
st = {"C2": 3, "C3": 2}.get(CL)
SETS = {"C3": [((1, 3, 5), 1)], "C2": [((1, 2, 4, 5), 1), ((2, 5), 2)]}.get(CL, [])


def symmetric(L):
    if CL == "R":
        return all(L[0][i] == L[1][i] == L[2][i] for i in range(n))
    return all(L[s][(i + st) % n] == [(x + st) % n for x in L[s][i]] for s in range(3) for i in range(n))


def first_of(lst, S):
    return next(x for x in lst if x in S)


def normal(L):
    if CL == "R":
        return all(L[0][i][0] == TOPS[i] for i in range(n))
    if L[1][0][0] != 0 or L[2][0][0] != 0:
        return False
    return all(first_of(L[s][0], S) == v for s in range(3) for S, v in SETS)


def in_class(L):
    return all(sorted(l) == list(range(n)) for side in L for l in side) and symmetric(L) and normal(L)


def random_symmetric():
    if CL == "R":
        base = []
        for i in range(n):
            rest = [x for x in range(n) if x != TOPS[i]]; rng.shuffle(rest)
            base.append([TOPS[i]] + rest)
        return [[list(l) for l in base] for _ in range(3)]
    L = []
    for s in range(3):
        side = [None] * n
        for i in range(st):
            side[i] = rng.sample(range(n), n)
        for i in range(st, n):
            side[i] = [(x + st) % n for x in side[i - st]]
        L.append(side)
    return L


def apply(L, f):
    """rename side s by f[s]"""
    new = [[None] * n for _ in range(3)]
    for s in range(3):
        for i in range(n):
            new[s][f[s][i]] = [f[(s + 1) % 3][x] for x in L[s][i]]
    return new


if st:
    CENT = [f for f in itertools.permutations(range(n)) if all(f[(i + st) % n] == (f[i] + st) % n for i in range(n))]
    ID = tuple(range(n))


def normalise_S4(L):
    """the steps of S4, with my own search in the centraliser (18 maps for C3, 48 for C2); asserts that every
    step is possible"""
    def choose(L, side, pred_f, cond):
        good = []
        for f in CENT:
            if not pred_f(f):
                continue
            M = apply(L, tuple(f if s == side else ID for s in range(3)))
            if cond(M):
                good.append(M)
        assert good, "a step of S4 is impossible"
        return rng.choice(good)
    c = rng.randrange(n)
    L = choose(L, 1, lambda f: f[c] == 0, lambda M: True)                       # the chosen woman becomes woman 0
    L = choose(L, 2, lambda f: True, lambda M: M[1][0][0] == 0)                 # woman 0's first dog becomes dog 0
    L = choose(L, 0, lambda f: True, lambda M: M[2][0][0] == 0)                 # dog 0's first man becomes man 0
    fix0 = lambda f: f[0] == 0
    L = choose(L, 1, fix0, lambda M: all(first_of(M[0][0], S) == v for S, v in SETS))   # women: man 0's list
    L = choose(L, 2, fix0, lambda M: all(first_of(M[1][0], S) == v for S, v in SETS))   # dogs: woman 0's list
    L = choose(L, 0, fix0, lambda M: all(first_of(M[2][0], S) == v for S, v in SETS))   # men: dog 0's list
    return L


def blocks_all(L, MS):
    for M in MS:
        Wm = {t[0]: t[1] for t in M}; Dw = {t[1]: t[2] for t in M}; Md = {t[2]: t[0] for t in M}
        blocked = False
        for m in range(n):
            for w in range(n):
                if L[0][m].index(w) < L[0][m].index(Wm[m]):
                    for d in range(n):
                        if L[1][w].index(d) < L[1][w].index(Dw[w]) and L[2][d].index(m) < L[2][d].index(Md[d]):
                            blocked = True
        if not blocked:
            return False
    return True


def class_instance():
    L = random_symmetric()
    if st:
        assert symmetric(L)
        L = normalise_S4(L)
    assert in_class(L), "normal form not reached"
    return L


if __name__ == "__main__":
    print("class %s, tops %s, %d recorded matchings" % (CL, TOPS, len(REC)))
    F0 = their_cnf(0)
    with Solver(name="minisat22", bootstrap_with=F0.clauses) as S:
        a = sum(S.solve(assumptions=assume(class_instance())) for _ in range(300))
        b = c = d = 0; nb = nc = nd = 0
        for _ in range(300):
            L = random_symmetric()
            if not in_class(L):
                nb += 1; b += S.solve(assumptions=assume(L))
            L = [[rng.sample(range(n), n) for _ in range(n)] for _ in range(3)]
            if not in_class(L):
                nc += 1; c += S.solve(assumptions=assume(L))
            L = class_instance()
            s, i, k = rng.randrange(3), rng.randrange(n), rng.randrange(n - 1)
            L[s][i][k], L[s][i][k + 1] = L[s][i][k + 1], L[s][i][k]
            if not in_class(L):
                nd += 1; d += S.solve(assumptions=assume(L))
    print("Test 1 (class part of the formula, %d clauses):" % len(F0.clauses))
    print("   class instances in normal form: satisfiable in %d of 300 (must be 300)" % a)
    print("   symmetric, not in the class: satisfiable in %d of %d (must be 0)" % (b, nb))
    print("   random instances: satisfiable in %d of %d (must be 0)" % (c, nc))
    print("   class instances with one adjacent swap, no longer in the class: satisfiable in %d of %d (must be 0)" % (d, nd))
    print("Test 2 (matching part):")
    for keep in [k for k in (1, 3, 10, 30, 100, 1000) if k < len(REC)] + [len(REC)]:
        F = their_cnf(keep)
        agree = sat = 0
        with Solver(name="minisat22", bootstrap_with=F.clauses) as S:
            for _ in range(200):
                L = class_instance()
                r = S.solve(assumptions=assume(L)); e = blocks_all(L, REC[:keep])
                agree += (r == e); sat += r
        print("   first %4d matchings: formula and definition agree on %d of 200 class instances (%d of them block all %d)"
              % (keep, agree, sat, keep))
