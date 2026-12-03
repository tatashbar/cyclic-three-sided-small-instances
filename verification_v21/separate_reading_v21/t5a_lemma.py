"""Tests of the general padding lemma, reader's own programs.
Usage: python t5a_lemma.py INSTANCE_I7 SECOND_INSTANCE [NUMBER_OF_PADDINGS]
Part 1 tests the proof itself on small instances (most of them solvable): for EVERY weakly stable matching mu of
a padded instance, case (B) must not occur, and the matching of the base instance that the proof builds in
cases (A) and (C) must be weakly stable there.
Part 2 pads the two size-7 instances with random lists for the three new agents and decides each padded
instance. Part 3 is a control: the hypothesis 'ranked last' is dropped."""
import random, itertools, sys, time
from own_cyc3 import *
random.seed(31)
def rnd(n): return [[random.sample(range(n), n) for _ in range(n)] for _ in range(3)]
def stable_matchings(inst):
    n = len(inst[0])
    for sig in itertools.permutations(range(n)):
        for tau in itertools.permutations(range(n)):
            mt = [(m, sig[m], tau[m]) for m in range(n)]
            if not blocking_triples(inst, mt): yield mt
cases = {"A": 0, "B": 0, "C": 0}; fails = 0; npad = 0; padsolv = 0
for n, reps in ((1, 30), (2, 300), (3, 200), (4, 6)):
    for _ in range(reps):
        I = rnd(n); P = pad_with(I, random.sample(range(n + 1), n + 1), random.sample(range(n + 1), n + 1), random.sample(range(n + 1), n + 1))
        assert is_padding(I, P); npad += 1; any_ = False
        for mu in stable_matchings(P):
            any_ = True
            fa = next(t for t in mu if t[0] == n); fb = next(t for t in mu if t[1] == n); fc = next(t for t in mu if t[2] == n)
            fam = {fa, fb, fc}
            if len(fam) == 1:
                cases["A"] += 1; base = [t for t in mu if t != fa]
            elif len(fam) == 3:
                cases["B"] += 1; fails += 1; continue
            else:
                cases["C"] += 1
                rest = [t for t in mu if t not in fam]
                olds = [x for t in fam for x in ((0, t[0]), (1, t[1]), (2, t[2])) if x[1] != n]
                m = [v for s, v in olds if s == 0]; w = [v for s, v in olds if s == 1]; d = [v for s, v in olds if s == 2]
                assert len(m) == len(w) == len(d) == 1
                base = rest + [(m[0], w[0], d[0])]
            if blocking_triples(I, base): fails += 1
        padsolv += any_
print("Part 1. padded instances of sizes 2 to 5 with random lists everywhere:", npad, "; of them solvable:", padsolv)
print("        weakly stable matchings of the padded instances by case:", cases, "; failures of the proof's construction:", fails)

I7 = read_instance(sys.argv[1])
J7 = read_instance(sys.argv[2])
K = int(sys.argv[3]) if len(sys.argv) > 3 else 100
t = time.time(); res = {"I_7": [0, 0, 0], "second": [0, 0, 0]}
for name, I in (("I_7", I7), ("second", J7)):
    special = [(list(range(8)),) * 3, ([7] + list(range(7)),) * 3, (list(range(7, -1, -1)),) * 3]   # new agent last / first / reversed
    for k in range(K):
        if k < len(special): la, lb, lc = special[k]
        else: la, lb, lc = (random.sample(range(8), 8) for _ in range(3))
        P = pad_with(I, la, lb, lc); assert is_padding(I, P)
        b = sat(P, "cadical195"); c = sat(P, "glucose4"); assert (b is None) == (c is None)
        if k < 12:
            a = search(P)[0]; assert (a == 1) == (b is not None); res[name][2] += 1
        res[name][0] += 1; res[name][1] += (b is not None)
print("Part 2. size 8, random lists for the three new agents (the first three are: new agent last, first, lists reversed):")
for name in res: print("        from %s: %d paddings, %d with a weakly stable matching (CaDiCaL 1.9.5 and Glucose 4 agree on each; the backtracking search was also run on the first %d and agrees)" % (name, res[name][0], res[name][1], res[name][2]))
# two random paddings in a row and three in a row (sizes 9, 10), by search and one solver
r2 = 0; s2 = 0
for name, I in (("I_7", I7), ("second", J7)):
    for k in range(10):
        P = I
        for step in range(3):
            n = len(P[0]); P = pad_with(P, *(random.sample(range(n + 1), n + 1) for _ in range(3)))
            if step >= 1:
                r2 += 1; b = sat(P, "cadical195"); c = sat(P, "minisat22"); assert (b is None) == (c is None); s2 += (b is not None)
print("        random paddings repeated (sizes 9 and 10): %d instances, %d with a weakly stable matching (CaDiCaL 1.9.5 and MiniSat 2.2 agree)" % (r2, s2))
# Part 3: control. The new agent is put at a random place in the old lists instead of last.
ctl = {}
for label, sides in (("all three sides not last", (0, 1, 2)), ("only the old men's lists not last", (0,)), ("only one old man's list not last", "one")):
    cnt = 0; solv = 0
    for name, I in (("I_7", I7), ("second", J7)):
        for k in range(30):
            P = pad_with(I, *(random.sample(range(8), 8) for _ in range(3)))
            if sides == "one":
                i = random.randrange(7); l = P[0][i][:-1]; l.insert(random.randrange(7), 7); P[0][i] = l
            else:
                for s in sides:
                    for i in range(7):
                        l = P[s][i][:-1]; l.insert(random.randrange(7), 7); P[s][i] = l
            a = search(P)[0]; b = sat(P, "glucose4"); assert (a == 1) == (b is not None)
            cnt += 1; solv += (a == 1)
    ctl[label] = (cnt, solv)
print("Part 3. control, hypothesis dropped:", ctl)
print("time %.0f s" % (time.time() - t))
