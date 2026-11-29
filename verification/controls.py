# Controls of the formula of check_instance.py against plain enumeration, and of the checker on two instances
# with a known answer.  Needs python-sat.  Usage: python controls.py
# (1) Random instances of size 2 to 5: the number of weakly stable matchings counted by enumerating all (n!)^2
#     matchings with the definition equals the number of models of the formula (counted on the matching variables).
# (2) controls/control_sat_n14.txt: an instance of size 14 one deletion away from a size-15 instance of the chain;
#     the checker must find a weakly stable matching, checked from the definition.
# (3) controls/lerner_n20_rebuilt.txt: the size-20 instance of Lerner (our rebuild from his figures); the checker
#     must find none.
# (4) rup_check.py must accept the refutation of the size-14 formula and reject three things that are not
#     refutations of a formula.
import itertools, random, os, time
from pysat.solvers import Solver
from check_instance import read, formula, matching, blocking_triples

here = os.path.dirname(os.path.abspath(__file__))
rng = random.Random(2026)
t0 = time.time()
tested = 0
for n, reps in ((2, 20), (3, 20), (4, 12), (5, 3)):
    for _ in range(reps):
        L = [{i: rng.sample(range(n), n) for i in range(n)} for s in range(3)]
        brute = sum(1 for X in itertools.permutations(range(n)) for Y in itertools.permutations(range(n))
                    if not blocking_triples(L, n, list(X), list(Y)))
        models = 0
        with Solver(name="glucose4", bootstrap_with=formula(L, n)) as sv:
            while sv.solve():
                X, Y = matching(sv.get_model(), n)
                assert not blocking_triples(L, n, X, Y)
                models += 1
                sv.add_clause([-(1 + i * n + X[i]) for i in range(n)] + [-(1 + n * n + i * n + Y[i]) for i in range(n)])
        assert brute == models, (n, brute, models)
        assert brute >= 1, "an instance of size at most 5 without a weakly stable matching would contradict the literature"
        tested += 1
print("(1) %d random instances of size 2 to 5: plain enumeration and the formula give the same number of weakly "
      "stable matchings, always at least one (%.0f s)" % (tested, time.time() - t0))
for label, fn, expect in (("(2)", "control_sat_n14.txt", True), ("(3)", "lerner_n20_rebuilt.txt", False)):
    L, n = read(os.path.join(here, "controls", fn))
    res = []
    for name in ("cadical153", "glucose4", "minisat22"):
        with Solver(name=name, bootstrap_with=formula(L, n)) as sv:
            sat = sv.solve()
            if sat:
                X, Y = matching(sv.get_model(), n)
                assert not blocking_triples(L, n, X, Y)
            res.append(sat)
    assert all(r == expect for r in res)
    print("%s controls/%s, size %d: %s by three solvers, as expected" % (label, fn, n,
          "a weakly stable matching exists (checked from the definition)" if expect else "no weakly stable matching"))

# (4) The refutation checker must reject what is not a refutation.
import rup_check
f14 = rup_check.read_cnf(os.path.join(here, "formulas", "formula_n14.cnf"))
proof = open(os.path.join(here, "refutations", "refutation_n14_glucose4.drat")).read().splitlines()
lemmas = [l for l in proof if l.strip() and not l.startswith("d")]
full = rup_check.check_refutation(f14, proof)[0]
second_half = rup_check.check_refutation(f14, lemmas[len(lemmas) // 2:])[0]
empty_only = rup_check.check_refutation(f14, ["0"])[0]
Ls, ns = read(os.path.join(here, "controls", "control_sat_n14.txt"))
on_satisfiable = rup_check.check_refutation(formula(Ls, ns), proof)[0]
assert full and not second_half and not empty_only and not on_satisfiable
print("(4) refutation checker: accepts the refutation of the size-14 formula; rejects its second half alone, the bare "
      "empty clause, and the same refutation used against the formula of the satisfiable control")
