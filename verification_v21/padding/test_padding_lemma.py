"""Test of the general padding lemma: old agents rank the new agent of the next side LAST, the new agents' lists
arbitrary -> no weakly stable matching. 30 random choices of the new lists on each given instance, and a control
in which the old agents' lists put the new agent at a random place (the lemma does not apply there).
Usage: python test_padding_lemma.py INSTANCE [INSTANCE ...]
check_instance.py (published with the paper) must be importable: in this folder, in ../second_n7/core5_checks,
or in the folder named by the environment variable CHECK_INSTANCE_DIR."""
import random, sys, os
from pysat.solvers import Cadical153
here = os.path.dirname(os.path.abspath(__file__))
for d in (os.environ.get('CHECK_INSTANCE_DIR', ''), here, os.path.join(here, '..', 'second_n7', 'core5_checks')):
    if d and os.path.exists(os.path.join(d, 'check_instance.py')):
        sys.path.insert(0, d); break
from check_instance import read, formula
def padded(L, n, rng, last=True):
    M = [[list(L[s][i]) for i in range(n)] for s in range(3)]
    for s in range(3):
        for i in range(n):
            if last: M[s][i].append(n)
            else: M[s][i].insert(rng.randrange(n + 1), n)
        new = list(range(n + 1)); rng.shuffle(new); M[s].append(new)
    return M
for f in sys.argv[1:]:
    L, n = read(f); rng = random.Random(1)
    res = []
    for t in range(30):
        with Cadical153(bootstrap_with=formula(padded(L, n, rng), n + 1)) as s: res.append(s.solve())
    ctrl = []
    for t in range(30):
        with Cadical153(bootstrap_with=formula(padded(L, n, rng, last=False), n + 1)) as s: ctrl.append(s.solve())
    print(os.path.basename(f), ': lemma case, solvable in', sum(res), 'of 30 (expected 0); control, solvable in', sum(ctrl), 'of 30')
