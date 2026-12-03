# A small checker of refutations.  Usage:  python rup_check.py formula.cnf refutation.drat
#
# formula.cnf: DIMACS.  refutation.drat: a list of clauses L1, ..., Lm in DRAT text form, the last one empty.
# The refutation is ACCEPTED when every Li follows from the formula and L1..L(i-1) by unit propagation alone:
# assume all literals of Li false, propagate units, reach a conflict ("reverse unit propagation").  Then the
# formula is unsatisfiable.  Deletion lines ("d ...") are ignored: keeping a clause is always sound.
# The checker contains no solver: propagation is by repeated full passes over the clause list.
# It uses numba when available (seconds); without numba it runs as plain Python (much slower).
# The same two files can be given to a standard checker:  drat-trim formula.cnf refutation.drat
import sys, time
import numpy as np
try:
    from numba import njit
except ImportError:                                   # plain Python fallback
    def njit(*args, **kwargs):
        return (lambda f: f) if not (len(args) == 1 and callable(args[0])) else args[0]


@njit(cache=True)
def _propagate(lits, start, nc, val):
    """val[v] = 0 unassigned, 1 true, -1 false.  Returns True when a clause has all its literals false."""
    changed = True
    while changed:
        changed = False
        for c in range(nc):
            unassigned = 0
            last = 0
            sat = False
            for q in range(start[c], start[c + 1]):
                l = lits[q]
                s = val[l] if l > 0 else -val[-l]
                if s == 1:
                    sat = True
                    break
                if s == 0:
                    unassigned += 1
                    last = l
            if sat:
                continue
            if unassigned == 0:
                return True
            if unassigned == 1:
                if last > 0:
                    val[last] = 1
                else:
                    val[-last] = -1
                changed = True
    return False


@njit(cache=True)
def _check(nv, lits, start, nf, nc):
    """clauses 0..nf-1: the formula; nf..nc-1: the lemmas in order.  Returns the first lemma that does not follow
    by unit propagation, or -1."""
    for c in range(nf, nc):
        val = np.zeros(nv + 1, np.int8)
        tautology = False
        for q in range(start[c], start[c + 1]):
            l = lits[q]
            if l > 0:
                if val[l] == 1:
                    tautology = True
                val[l] = -1
            else:
                if val[-l] == -1:
                    tautology = True
                val[-l] = 1
        if tautology:
            continue
        if not _propagate(lits, start, c, val):
            return c
    return -1


def check_refutation(formula, proof_lines):
    lemmas = []
    for line in proof_lines:
        line = line.strip()
        if not line or line.startswith("d") or line.startswith("c"):
            continue
        nums = [int(t) for t in line.split()]
        assert nums[-1] == 0
        lemmas.append(nums[:-1])
    if not lemmas or lemmas[-1] != []:
        return False, len(lemmas), -2                 # does not end with the empty clause
    allc = [list(c) for c in formula] + lemmas
    nv = max(abs(l) for c in allc for l in c)
    start = np.zeros(len(allc) + 1, np.int64)
    for i, c in enumerate(allc):
        start[i + 1] = start[i] + len(c)
    lits = np.array([l for c in allc for l in c], np.int64)
    bad = _check(nv, lits, start, len(formula), len(allc))
    return bad == -1, len(lemmas), bad


def read_cnf(path):
    return [[int(t) for t in line.split()[:-1]] for line in open(path) if line.strip() and line[0] not in "pc"]


if __name__ == "__main__":
    formula = read_cnf(sys.argv[1])
    t0 = time.time()
    ok, lemmas, bad = check_refutation(formula, open(sys.argv[2]).read().splitlines())
    print("%s (%d clauses), %s (%d lemmas): %s (%.0f s)"
          % (sys.argv[1], len(formula), sys.argv[2], lemmas,
             "REFUTATION ACCEPTED, the formula is unsatisfiable" if ok else "REJECTED", time.time() - t0))
    sys.exit(0 if ok else 1)
