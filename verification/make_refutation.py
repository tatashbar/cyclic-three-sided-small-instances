# Produce a refutation of an unsatisfiable formula with a solver of python-sat that logs proofs.
# Usage: python make_refutation.py formula.cnf refutation.drat [glucose4 | lingeling]
import sys
from pysat.solvers import Solver
from rup_check import read_cnf

name = sys.argv[3] if len(sys.argv) > 3 else "glucose4"
with Solver(name=name, bootstrap_with=read_cnf(sys.argv[1]), with_proof=True) as sv:
    if sv.solve() is not False:
        sys.exit("the formula is satisfiable: no refutation")
    proof = sv.get_proof()
open(sys.argv[2], "w", newline="\n").write("\n".join(proof) + "\n")
print("%s: refutation by %s written to %s (%d lines)" % (sys.argv[1], name, sys.argv[2], len(proof)))
