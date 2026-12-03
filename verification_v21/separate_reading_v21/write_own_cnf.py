"""Write the reader's own formula of an instance as a DIMACS file. Usage: python write_own_cnf.py INSTANCE OUT.cnf"""
import sys
from own_cyc3 import read_instance, formula
I = read_instance(sys.argv[1]); n = len(I[0]); cl, _ = formula(I)
with open(sys.argv[2], "w", newline="\n") as f:
    f.write("c reader's own formula (second reading v2.1) of %s; satisfiable iff the instance has a weakly stable matching\n" % sys.argv[1].replace("\\", "/").split("/")[-1])
    f.write("p cnf %d %d\n" % (3 * n * n, len(cl)))
    for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
print(sys.argv[2], 3 * n * n, "variables", len(cl), "clauses")
