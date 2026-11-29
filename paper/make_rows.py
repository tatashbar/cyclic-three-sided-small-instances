# Writes verification_rows.tex (the rows of the verification table) from the saved outputs of the package.
# Usage: python make_rows.py <verification folder>
import sys, os, re

V = sys.argv[1]
BS = chr(92)
text = open(os.path.join(V, "outputs", "run_main.txt")).read() + open(os.path.join(V, "outputs", "run_rest.txt")).read() + open(os.path.join(V, "outputs", "run_reduced.txt")).read()
acc = {}
for m in re.finditer(r"formulas/(formula_\w+)\.cnf \((\d+) clauses\), refutations/refutation_\w+_glucose4\.drat \((\d+) lemmas\): "
                     r"REFUTATION ACCEPTED", text):
    acc[m.group(1)] = (int(m.group(2)), int(m.group(3)))
nvar = {}
for m in re.finditer(r"instance_n(\d+)\.txt: size \d+, (\d+) variables, (\d+) clauses", text):
    nvar["formula_n" + m.group(1)] = int(m.group(2))
m = re.search(r"structure_n14\.txt: size 14, 171 prescribed entries of 588; formula with (\d+) variables, (\d+) clauses", text)
nvar["formula_structure_n14"] = int(m.group(1))
m = re.search(r"structure_n14.txt: size 14; (\d+) values, (\d+) clauses", text)
nvar["formula_reduced_n14"] = int(m.group(1))


def fmt(k):
    s = str(k)
    return s if k < 10000 else s[:-3] + "{,}" + s[-3:]


rows = []
order = [("formula_n14", "$F(I_{14})$"), ("formula_structure_n14", "$G(T)$, tops of Table~" + BS + "ref{tab:inst}"),
         ("formula_reduced_n14", "reduced system, same tops")] + \
        [("formula_n%d" % n, "$F(I_{%d})$" % n) for n in (15, 16, 17, 18, 19)]
for key, label in order:
    cl, lem = acc[key]
    rows.append("%s & $%s$ & $%s$ & $%s$ & accepted%s" % (label, fmt(nvar[key]), fmt(cl), fmt(lem), BS + BS))
open("verification_rows.tex", "w", newline="\n").write("\n".join(rows) + "\n")
print("\n".join(rows))
