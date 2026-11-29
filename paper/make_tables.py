# Writes instance_table_n13.tex and instance_table.tex (size 14) from the package files (no number of the tables
# is typed by hand).  Usage: python make_tables.py <verification folder>
import sys, os

V = sys.argv[1]
BS = chr(92)


def rows(path):
    return {l.split(":")[0]: l.split(":")[1].split() for l in open(path) if not l.startswith("#") and ":" in l}


def names(path):
    out = []
    for line in open(path):
        for tag in ("# men:", "# women:", "# dogs:"):
            if line.startswith(tag):
                out.append(line[len(tag):].split())
    return out


title = {"man": "Men (each list: women)", "woman": "Women (each list: dogs)", "dog": "Dogs (each list: men)"}
for n, expected, target in ((13, 141, "instance_table_n13.tex"), (14, 171, "instance_table.tex")):
    I = rows(os.path.join(V, "instance_n%d.txt" % n))
    T = rows(os.path.join(V, "structure_n%d.txt" % n))
    N = names(os.path.join(V, "instance_n%d.txt" % n))
    tot = 0
    out = []
    for s, kind in enumerate(("man", "woman", "dog")):
        out.append(BS + "begin{tabular}{@{}r@{" + BS + " " + BS + " }l@{" + BS + "quad}l@{}}")
        out.append(BS + "multicolumn{3}{@{}l}{" + BS + "textrm{" + BS + "textit{" + title[kind] + "}}}" + BS + BS)
        for i in range(n):
            full = I["%s %d" % (kind, i)]
            top = T["%s %d" % (kind, i)]
            assert full[:len(top)] == top
            tot += len(top)
            out.append("%d & %s & %s %s %s" % (i, N[s][i], " ".join(top), BS + "textbar" + BS,
                                               " ".join(full[len(top):])) + BS + BS)
        out.append(BS + "end{tabular}")
        if s < 2:
            out.append(BS + "par" + BS + "smallskip")
    assert tot == expected
    open(target, "w", newline="\n").write("\n".join(out) + "\n")
    print("ok", target, tot)
