# Writes instance_table_n7b.tex (the second instance of size 7) from its instance file.
# The bar stands after the core entries: lengths 2,1,3 (men 0-2), 2,1,2 (women 0-2), 1,2,2 (dogs 0-2), 16 in all.
import sys
BS = chr(92)
rows = {l.split(":")[0]: l.split(":")[1].split() for l in open(sys.argv[1]) if not l.startswith("#") and ":" in l}
lens = {"man": (2, 1, 3), "woman": (2, 1, 2), "dog": (1, 2, 2)}
title = {"man": "Men (each list: women)", "woman": "Women (each list: dogs)", "dog": "Dogs (each list: men)"}
out = []; tot = 0
for k, kind in enumerate(("man", "woman", "dog")):
    out.append(BS + "begin{tabular}{@{}r@{" + BS + "quad}l@{}}")
    out.append(BS + "multicolumn{2}{@{}l}{" + BS + "textrm{" + BS + "textit{" + title[kind] + "}}}" + BS + BS)
    for i in range(7):
        full = rows["%s %d" % (kind, i)]
        assert sorted(full) == [str(x) for x in range(7)]
        if i < 3:
            t = lens[kind][i]; tot += t
            assert all(int(x) < 3 for x in full[:t])
            body = " ".join(full[:t]) + " " + BS + "textbar" + BS + " " + " ".join(full[t:])
        else:
            body = " ".join(full)
        out.append("%d & %s" % (i, body) + BS + BS)
    out.append(BS + "end{tabular}")
    if k < 2:
        out.append(BS + "par" + BS + "smallskip")
assert tot == 16
open("instance_table_n7b.tex", "w", newline="\n").write("\n".join(out) + "\n")
print("ok", tot)
