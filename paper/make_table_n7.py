# Writes instance_table_n7.tex from the instance file (no number of the table is typed by hand).
# Usage: python make_table_n7.py <instance_n7.txt>
# Also finds the renaming that carries the top structure on agents 0,1,2 of each side onto Lerner's core H
# (ranks equal) and prints it; the bar in the table stands after the core entries.
import sys, itertools
BS = chr(92)
rows = {l.split(":")[0]: [int(x) for x in l.split(":")[1].split()]
        for l in open(sys.argv[1]) if not l.startswith("#") and ":" in l}
n = 7
kinds = ("man", "woman", "dog")
L = [[rows["%s %d" % (k, i)] for i in range(n)] for k in kinds]
assert all(sorted(l) == list(range(n)) for s in L for l in s)
# Lerner's core H: agent v has side v % 3; lists best first
H = {0: [1, 7], 1: [2, 5], 2: [3], 3: [4, 1], 4: [5, 8, 2], 5: [0, 3], 6: [4], 7: [8], 8: [0, 6]}
found = []
for rot in range(3):                      # our side s is Lerner's side (s + rot) % 3
    for perms in itertools.product(itertools.permutations(range(3)), repeat=3):
        # our agent i of side s -> Lerner agent 3 * perms[s][i] + (s + rot) % 3
        f = lambda s, i: 3 * perms[s % 3][i] + (s + rot) % 3
        ok = True
        tops = {}
        for s in range(3):
            for i in range(3):
                h = H[f(s, i)]
                top = L[s][i][:len(h)]
                if any(j > 2 for j in top) or [f(s + 1, j) for j in top] != h:
                    ok = False
                tops[(s, i)] = len(h)
        if ok:
            found.append((rot, perms, tops))
print("renamings onto Lerner's H:", len(found))
assert len(found) == 1
rot, perms, tops = found[0]
name = lambda s, i: str(3 * perms[s][i] + (s + rot) % 3) if i < 3 else "f%d" % i
print("rotation", rot, "names", [[name(s, i) for i in range(3)] for s in range(3)])
print("core entries", sum(tops.values()))
assert sum(tops.values()) == 16
title = {"man": "Men (each list: women)", "woman": "Women (each list: dogs)", "dog": "Dogs (each list: men)"}
out = []
for s, kind in enumerate(kinds):
    out.append(BS + "begin{tabular}{@{}r@{" + BS + " " + BS + " }l@{" + BS + "quad}l@{}}")
    out.append(BS + "multicolumn{3}{@{}l}{" + BS + "textrm{" + BS + "textit{" + title[kind] + "}}}" + BS + BS)
    for i in range(n):
        full = [str(x) for x in L[s][i]]
        if i < 3:
            t = tops[(s, i)]
            body = " ".join(full[:t]) + " " + BS + "textbar" + BS + " " + " ".join(full[t:])
        else:
            body = " ".join(full)
        out.append("%d & %s & %s" % (i, name(s, i), body) + BS + BS)
    out.append(BS + "end{tabular}")
    if s < 2:
        out.append(BS + "par" + BS + "smallskip")
open("instance_table_n7.tex", "w", newline="\n").write("\n".join(out) + "\n")
print("identical lists:", [(kinds[s], i, j) for s in range(3) for i in range(n) for j in range(i + 1, n) if L[s][i] == L[s][j]])
print("distinct first choices per side:", [len({l[0] for l in L[s]}) for s in range(3)])
