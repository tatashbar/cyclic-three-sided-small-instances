"""Padding rule seen in the size-8 instance found by the solver: add man n, woman n, dog n; every old agent ranks
the new agent of the next side last; each new agent ranks the old agents of the next side in index order, then
the new one last. Usage: python pad_rule.py IN.txt OUT.txt [comment]"""
import sys, os
rows = {"man": {}, "woman": {}, "dog": {}}
for line in open(sys.argv[1]):
    if line[0] != "#" and ":" in line:
        head, lst = line.split(":"); kind, idx = head.split()
        rows[kind][int(idx)] = [int(v) for v in lst.split()]
n = len(rows["man"])
with open(sys.argv[2], "w", newline="\n") as f:
    f.write("# size %d: %s padded by one man, one woman, one dog (pad_rule.py). %s\n" % (n + 1, os.path.basename(sys.argv[1]), " ".join(sys.argv[3:])))
    for kind in ("man", "woman", "dog"):
        for i in range(n):
            f.write("%s %d: %s\n" % (kind, i, " ".join(map(str, rows[kind][i] + [n]))))
        f.write("%s %d: %s\n" % (kind, n, " ".join(map(str, list(range(n + 1))))))
