# The chain: each instance is the next larger one with one agent of each side deleted (lists keep their order).
# No solver.  Usage: python check_chain.py
import os
from check_instance import read

here = os.path.dirname(os.path.abspath(__file__))
files = [os.path.join(here, "chain", "instance_n%d.txt" % n) for n in (19, 18, 17, 16, 15)] + [os.path.join(here, "instance_n14.txt")]


def names(path):
    out = []
    for line in open(path):
        for tag in ("# men:", "# women:", "# dogs:"):
            if line.startswith(tag):
                out.append(line[len(tag):].split())
    return out


for big, small in zip(files, files[1:]):
    L, n = read(big)
    S, m = read(small)
    assert m == n - 1
    found = []
    for a in range(n):
        for b in range(n):
            for c in range(n):
                rem = (a, b, c)
                ok = True
                for s in range(3):
                    t = (s + 1) % 3
                    for i in range(n):
                        if i != rem[s] and [v - (v > rem[t]) for v in L[s][i] if v != rem[t]] != S[s][i - (i > rem[s])]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    found.append(rem)
    assert found, "not a deletion"
    N = names(big)
    a, b, c = found[0]
    print("size %d -> %d: delete man %d (%s), woman %d (%s), dog %d (%s)" % (n, m, a, N[0][a], b, N[1][b], c, N[2][c]))
