# Checks witnesses.txt from the definition, without solver and without search.
# Usage (in this folder): python check_witnesses.py ../instance_n7.txt witnesses.txt
# For each line "m w d | X: ... | Y: ...": the deleted agents are one man, one woman, one dog; X matches the
# remaining men to the remaining women one to one, Y the remaining women to the remaining dogs; the induced
# triples (m', X[m'], Y[X[m']]) have no blocking triple among the remaining agents, where the lists of the
# remaining agents are the lists of instance_n7.txt with the deleted agents taken out (order kept).
# Every one of the 343 choices of (m, w, d) must appear exactly once.
import sys, itertools

rows = {"man": {}, "woman": {}, "dog": {}}
for line in open(sys.argv[1]):
    if line[0] != "#" and ":" in line:
        head, lst = line.split(":"); kind, idx = head.split()
        rows[kind][int(idx)] = [int(v) for v in lst.split()]
L = [rows["man"], rows["woman"], rows["dog"]]; n = len(L[0])
seen = set()
for line in open(sys.argv[2]):
    if not line.strip(): continue
    head, xs, ys = line.split("|")
    a, b, c = map(int, head.split())
    X = xs.split(":")[1].split(); Y = ys.split(":")[1].split()
    men = [i for i in range(n) if i != a]; women = [i for i in range(n) if i != b]; dogs = [i for i in range(n) if i != c]
    assert X[a] == "-" and Y[b] == "-" and all(X[i] != "-" for i in men) and all(Y[i] != "-" for i in women)
    X = {i: int(X[i]) for i in men}; Y = {i: int(Y[i]) for i in women}
    assert sorted(X.values()) == women and sorted(Y.values()) == dogs, "not a perfect matching of the rest"
    Z = {Y[X[m]]: m for m in men}
    # lists of the remaining agents, deleted agents taken out
    lst = lambda s, i, gone: [v for v in L[s][i] if v != gone]
    pos = lambda s, i, gone, v: lst(s, i, gone).index(v)
    for m in men:
        for w in women:
            for d in dogs:
                if pos(0, m, b, w) < pos(0, m, b, X[m]) and pos(1, w, c, d) < pos(1, w, c, Y[w]) and pos(2, d, a, m) < pos(2, d, a, Z[d]):
                    raise SystemExit("line %s: blocking triple %s" % (head.strip(), (m, w, d)))
    assert (a, b, c) not in seen
    seen.add((a, b, c))
assert seen == set(itertools.product(range(n), repeat=3)), "missing deletions"
print("%s: all %d deletions of one man, one woman and one dog have the weakly stable matching given (checked from the definition)" % (sys.argv[2], len(seen)))
