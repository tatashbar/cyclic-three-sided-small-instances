# Writes witnesses.txt: for each of the 7^3 = 343 choices of one man, one woman and one dog, deletes them from
# instance_n7.txt (the other lists keep their order) and finds one weakly stable matching of the size-6 rest by
# enumeration. Usage (in this folder): python make_witnesses.py ../instance_n7.txt witnesses.txt
# Line format:  m w d | X: x0 ... x6 | Y: y0 ... y6
#   in the ORIGINAL numbering; X[m'] = woman of man m', Y[w'] = dog of woman w', and '-' for deleted agents.
# The witnesses are checked separately, from the definition, by check_witnesses.py.
import sys, itertools

def read(path):
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path):
        if line[0] != "#" and ":" in line:
            head, lst = line.split(":"); kind, idx = head.split()
            rows[kind][int(idx)] = [int(v) for v in lst.split()]
    return [rows["man"], rows["woman"], rows["dog"]], len(rows["man"])

def blocks(rank, X, Y, Z, men, women, dogs):
    for m in men:
        for w in women:
            if rank[0][m][w] >= rank[0][m][X[m]]: continue
            for d in dogs:
                if rank[1][w][d] < rank[1][w][Y[w]] and rank[2][d][m] < rank[2][d][Z[d]]:
                    return True
    return False

L, n = read(sys.argv[1])
rank = [[{v: p for p, v in enumerate(L[s][i])} for i in range(n)] for s in range(3)]
out = open(sys.argv[2], "w", newline="\n")
for a, b, c in itertools.product(range(n), repeat=3):
    men = [i for i in range(n) if i != a]; women = [i for i in range(n) if i != b]; dogs = [i for i in range(n) if i != c]
    found = None
    for pw in itertools.permutations(women):
        X = dict(zip(men, pw))
        for pd in itertools.permutations(dogs):
            Y = dict(zip(women, pd))
            Z = {Y[X[m]]: m for m in men}
            if not blocks(rank, X, Y, Z, men, women, dogs):
                found = (X, Y); break
        if found: break
    assert found, (a, b, c)
    X, Y = found
    out.write("%d %d %d | X: %s | Y: %s\n" % (a, b, c, " ".join(str(X[i]) if i in X else "-" for i in range(n)),
                                               " ".join(str(Y[i]) if i in Y else "-" for i in range(n))))
out.close()
print("343 witnesses written to", sys.argv[2])
