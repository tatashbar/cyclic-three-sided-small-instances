# The instance is close to having a weakly stable matching: this matching has exactly one blocking triple.
# Usage: python check_near_miss.py instance_n7.txt
# (That no matching has zero blocking triples is the main statement, checked by brute.py and the formula.)
import sys
rows = {"man": {}, "woman": {}, "dog": {}}
for line in open(sys.argv[1]):
    if line[0] != "#" and ":" in line:
        head, lst = line.split(":"); kind, idx = head.split()
        rows[kind][int(idx)] = [int(v) for v in lst.split()]
L = [rows["man"], rows["woman"], rows["dog"]]; n = len(L[0])
X = [2, 1, 0, 4, 3, 5, 6]      # X[m] = woman of man m
Y = [0, 1, 2, 3, 5, 4, 6]      # Y[w] = dog of woman w
assert sorted(X) == list(range(n)) and sorted(Y) == list(range(n))
Z = [None] * n
for m in range(n): Z[Y[X[m]]] = m
r = lambda s, i, v: L[s][i].index(v)
B = [(m, w, d) for m in range(n) for w in range(n) for d in range(n)
     if r(0, m, w) < r(0, m, X[m]) and r(1, w, d) < r(1, w, Y[w]) and r(2, d, m) < r(2, d, Z[d])]
print("matching (man, woman, dog):", [(m, X[m], Y[X[m]]) for m in range(n)])
print("blocking triples:", B)
