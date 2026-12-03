"""The second instance of size 7. Reader's own checks.
Usage: python t4_core5.py INSTANCE_I7 SECOND_INSTANCE CORES3_JSON"""
import json, sys, itertools, time
import numpy as np
from own_cyc3 import *
from cores_own import *
I7 = read_instance(sys.argv[1])
J7 = read_instance(sys.argv[2])
t = time.time()
print("second instance: enumeration (matchings, weakly stable, exactly one blocking triple):", enumerate_all(J7), "%.0f s" % (time.time() - t))
print("second instance: backtracking search (found, nodes):", search(J7))
for sv in ("cadical195", "glucose4", "minisat22", "lingeling"):
    print("second instance: own formula,", sv, ":", "UNSAT" if sat(J7, sv) is None else "SAT")
cl, _ = formula(J7); print("own formula: variables", 3 * 49, "clauses", len(cl))
print("isomorphisms I_7 -> second instance (rotation, image of man 0):", isomorphisms(I7, J7))
print("control, I_7 -> I_7:", isomorphisms(I7, I7), "; second -> second:", isomorphisms(J7, J7))
# control of the isomorphism test: a renamed and rotated copy of I_7 must be recognised
import random; random.seed(7)
P = [random.sample(range(7), 7) for _ in range(3)]
ren = [[None] * 7 for _ in range(3)]
for s in range(3):
    for i in range(7): ren[s][P[s][i]] = [P[(s + 1) % 3][j] for j in I7[s][i]]
rot = [ren[2], ren[0], ren[1]]
print("control, I_7 -> renamed and rotated copy of I_7:", isomorphisms(I7, rot), "; second -> that copy:", isomorphisms(J7, rot))
# invariants that do not depend on names (a second, cruder way to see non-isomorphism)
def profile(I):
    out = []
    for s in range(3):
        cnt = [0] * 7
        for l in I[s]: cnt[l[0]] += 1
        out.append(tuple(sorted(cnt)))
    return sorted(out)
print("numbers of first-place votes received, per side, sorted (I_7):", profile(I7), " (second):", profile(J7))

cores = json.load(open(sys.argv[3])); CL = [core_from_json(c) for c in cores]
print("cores3.json:", len(cores), "cores; all unsolvable by my test:", all(unsolvable3(rk_of(c)) for c in CL),
      "; all minimal:", all(minimal(c) for c in CL), "; entries:", [sum(len(l) for side in c for l in side) for c in CL])
print("cores with 16 entries:", [k for k, c in enumerate(CL) if sum(len(l) for side in c for l in side) == 16])
print("pairs of isomorphic cores among the 24:", [(a, b) for a in range(24) for b in range(a + 1, 24) if iso3(CL[a], CL[b])])
combos = np.array(list(itertools.combinations(range(7), 3)))
for name, I in (("I_7", I7), ("second", J7)):
    L = np.array(I); t = time.time(); tested, uns = scan_tops(7, L, combos)
    print(name, ": choices", len(combos) ** 3, "; instances with incomplete lists tested", tested, "; unsolvable", len(uns), "%.0f s" % (time.time() - t))
    for row in uns:
        ch = [[int(v) for v in row[3 * s:3 * s + 3]] for s in range(3)]; cut = [[int(v) for v in row[9 + 3 * s:12 + 3 * s]] for s in range(3)]
        lists = [[[ch[(s + 1) % 3].index(e) for e in I[s][ch[s][i]][:cut[s][i]]] for i in range(3)] for s in range(3)]
        ent = sum(sum(c) for c in cut)
        which = [k for k in range(24) if iso3(lists, CL[k])]
        print("   men", ch[0], "women", ch[1], "dogs", ch[2], "cut lengths", cut, "entries", ent, "minimal:", minimal(lists), "; isomorphic to cores", which,
              "; number of isomorphisms to it:", [len(iso3(lists, CL[k])) for k in which])
print("core 0 and core 5 isomorphic:", bool(iso3(CL[0], CL[5])), "; core 5 and core 14:", bool(iso3(CL[5], CL[14])), "; core 0 and core 14:", bool(iso3(CL[0], CL[14])))
