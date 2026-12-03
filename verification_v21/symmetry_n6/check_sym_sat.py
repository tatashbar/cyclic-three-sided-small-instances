"""Second, separately written check of a closed symmetric class (independent of sym_engine.py's encoding).

Formula: one-hot positions p[a][x][k] (agent a puts agent x of the next side at place k) for EVERY agent a,
with the class symmetry imposed as equalities between position variables of an agent and of its image;
the normal form of (S4) of Section 4 of the paper written as position facts; and for every recorded matching mu the clause
"mu is blocked": OR over triples (m,w,d) of an atom that implies (m puts w before his partner) etc.
'x before y for a' is implied clause by clause: atom -> for every k, (y at k -> x at some place < k).
Solved by Glucose 4.1 (the engine uses CaDiCaL). UNSAT = every normalised class instance has one of the
recorded matchings weakly stable.
Usage: python check_sym_sat.py CLASS matchings.json [drop] [tops=JSON]   (cnf=FILE: write DIMACS, do not solve; drop = number of matchings to omit:
control; tops (class R only) = first-choice function t: man i's first woman is t(i), and by the class symmetry
woman i's first dog and dog i's first man are t(i) too; with tops the normalisation is not imposed)"""
import sys, json, itertools
from pysat.solvers import Glucose4
CL = sys.argv[1]; REC = json.load(open(sys.argv[2])); drop = 0; TOPS = None; CNF = None
for _a in sys.argv[3:]:
    if _a.startswith('tops='): TOPS = json.loads(_a[5:])
    elif _a.startswith('cnf='): CNF = _a[4:]          # write the formula as DIMACS instead of solving
    else: drop = int(_a)
if drop: REC = REC[:-drop]
n = 6
nv = [0]
def new():
    nv[0] += 1; return nv[0]
p = {}
for s in range(3):
    for i in range(n):
        for x in range(n):
            for k in range(n):
                p[(s, i, x, k)] = new()
S = Glucose4(); ncl = [0]; ALL = []
def add(c):
    ncl[0] += 1
    if CNF: ALL.append(list(c))
    else: S.add_clause(c)
for s in range(3):
    for i in range(n):
        for x in range(n):
            add([p[(s, i, x, k)] for k in range(n)])
            for k, l in itertools.combinations(range(n), 2): add([-p[(s, i, x, k)], -p[(s, i, x, l)]])
        for k in range(n):
            add([p[(s, i, x, k)] for x in range(n)])
            for x, y in itertools.combinations(range(n), 2): add([-p[(s, i, x, k)], -p[(s, i, y, k)]])
# symmetry: agent (s,i) has list g(list of preimage)
def eq(a, b): add([-a, b]); add([a, -b])
if CL in ('C2', 'C3'):
    st = 3 if CL == 'C2' else 2
    for s in range(3):
        for i in range(n):
            for x in range(n):
                for k in range(n):
                    eq(p[(s, i, x, k)], p[(s, (i + st) % n, (x + st) % n, k)])
elif CL == 'R':
    for i in range(n):
        for x in range(n):
            for k in range(n):
                eq(p[(0, i, x, k)], p[(1, i, x, k)]); eq(p[(0, i, x, k)], p[(2, i, x, k)])
# normal form ((S4) of Section 4 of the paper), as position facts
def before(s, i, x, y):   # clauses forcing x before y in agent (s,i)'s list
    for k in range(n):
        add([-p[(s, i, y, k)]] + [p[(s, i, x, j)] for j in range(k)])
if CL in ('C2', 'C3'):
    add([p[(1, 0, 0, 0)]]); add([p[(2, 0, 0, 0)]])           # woman 0's first dog 0; dog 0's first man 0
    for s in range(3):                                          # man 0 (side 0), woman 0, dog 0
        if CL == 'C3':
            for y in (3, 5): before(s, 0, 1, y)
        else:
            for y in (2, 4, 5): before(s, 0, 1, y)
            before(s, 0, 2, 5)
elif CL == 'R' and TOPS is None:
    for y in range(1, 5): before(0, 0, y, y + 1)
if TOPS is not None:
    assert CL == 'R'
    for i in range(n): add([p[(0, i, TOPS[i], 0)]])
# blocked clauses
atoms = {}
def atom(s, i, x, y):     # literal implying "agent (s,i) puts x before y"
    key = (s, i, x, y)
    if key not in atoms:
        a = new(); atoms[key] = a
        for k in range(n):
            add([-a, -p[(s, i, y, k)]] + [p[(s, i, x, j)] for j in range(k)])
    return atoms[key]
trip = {}
for mu in REC:
    pw = {}; pd = {}; pm = {}
    for (m, w, d) in mu: pw[m] = w; pd[w] = d; pm[d] = m
    assert sorted(pw) == list(range(n)) and sorted(pd) == list(range(n)) and sorted(pm) == list(range(n))
    cl = []
    for m in range(n):
        for w in range(n):
            if w == pw[m]: continue
            for d in range(n):
                if d == pd[w] or m == pm[d]: continue
                key = (m, w, d, pw[m], pd[w], pm[d])
                if key not in trip:
                    t = new(); trip[key] = t
                    add([-t, atom(0, m, w, pw[m])]); add([-t, atom(1, w, d, pd[w])]); add([-t, atom(2, d, m, pm[d])])
                cl.append(trip[key])
    add(cl)
if CNF:
    with open(CNF, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(ALL)))
        for c in ALL: f.write(' '.join(map(str, c)) + ' 0\n')
    print('wrote', CNF, nv[0], 'vars', len(ALL), 'clauses'); sys.exit(0)
r = S.solve()
print('class', CL, 'tops', TOPS, 'matchings', len(REC), 'vars', nv[0], 'clauses', ncl[0], '->', 'SAT (not closed)' if r else 'UNSAT (closed)')
