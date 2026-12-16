"""Proposition K with a solver: finds all minimal systems of tops of the two instances of size 7 and writes the files
witnesses_*.txt that check_tops_n7.py reads. The formula says: there is a matching without a triple that blocks in every
instance beginning with the chosen tops. Each "no such matching" is asked of three solvers.
Usage: python -I tops_n7_solver.py       (a few seconds; needs python-sat)"""
import os
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, '..', '..')
SIDES = ('man', 'woman', 'dog'); n = 7; R = range(n); A = [(s, i) for s in range(3) for i in R]
CASES = [('I_7 (Table 1)', os.path.join(ROOT, 'verification_n7', 'instance_n7.txt'), 'witnesses_I7.txt'),
         ('second instance (Table 2)', os.path.join(ROOT, 'verification_v21', 'second_n7', 'instance_n7_core5.txt'),
          'witnesses_second.txt')]
x = lambda s, i, j: 1 + 49 * s + 7 * i + j            # i of side s has partner j
g = lambda s, i, j: 148 + 49 * s + 7 * i + j          # it is not certain that i prefers j to its partner
t = lambda s, i, k: 294 + 42 * s + 6 * i + k          # the top of i has at least k entries, k = 1..6


def read(path):
    L = {}
    for line in open(path, encoding='utf-8'):
        if line.strip() and not line.startswith('#'):
            a, b = line.split(':'); s, i = a.split(); L[SIDES.index(s), int(i)] = [int(v) for v in b.split()]
    return L


def clauses(L):
    C = []
    for s, i in A:
        C += [[x(s, i, j) for j in R], [x(s, j, i) for j in R]]
        C += [c for a in R for b in range(a) for c in ([-x(s, i, a), -x(s, i, b)], [-x(s, a, i), -x(s, b, i)])]
        C += [[-t(s, i, k), -g(s, i, L[s, i][k - 1])] + [x(s, i, y) for y in L[s, i][:k]] for k in range(1, n)]
    for m in R:
        for w in R:
            for d in R: C += [[-x(0, m, w), -x(1, w, d), x(2, d, m)], [g(0, m, w), g(1, w, d), g(2, d, m)]]
    return C


def main():
    for name, path, wit in CASES:
        L = read(path); C = clauses(L); sol = [Solver(v, bootstrap_with=C) for v in ('cadical153', 'glucose4', 'minisat22')]

        def matching(T, all_solvers=False):
            """None if every matching has a certainly blocking triple, else a matching without one."""
            S = [t(s, i, k) if k <= T[s, i] else -t(s, i, k) for s, i in A for k in range(1, n)]
            ans = [z.solve(assumptions=S) for z in (sol if all_solvers else sol[:1])]; assert len(set(ans)) == 1
            if not ans[0]: return None
            M = set(sol[0].get_model()); return [[next(j for j in R if x(s, i, j) in M) for i in R] for s in range(3)]

        v = lambda a, k: 6 * A.index(a) + k
        H = Solver('glucose4', bootstrap_with=[[-v(a, k), v(a, k - 1)] for a in A for k in range(2, n)]); mins = []; fails = []
        while H.solve():
            M = set(H.get_model()); T = {a: sum(v(a, k) in M for k in range(1, n)) for a in A}
            if matching(T) is None:
                for a in A:
                    while T[a] > 0:
                        T[a] -= 1
                        if matching(T) is not None: T[a] += 1; break
                assert matching(T, True) is None; mins.append(T); H.add_clause([-v(a, T[a]) for a in A if T[a]])
            else:
                for a in A:
                    while T[a] < n - 1:
                        T[a] += 1
                        if matching(T) is None: T[a] -= 1; break
                fails.append(T); H.add_clause([v(a, T[a] + 1) for a in A if T[a] < n - 1])
        print(name, '- minimal systems of tops:', len(mins))
        for T in mins: print('  total', sum(T.values()), 'lengths', [T[a] for a in A])
        rows = []
        for T in fails:
            M = matching(T); parts = []
            for a in A:
                if T[a] < n - 1:
                    top, rest = L[a][:T[a]], L[a][T[a]:]; p = M[a[0]][a[1]]
                    if p in rest: rest = [p] + [y for y in rest if y != p]
                    parts.append((a, f"{SIDES[a[0]]} {a[1]} {T[a]}: {' '.join(map(str, top + rest))}"))
            rows.append((len(parts), parts, M))
        rows.sort(key=lambda r: (r[0], [p[0] for p in r[1]]))
        with open(os.path.join(HERE, wit), 'w', encoding='utf-8', newline='\n') as f:
            f.write('# ' + name + ': shorter tops that do not force the conclusion. Each line: agent, length of the shortened top, a list\n'
                    '# beginning with it (all other lists as printed); women of the men 0..6; dogs of the women 0..6 in a weakly stable matching.\n')
            for _, parts, M in rows:
                f.write(', '.join(p[1] for p in parts) + ' ; ' + ' '.join(map(str, M[0])) + ' ; ' + ' '.join(map(str, M[1])) + '\n')
        print('  shorter choices with a weakly stable matching:', len(rows), '->', wit)


if __name__ == '__main__':
    main()
