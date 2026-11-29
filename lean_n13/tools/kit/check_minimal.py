"""Local minimality of a structure file: for every non-empty top, the same tops with that one top shortened by
its last entry admit a completion of the lists with a weakly stable matching.  For each such top the script
takes a satisfying assignment of the formula from a SAT solver, reads the matching off it, completes every
list (top, then the present partner if it is not on the top, then the other agents in increasing order) and
checks DIRECTLY, by the definition, that no triple blocks the matching in the completed instance.  So a line
'weakly stable completion found' does not rest on the solver or on the formula.
usage: python check_minimal.py <structure file>"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cyc3kit as K


def parse(path):
    L = {"man": [], "woman": [], "dog": []}
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        head, rest = line.split(":")
        L[head.split()[0]].append([int(t) for t in rest.split()])
    return len(L["man"]), L


def model(n, T):
    from pysat.solvers import Solver
    F = K.formula(n, T)
    with Solver(name="glucose4", bootstrap_with=[[K.to_dimacs(l) for l in c] for c in F]) as s:
        if not s.solve():
            return None
        pos = {x - 1 for x in s.get_model() if x > 0}
    sigma = [next(w for w in range(n) if n * m + w in pos) for m in range(n)]
    tau = [next(d for d in range(n) if n * n + n * w + d in pos) for w in range(n)]
    return sigma, tau


def complete(n, top, partner):
    l = list(top)
    if partner not in l:
        l.append(partner)
    return l + [v for v in range(n) if v not in l]


def weakly_stable(n, M, W, D, sigma, tau):
    assert sorted(sigma) == list(range(n)) and sorted(tau) == list(range(n))
    man_of = [None] * n
    for m in range(n):
        man_of[tau[sigma[m]]] = m
    for m in range(n):
        for w in range(n):
            if M[m].index(w) < M[m].index(sigma[m]):
                for d in range(n):
                    if W[w].index(d) < W[w].index(tau[w]) and D[d].index(m) < D[d].index(man_of[d]):
                        return False
    return True


if __name__ == "__main__":
    n, T = parse(sys.argv[1])
    print("size", n, "|", sum(len(l) for k in T for l in T[k]), "entries | formula of the tops as given satisfiable:",
          K.satisfiable(K.formula(n, T)))
    done = bad = 0
    for side in ("man", "woman", "dog"):
        for i in range(n):
            if not T[side][i]:
                print("%s %d: empty top, nothing to shorten" % (side, i))
                continue
            S = {k: [list(l) for l in T[k]] for k in T}
            S[side][i] = S[side][i][:-1]
            r = model(n, S)
            if r is None:
                bad += 1
                print("%s %d: top can be shortened by one entry (formula still unsatisfiable)" % (side, i))
                continue
            sigma, tau = r
            man_of = [None] * n
            for m in range(n):
                man_of[tau[sigma[m]]] = m
            M = [complete(n, S["man"][m], sigma[m]) for m in range(n)]
            W = [complete(n, S["woman"][w], tau[w]) for w in range(n)]
            D = [complete(n, S["dog"][d], man_of[d]) for d in range(n)]
            assert all(M[a][:len(S["man"][a])] == S["man"][a] and W[a][:len(S["woman"][a])] == S["woman"][a]
                       and D[a][:len(S["dog"][a])] == S["dog"][a] for a in range(n))
            ok = weakly_stable(n, M, W, D, sigma, tau)
            done += ok
            bad += not ok
            print("%s %d: shortened to %d entries: weakly stable completion %s" %
                  (side, i, len(S[side][i]), "found (checked by the definition)" if ok else "NOT confirmed"))
    print("RESULT: %d non-empty tops, each shortened by one entry admits a weakly stable completion: %s"
          % (done + bad, bad == 0))
    sys.exit(0 if bad == 0 else 1)
