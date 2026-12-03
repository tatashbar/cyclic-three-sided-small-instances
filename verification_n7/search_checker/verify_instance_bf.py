"""Exhaustive check, independent of the SAT engine: does a complete instance have a weakly stable matching?

Input: JSON {"s,i": list best first} with s = 0 men (rank women), 1 women (rank dogs), 2 dogs (rank men).
Tries every matching: man m with woman pw[m], woman w with dog pd[w] ((n!)^2 matchings), and for each
looks for a triple (m, w, d) whose three members all strictly prefer each other to their partners.
Prints the number of weakly stable matchings (0 = no weakly stable matching) and, as a sanity output,
the least number of blocking triples over all matchings.
"""
import sys, json, itertools, time
import numpy as np
from numba import njit

def load(path):
    L = json.load(open(path))
    n = int(round((len(L) / 3)))
    R = np.zeros((3, n, n), np.int64)          # R[s, i, x] = rank (0 best) of x in list of agent (s, i)
    for k, lst in L.items():
        s, i = map(int, k.split(','))
        assert sorted(lst) == list(range(n)), (k, lst)
        for r, x in enumerate(lst): R[s, i, x] = r
    return n, R

@njit(cache=True)
def count_blocking(R, n, wm, dw, md):
    c = 0
    for m in range(n):
        for w in range(n):
            if R[0, m, w] >= R[0, m, wm[m]]: continue
            for d in range(n):
                if R[1, w, d] < R[1, w, dw[w]] and R[2, d, m] < R[2, d, md[d]]:
                    c += 1
    return c

@njit(cache=True)
def sweep(R, n, PW):
    stable = 0; least = 10 ** 9
    wm = np.empty(n, np.int64); dw = np.empty(n, np.int64); md = np.empty(n, np.int64)
    for a in range(PW.shape[0]):
        for m in range(n): wm[m] = PW[a, m]
        for b in range(PW.shape[0]):
            for w in range(n): dw[w] = PW[b, w]
            for m in range(n): md[dw[wm[m]]] = m
            c = count_blocking(R, n, wm, dw, md)
            if c == 0: stable += 1
            if c < least: least = c
    return stable, least

if __name__ == '__main__':
    n, R = load(sys.argv[1])
    PW = np.array(list(itertools.permutations(range(n))), np.int64)
    t = time.time()
    st, least = sweep(R, n, PW)
    print(f'{sys.argv[1]}: n={n} matchings={len(PW)**2} weakly_stable={st} least_blocking_triples={least} {time.time()-t:.0f}s')
