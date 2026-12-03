"""Adding a triple. From an instance of size n make one of size n+1: a new man, woman and dog
(index n) who rank each other first (the rest of their lists in index order), and whom every old
agent ranks last. Claim tested: if the old instance has no weakly stable matching, neither has
the new one. Proof: Proposition F of the note. Usage: python run_padding.py <instance file>"""
import sys, time
from sr_core import read_instance, ranks_of, search_families
from sr_sat import sat_status, sat_count

def pad(lists):
    n = len(lists[0])
    return [[l + [n] for l in side] + [[n] + list(range(n))] for side in lists]

lists, pr = read_instance(sys.argv[1]); assert not pr
cur = lists
for step in range(2):
    cur = pad(cur)
    n = len(cur[0])
    res, nv, nc = sat_status(cur)
    print("size %d (padded): clause encoding %d variables, %d clauses; %s" % (n, nv, nc, ", ".join("%s %s" % (k, "SAT" if v else "UNSAT") for k, v in res.items())), flush=True)
    if n == 8:
        R = ranks_of(cur); t = time.time()
        out, nodes = search_families(R[0], R[1], R[2], n, 0)
        print("size 8: family-by-family search over all (8!)^2 matchings: weakly stable = %d, nodes = %d (%.0f s)" % (out[0], nodes, time.time() - t), flush=True)
# control: padding a solvable instance (man 0's first two entries swapped: 187 stable matchings) keeps exactly its stable matchings
ctl = [[list(l) for l in side] for side in lists]
ctl[0][0][0], ctl[0][0][1] = ctl[0][0][1], ctl[0][0][0]
print("control: solvable variant has %d weakly stable matchings; padded to size 8: %d" % (sat_count(ctl), sat_count(pad(ctl))))
