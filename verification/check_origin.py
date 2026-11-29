# How is a smaller instance related to a larger one?  No solver.
# Usage: python check_origin.py <larger instance> <smaller instance>
#
# Both files give the names of their agents in Lerner's notation (header lines "# men:", "# women:", "# dogs:").
# The program checks that
#   1. the agents of the smaller instance are those of the larger one without one man, one woman and one dog;
#   2. every list of both instances begins with the INHERITED TOP: the top that Lerner's structure of size 20
#      (controls/lerner_n20_structure.txt) prescribes for that agent, restricted to the agents present;
# and it counts the lists of the smaller instance that are exactly the list of the larger instance with the
# deleted agent taken out.  If all are, the smaller instance is a PLAIN DELETION of the larger one; if not, it
# was obtained by deleting the three agents and putting the agents below the inherited tops in another order.
import sys, os
from check_instance import read

here = os.path.dirname(os.path.abspath(__file__))


def names(path):
    out = []
    for line in open(path):
        for tag in ("# men:", "# women:", "# dogs:"):
            if line.startswith(tag):
                out.append(line[len(tag):].split())
    assert len(out) == 3, "no names in " + path
    return out


def by_name(path, complete=True):
    L, n = read(path, complete)
    N = names(path)
    assert all(len(N[s]) == n and len(set(N[s])) == n for s in range(3))
    return [{N[s][i]: [N[(s + 1) % 3][v] for v in L[s][i]] for i in range(n)} for s in range(3)], N, n


lerner, LN, _ = by_name(os.path.join(here, "controls", "lerner_n20_structure.txt"), complete=False)
big, BN, n = by_name(sys.argv[1])
small, SN, m = by_name(sys.argv[2])
assert m == n - 1, "the second instance must be smaller by one"
deleted = []
for s in range(3):
    gone = [a for a in BN[s] if a not in SN[s]]
    assert len(gone) == 1 and [a for a in BN[s] if a != gone[0]] == SN[s], "agents do not correspond"
    deleted.append(gone[0])
for inst, N in ((big, BN), (small, SN)):
    for s in range(3):
        present = set(N[(s + 1) % 3])
        for a in N[s]:
            top = [u for u in lerner[s][a] if u in present]
            assert inst[s][a][:len(top)] == top, "a list does not begin with the inherited top"
same = sum(1 for s in range(3) for a in SN[s] if small[s][a] == [u for u in big[s][a] if u != deleted[(s + 1) % 3]])
print("size %d -> %d: the smaller instance has the agents of the larger one without man %s, woman %s, dog %s"
      % (n, m, deleted[0], deleted[1], deleted[2]))
print("  every list of both instances begins with the top inherited from Lerner's structure")
if same == 3 * m:
    print("  PLAIN DELETION: all %d lists of the smaller instance are the lists of the larger one with the deleted "
          "agent taken out" % (3 * m))
else:
    print("  NOT a plain deletion: %d of the %d lists of the smaller instance are the lists of the larger one with "
          "the deleted agent taken out; %d differ (below the inherited top)" % (same, 3 * m, 3 * m - same))
