"""The pruned search of sr_core.py in plain Python (no compiler), men first.
Usage: python run_plain_python.py <instance file>"""
import sys, time
from sr_core import read_instance, ranks_of, search_families_py
lists, problems = read_instance(sys.argv[1])
assert not problems
R = ranks_of(lists)
n = len(lists[0])
t = time.time()
out, nodes = search_families_py(R[0].tolist(), R[1].tolist(), R[2].tolist(), n, 0)
print('plain Python, men first: weakly stable = %d, nodes = %d (%.0f s)' % (out[0], nodes, time.time() - t))
