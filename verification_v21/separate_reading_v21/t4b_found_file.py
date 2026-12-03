"""Is the instance recorded by the search (a JSON file with keys "side,index") the instance of the text file?
Usage: python t4b_found_file.py FOUND_JSON INSTANCE_FILE"""
import sys, json, os
from own_cyc3 import read_instance
d = json.load(open(sys.argv[1])); J = read_instance(sys.argv[2]); n = len(J[0])
print("%s equals %s:" % (os.path.basename(sys.argv[1]), os.path.basename(sys.argv[2])), all(d["%d,%d" % (s, i)] == J[s][i] for s in range(3) for i in range(n)))
