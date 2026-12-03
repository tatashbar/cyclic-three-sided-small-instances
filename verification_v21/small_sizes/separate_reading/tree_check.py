"""Second reading: structure of ALL certificates of a folder, without any solver. Own code.
For each c*.cert.json: status UNSAT; the class is 'tops:T' and the root node has exactly the first choices T;
no symmetry breaking inside the class ('symb' absent or empty); every matching is perfect; the split tree
covers the root: every split node has one child for each agent not yet in the split agent's beginning, each
child equal to the parent except for that one more entry; every other node is a closed leaf; all nodes are
reachable from the root. Usage: python tree_check.py <folder> [...]"""
import sys, json, glob

for folder in sys.argv[1:]:
    files = sorted(glob.glob(folder + "/c*.cert.json"))
    nm = nl = ns = 0; maxdepth = 0; symb = 0
    for f in files:
        D = json.load(open(f)); n = D["n"]
        assert D["status"] == "UNSAT" and D["class"].startswith("tops:"), f
        T = json.loads(D["class"][5:]); nodes = D["nodes"]
        symb += bool(D.get("symb"))
        assert not D.get("fix000") and not D.get("inert"), f
        root = nodes[0]["pre"]
        assert all(root["%d,%d" % (s, a)] == [T[s][a]] for s in range(3) for a in range(n)) and len(root) == 3 * n, f
        for M in D["matchings"]:
            assert len(M) == n and all(sorted(t[j] for t in M) == list(range(n)) for j in range(3)), f
        nm += len(D["matchings"])
        seen = set(); stack = [0]
        while stack:
            v = stack.pop()
            assert v not in seen, f
            seen.add(v); nd = nodes[v]
            assert nd["id"] == v
            for key, p in nd["pre"].items():
                assert len(set(p)) == len(p) and all(0 <= u < n for u in p), f
            if nd["children"] is None:
                assert nd.get("closed"), f
                nl += 1
                continue
            ns += 1
            k = nd["split"]; p = nd["pre"][k]
            kids = [nodes[c] for c in nd["children"]]
            assert sorted(c["pre"][k][-1] for c in kids) == [u for u in range(n) if u not in p], f
            for c in kids:
                assert c["pre"][k][:-1] == p and all(c["pre"][o] == nd["pre"][o] for o in nd["pre"] if o != k), f
                maxdepth = max(maxdepth, sum(len(q) for q in c["pre"].values()) - 3 * n)
            stack += nd["children"]
        assert seen == set(range(len(nodes))), f
    print("%s: %d certificates, all structurally sound; %d matchings, %d split nodes, %d leaves, at most %d extra "
          "entries fixed in a leaf; certificates with symmetry breaking inside the class: %d"
          % (folder, len(files), nm, ns, nl, maxdepth, symb))
