"""Writes the tops of <NS>/Tops.lean as a plain structure file (agents by number), in the format of the size-14
structure file: comment lines, then 'man i: ...', 'woman i: ...', 'dog i: ...'.  The names of the agents are
copied from the comment line '# agents: men ... | women ... | dogs ...' of the instance file when it has one.
usage: python make_structure.py <Tops.lean> <instance file> <structure file to write>"""
import sys, re

text = open(sys.argv[1], encoding="utf-8").read()
T = {}
for name, key in (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")):
    m = re.search(r"def %s : List \(List \(Fin (\d+)\)\) := \[(.*?)\]\]" % name, text, re.S)
    n = int(m.group(1))
    T[key] = [[int(t) for t in r.split(",") if t.strip()] for r in re.findall(r"\[([^\[\]]*)\]", m.group(2) + "]")]
    assert len(T[key]) == n
total = sum(len(l) for k in T for l in T[k])
out = ["# Structure of size %d: only the TOP of each list is prescribed (best first); the other agents of the next side" % n,
       "# follow below it in any order.  %d prescribed entries of %d.  Statement: no instance obtained by completing"
       % (total, 3 * n * n),
       "# these lists has a weakly stable matching.  The tops are initial segments of the lists of the size-%d instance." % n]
for line in open(sys.argv[2], encoding="utf-8"):
    m = re.match(r"#\s*agents:\s*men (.*?)\s*\|\s*women (.*?)\s*\|\s*dogs (.*?)\s*$", line)
    if m:
        assert all(len(g.split()) == n for g in m.groups())
        out += ["# men:   " + m.group(1), "# women: " + m.group(2), "# dogs:  " + m.group(3)]
for key in ("man", "woman", "dog"):
    for i, l in enumerate(T[key]):
        out.append(("%s %d: " % (key, i) + " ".join(str(v) for v in l)).rstrip() if l else "%s %d:" % (key, i))
open(sys.argv[3], "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
print("written", sys.argv[3], ":", total, "entries")
