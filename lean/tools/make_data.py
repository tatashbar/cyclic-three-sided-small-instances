"""Writes Cyc3/Data.lean from the instance file (the 42 lists, copied by machine).
usage: python make_data.py <instance_n14.txt> <Cyc3/Data.lean>"""
import sys, hashlib
src, dst = sys.argv[1], sys.argv[2]
L = {"man": [], "woman": [], "dog": []}
for line in open(src):
    if line.startswith("#") or not line.strip():
        continue
    head, rest = line.split(":")
    L[head.split()[0]].append([int(t) for t in rest.split()])
for k in L:
    assert len(L[k]) == 14 and all(sorted(l) == list(range(14)) for l in L[k])
sha = hashlib.sha256(open(src, "rb").read()).hexdigest()
out = ["/-", "The instance: 14 men, 14 women, 14 dogs, agents numbered 0..13 on each side.",
       "Row i of `menL` is the list of man i over the women, best first; `womenL`: women over dogs;",
       "`dogsL`: dogs over men.  Copied by `tools/make_data.py` from `instance_n14.txt`",
       "(SHA-256 " + sha + ").", "-/", "namespace Cyc3", ""]
for name, key in (("menL", "man"), ("womenL", "woman"), ("dogsL", "dog")):
    out.append("def %s : List (List (Fin 14)) := [" % name)
    out.append(",\n".join("  [" + ", ".join("%d" % v for v in l) + "]" for l in L[key]) + "]")
    out.append("")
out.append("end Cyc3")
open(dst, "w", newline="\n").write("\n".join(out) + "\n")
print("written", dst, "from", sha[:8])
