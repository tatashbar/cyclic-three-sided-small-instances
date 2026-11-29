"""Compares the lists in the Lean files with the files of the verification folder.  No Lean needed.
usage (in the folder lean):  python tools/check_lists.py
Cyc3/Data.lean must hold the 42 lists of ../verification/instance_n14.txt, and Cyc3/Tops.lean the 42 tops of
../verification/structure_n14.txt."""
import os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.dirname(here)
ver = os.path.join(os.path.dirname(lean), "verification")


def rows(path):
    L = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path):
        if line.startswith("#") or ":" not in line:
            continue
        head, rest = line.split(":")
        kind, idx = head.split()
        L[kind][int(idx)] = [int(t) for t in rest.split()]
    return {k: [L[k][i] for i in range(14)] for k in L}


def lean_table(text, name):
    body = re.search(r"def %s : List \(List \(Fin 14\)\) := \[(.*?)\]\]" % name, text, re.S).group(1) + "]"
    return [[int(t) for t in r.split(",") if t.strip()] for r in re.findall(r"\[([^\[\]]*)\]", body)]


ok = True
for lean_file, data_file, tables in (("Data.lean", "instance_n14.txt", (("menL", "man"), ("womenL", "woman"), ("dogsL", "dog"))),
                                     ("Tops.lean", "structure_n14.txt", (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")))):
    text = open(os.path.join(lean, "Cyc3", lean_file), encoding="utf-8").read()
    L = rows(os.path.join(ver, data_file))
    for name, key in tables:
        same = lean_table(text, name) == L[key]
        ok = ok and same
        print("Cyc3/%s, %s: equal to the %s lists of verification/%s: %s" % (lean_file, name, key, data_file, same))
print("RESULT:", "the Lean files hold the lists of the verification folder" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
