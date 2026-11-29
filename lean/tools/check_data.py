"""Reads the three tables back out of Cyc3/Data.lean and compares them with the instance file.
usage: python check_data.py <instance_n14.txt> <Cyc3/Data.lean>"""
import sys, re, hashlib

L = {"man": [], "woman": [], "dog": []}
for line in open(sys.argv[1]):
    if line.startswith("#") or not line.strip():
        continue
    head, rest = line.split(":")
    L[head.split()[0]].append([int(t) for t in rest.split()])
text = open(sys.argv[2], encoding="utf-8").read()
ok = True
for name, key in (("menL", "man"), ("womenL", "woman"), ("dogsL", "dog")):
    body = re.search(r"def %s : List \(List \(Fin 14\)\) := \[(.*?)\]\]" % name, text, re.S).group(1) + "]"
    rows = [[int(t) for t in r.split(",")] for r in re.findall(r"\[([^\[\]]*)\]", body)]
    same = rows == L[key]
    ok = ok and same and len(rows) == 14 and all(sorted(r) == list(range(14)) for r in rows)
    print(name, "14 lists, each a permutation of 0..13, equal to the instance file:", same)
print("instance file SHA-256:", hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())
print("RESULT:", "Data.lean equals the instance file" if ok else "MISMATCH")
sys.exit(0 if ok else 1)
