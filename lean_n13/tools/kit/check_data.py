"""Reads the three tables back out of <NS>/Data.lean and compares them with the instance file.
The size n is the number of "man" lines of the instance file.  Standalone: uses only the standard library.
usage: python check_data.py <instance file> <Data.lean>"""
import sys, re, hashlib


def parse_instance(path):
    """Lines 'man i: ...', 'woman i: ...', 'dog i: ...' (i counted from 0, in order); '#' starts a comment."""
    L = {"man": [], "woman": [], "dog": []}
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        head, rest = line.split(":")
        side, idx = head.split()
        assert int(idx) == len(L[side]), "lines out of order: " + line
        L[side].append([int(t) for t in rest.split()])
    n = len(L["man"])
    for k in L:
        assert len(L[k]) == n and all(sorted(l) == list(range(n)) for l in L[k]), "not %d complete lists: %s" % (n, k)
    return n, L


if __name__ == "__main__":
    n, L = parse_instance(sys.argv[1])
    text = open(sys.argv[2], encoding="utf-8").read()
    ok = True
    for name, key in (("menL", "man"), ("womenL", "woman"), ("dogsL", "dog")):
        m = re.search(r"def %s : List \(List \(Fin (\d+)\)\) := \[(.*?)\]\]" % name, text, re.S)
        rows = [[int(t) for t in r.split(",")] for r in re.findall(r"\[([^\[\]]*)\]", m.group(2) + "]")]
        same = rows == L[key] and int(m.group(1)) == n
        ok = ok and same and len(rows) == n and all(sorted(r) == list(range(n)) for r in rows)
        print(name, "%d lists over Fin %s, each a permutation of 0..%d, equal to the instance file:"
              % (len(rows), m.group(1), n - 1), same)
    print("instance file SHA-256:", hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())
    print("RESULT:", "Data.lean equals the instance file" if ok else "MISMATCH")
    sys.exit(0 if ok else 1)
