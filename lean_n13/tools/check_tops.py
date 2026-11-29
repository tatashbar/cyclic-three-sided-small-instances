"""Reads the tops back out of <NS>/Tops.lean and compares them with a structure file
(lines 'man i: ...', 'woman i: ...', 'dog i: ...', agents by number, best first; an empty top is an empty line
after the colon; '#' starts a comment).  With an instance file as third argument it also checks that every top
is a beginning of the corresponding list of the instance.  Standalone: uses only the standard library.
usage: python check_tops.py <structure file> <Tops.lean> [<instance file>]"""
import sys, re, hashlib


def parse(path):
    L = {"man": [], "woman": [], "dog": []}
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        head, rest = line.split(":")
        side, idx = head.split()
        assert int(idx) == len(L[side]), "lines out of order: " + line
        L[side].append([int(t) for t in rest.split()])
    n = len(L["man"])
    assert len(L["woman"]) == n and len(L["dog"]) == n
    for k in L:
        assert all(len(set(l)) == len(l) and all(0 <= v < n for v in l) for l in L[k]), k
    return n, L


if __name__ == "__main__":
    n, T = parse(sys.argv[1])
    text = open(sys.argv[2], encoding="utf-8").read()
    ok = True
    for name, key in (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")):
        m = re.search(r"def %s : List \(List \(Fin (\d+)\)\) := \[(.*?)\]\]" % name, text, re.S)
        rows = [[int(t) for t in r.split(",") if t.strip()] for r in re.findall(r"\[([^\[\]]*)\]", m.group(2) + "]")]
        same = rows == T[key] and int(m.group(1)) == n and len(rows) == n
        ok = ok and same
        print(name, "%d tops over Fin %s, %d entries, equal to the structure file:"
              % (len(rows), m.group(1), sum(len(r) for r in rows)), same)
    total = sum(len(l) for k in T for l in T[k])
    triples = sum(1 for a in range(n) for w in T["man"][a] for d in T["woman"][w] if a in T["dog"][d])
    print("structure file: size %d, %d entries of %d, %d triples (m, w, d) with w on the top of m, d on the top "
          "of w, m on the top of d" % (n, total, 3 * n * n, triples))
    if len(sys.argv) > 3:
        n2, L = parse(sys.argv[3])
        pre = n2 == n and all(sorted(l) == list(range(n)) for k in L for l in L[k]) and \
            all(L[k][i][:len(T[k][i])] == T[k][i] for k in T for i in range(n))
        ok = ok and pre
        print("every top is a beginning of the list of the instance file:", pre)
        print("instance file SHA-256:", hashlib.sha256(open(sys.argv[3], "rb").read()).hexdigest())
    print("structure file SHA-256:", hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())
    print("RESULT:", "Tops.lean equals the structure file" if ok else "MISMATCH")
    sys.exit(0 if ok else 1)
