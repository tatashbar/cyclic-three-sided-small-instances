"""Writes Cyc3/Tops.lean from the structure file (the prescribed tops of the lists, names turned into indices),
or compares an existing Cyc3/Tops.lean with it.
usage: python make_tops.py <structure_n14.txt> <instance_n14.txt> <Cyc3/Tops.lean> [check]"""
import sys, re, hashlib


def parse_structure(path):
    """The name of every agent is taken from the file itself: 'man 4 = a1 : 1 > e1 > ...'."""
    names = {"man": {}, "woman": {}, "dog": {}}
    rows = {"man": {}, "woman": {}, "dog": {}}
    for line in open(path, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        m = re.match(r"(man|woman|dog)\s+(\d+)\s*=\s*(\S+)\s*:\s*(.*)$", line.strip())
        assert m, line
        side, idx, name, rest = m.group(1), int(m.group(2)), m.group(3), m.group(4).strip()
        assert name not in names[side] and idx not in rows[side]
        names[side][name] = idx
        rows[side][idx] = [] if rest.startswith("(") else [t.strip() for t in rest.split(">")]
    nxt = {"man": "woman", "woman": "dog", "dog": "man"}
    out = {}
    for side in rows:
        assert sorted(rows[side]) == list(range(14)) and len(names[side]) == 14
        out[side] = []
        for i in range(14):
            l = [names[nxt[side]][t] for t in rows[side][i]]
            assert len(set(l)) == len(l)
            out[side].append(l)
    return out


def parse_instance(path):
    L = {"man": [], "woman": [], "dog": []}
    for line in open(path):
        if line.startswith("#") or not line.strip():
            continue
        head, rest = line.split(":")
        L[head.split()[0]].append([int(t) for t in rest.split()])
    return L


if __name__ == "__main__":
    T = parse_structure(sys.argv[1])
    L = parse_instance(sys.argv[2])
    total = sum(len(l) for s in T for l in T[s])
    prefix = all(L[s][i][:len(T[s][i])] == T[s][i] for s in T for i in range(14))
    triples = sum(1 for m in range(14) for w in T["man"][m] for d in T["woman"][w] if m in T["dog"][d])
    print("prescribed entries:", total, "| every top is a prefix of the list of the instance:", prefix,
          "| triples (m, w, d) with w in top(m), d in top(w), m in top(d):", triples)
    assert prefix
    sha = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()
    if len(sys.argv) > 4 and sys.argv[4] == "check":
        text = open(sys.argv[3], encoding="utf-8").read()
        ok = True
        for name, key in (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")):
            body = re.search(r"def %s : List \(List \(Fin 14\)\) := \[\n(.*?)\n\n" % name, text, re.S).group(1)
            rows = [[int(t) for t in r.split(",") if t.strip()] for r in re.findall(r"\[([^\[\]]*)\]", body)]
            same = rows == T[key]
            ok = ok and same
            print(name, "equal to the structure file:", same)
        print("structure file SHA-256:", sha)
        print("RESULT:", "Tops.lean equals the structure file" if ok else "MISMATCH")
        sys.exit(0 if ok else 1)
    out = ["/-", "The prescribed tops: for every agent the beginning of its list that the proof uses (%d entries in all)." % total,
           "Row i of `menT` is the top of man i (women, best first); `womenT`: women over dogs; `dogsT`: dogs over men.",
           "Written by `tools/make_tops.py` from `structure_n14.txt` (SHA-256 " + sha + "),",
           "agents' names replaced by their numbers.", "-/", "namespace Cyc3", ""]
    for name, key in (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")):
        out.append("def %s : List (List (Fin 14)) := [" % name)
        out.append(",\n".join("  [" + ", ".join("%d" % v for v in l) + "]" for l in T[key]) + "]")
        out.append("")
    out.append("end Cyc3")
    open(sys.argv[3], "w", newline="\n").write("\n".join(out) + "\n")
    print("written", sys.argv[3])
