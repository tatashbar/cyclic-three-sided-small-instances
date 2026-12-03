"""Second reading: controls for my size-5 checker (cert_check2.py) on a few certificates.
(a) Keep only the first half of the matchings: the formula must become satisfiable (if not, it is reported), and
    the instance found is re-tested from the definition inside cert_check2 (class, and blocks every kept matching).
(b) Drop ONE matching i: if an instance is found that blocks all the others, then, the certificate being right,
    matching i itself must be weakly stable in that instance. Tested from the definition.
Usage: python controls5.py file1.cert.json [...]"""
import sys, json, random
import cert_check2 as C

rng = random.Random(5)
for path in sys.argv[1:]:
    D = json.load(open(path)); MS = D["matchings"]; n = D["n"]
    half = tuple(range(len(MS) // 2, len(MS)))
    r = C.check(path, "maplechrono", 20000, skip=half)
    line = "%s: %d matchings; first half only -> %s" % (r["file"], len(MS), r["result"])
    needed = 0; consistent = 0; tried = 0
    for i in rng.sample(range(len(MS)), 12):
        r = C.check(path, "maplechrono", 20000, skip=(i,))
        tried += 1
        if r["result"] == "SAT":
            needed += 1
            consistent += C.weakly_stable(r["instance"], MS[i], n)
    print(line + "; one matching dropped (12 tries): satisfiable in %d, and in %d of these the dropped matching is "
          "weakly stable in the instance found" % (needed, consistent), flush=True)
