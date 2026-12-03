"""Full recheck of the size-5 classes not in the sample: runs cert_check2.check on every certificate named in
a list file and appends one JSON line per class. Classes already present in the output file are skipped, so
the run can be restarted. Usage: python run_rest.py <list file> <out.jsonl> [solver] [budget]"""
import sys, json, os
import cert_check2 as C

lst, out = sys.argv[1], sys.argv[2]
solver = sys.argv[3] if len(sys.argv) > 3 else "maplechrono"
budget = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
done = set()
if os.path.exists(out):
    for line in open(out):
        try:
            done.add(json.loads(line)["file"])
        except Exception:
            pass
paths = [l.strip() for l in open(lst) if l.strip()]
with open(out, "a") as fh:
    for p in paths:
        if p.replace("\\", "/").split("/")[-1] in done:
            continue
        r = C.check(p, solver, budget)
        r.pop("instance") if r["result"] == "UNSAT" else None
        fh.write(json.dumps(r) + "\n"); fh.flush()
        print("%-18s matchings=%4d own nodes=%3d -> %s (%.1f s)" % (r["file"], r["matchings"], r["nodes"], r["result"], r["seconds"]), flush=True)
print("LIST DONE", flush=True)
