"""From an instance file to a Lean project with a kernel-checked proof that the instance has no weakly stable
matching.  The size n is read from the instance file; the Lean names are Cyc3N<n>.

usage: python pipeline.py prepare <instance file> <project folder> [--tops trim|full] [--solvers a,b:seed,...]
       python pipeline.py build   <project folder>
       python pipeline.py all     <instance file> <project folder> [...]

prepare: Lean sources from the templates, Data.lean from the instance file (compared again by check_data.py),
         Tops.lean, the formula as Lean computes it (tools/formula_from_lean.txt), Certificate.lean.
build:   lake clean, lake build (time, peak memory, output with the #print axioms lines), leanchecker,
         SHA-256 of all sources; everything is written to build_report.txt in the project folder.
Needs: elan/lake with the toolchain named below (TOOLCHAIN), python-sat, psutil (memory only).
"""
import sys, os, re, time, hashlib, shutil, subprocess

KIT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, KIT)
import cyc3kit as K
from check_data import parse_instance

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
TOOLCHAIN = "leanprover/lean4:v4.33.1"
SOURCES = ["Statement", "Structure", "Checker", "Encoding", "Main"]


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w", encoding="utf-8", newline="\n").write(text)


def lean_lists(name, n, rows):
    return ("def %s : List (List (Fin %d)) := [\n" % (name, n)
            + ",\n".join("  [" + ", ".join("%d" % v for v in l) + "]" for l in rows) + "]\n")


def run(cmd, cwd, log=None):
    """Runs a command; returns (exit code, output, seconds, peak memory of the process tree in MB or None)."""
    try:
        import psutil
    except ImportError:
        psutil = None
    t0 = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, shell=True)
    peak = 0
    out = []
    import threading
    th = threading.Thread(target=lambda: out.append(p.stdout.read()))
    th.start()
    while p.poll() is None:
        if psutil is not None:
            try:
                procs = [psutil.Process(p.pid)]
                procs += procs[0].children(recursive=True)
                tot = 0
                for q in procs:
                    try:
                        tot += q.memory_info().rss
                    except psutil.Error:
                        pass
                peak = max(peak, tot)
            except psutil.Error:
                pass
        time.sleep(0.5)
    th.join()
    text = out[0].decode("utf-8", "replace").replace("\r\n", "\n")
    return p.returncode, text, time.time() - t0, (peak / 2 ** 20 if psutil is not None else None)


def prepare(inst, proj, tops_mode, specs):
    n, L = parse_instance(inst)
    assert 6 * n * n <= 2048, "the checker's literal field has 11 bits (n <= 18)"
    ns = "Cyc3N%d" % n
    isha = sha(inst)
    iname = os.path.basename(inst)
    print("size", n, "| names", ns, "| instance file", iname, "SHA-256", isha, flush=True)
    sub = {"@NS@": ns, "@N@": str(n), "@NN@": str(n * n), "@2NN@": str(2 * n * n),
           "@FINS@": "[" + ", ".join(str(i) for i in range(n)) + "]"}

    def inst_template(name):
        text = open(os.path.join(KIT, "templates", name + ".in"), encoding="utf-8").read()
        for k, v in sub.items():
            text = text.replace(k, v)
        assert "@" not in text.replace("@decide", "").replace("@decide_eq_true_iff", ""), name
        return text

    write(os.path.join(proj, "lean-toolchain"), TOOLCHAIN + "\n")
    write(os.path.join(proj, "lakefile.toml"),
          'name = "%s"\ndefaultTargets = ["%s"]\n\n[[lean_lib]]\nname = "%s"\n' % (ns.lower(), ns, ns))
    write(os.path.join(proj, ns + ".lean"),
          "".join("import %s.%s\n" % (ns, s) for s in
                  ["Statement", "Structure", "Checker", "Encoding", "Certificate", "Main"]))
    for s in SOURCES:
        write(os.path.join(proj, ns, s + ".lean"), inst_template(s + ".lean"))
    write(os.path.join(proj, "tools", "Dump.lean"), inst_template("Dump.lean"))
    shutil.copy(os.path.join(KIT, "check_data.py"), os.path.join(proj, "tools", "check_data.py"))

    # the lists
    data = ("/-\nThe instance: %d men, %d women, %d dogs, agents numbered 0..%d on each side.\n"
            "Row i of `menL` is the list of man i over the women, best first; `womenL`: women over dogs;\n"
            "`dogsL`: dogs over men.  Copied by the kit (`pipeline.py`) from `%s`\n(SHA-256 %s).\n-/\nnamespace %s\n\n"
            % (n, n, n, n - 1, iname, isha, ns))
    data += "\n".join(lean_lists(nm, n, L[key]) for nm, key in (("menL", "man"), ("womenL", "woman"), ("dogsL", "dog")))
    data += "\nend %s\n" % ns
    dpath = os.path.join(proj, ns, "Data.lean")
    write(dpath, data)
    r = subprocess.run([sys.executable, os.path.join(proj, "tools", "check_data.py"), inst, dpath],
                       capture_output=True, text=True)
    print(r.stdout, end="", flush=True)
    assert r.returncode == 0, "Data.lean differs from the instance file"

    # the tops
    if tops_mode == "trim":
        T = K.trim_tops(n, L)
        how = ("Chosen by the kit (`cyc3kit.trim_tops`): for one list after the other (men, women, dogs; agents in\n"
               "order) the shortest beginning for which a SAT solver still finds the formula of the tops unsatisfiable.\n"
               "Nothing about this choice is assumed: `tops_prefix` is proved in Lean, and the kernel checks a refutation\n"
               "of the formula made from these tops.  The choice depends on the order of the lists; it is not claimed\n"
               "to be the smallest possible.")
    else:
        T = {k: [list(l) for l in L[k]] for k in L}
        how = "Here the tops are the complete lists: no reduction is used."
    total = sum(len(l) for k in T for l in T[k])
    triples = sum(1 for m in range(n) for w in T["man"][m] for d in T["woman"][w] if m in T["dog"][d])
    assert all(L[k][i][:len(T[k][i])] == T[k][i] for k in T for i in range(n))
    tops = ("/-\nThe tops: for every agent a beginning of its list (%d entries in all; %d triples (m, w, d) with w on the\n"
            "top of m, d on the top of w, m on the top of d).\n"
            "Row i of `menT` is the top of man i (women, best first); `womenT`: women over dogs; `dogsT`: dogs over men.\n"
            "%s\n-/\nnamespace %s\n\n" % (total, triples, how, ns))
    tops += "\n".join(lean_lists(nm, n, T[key]) for nm, key in (("menT", "man"), ("womenT", "woman"), ("dogsT", "dog")))
    tops += "\nend %s\n" % ns
    write(os.path.join(proj, ns, "Tops.lean"), tops)
    print("tops (%s): %d entries, %d triples" % (tops_mode, total, triples), flush=True)

    # the formula as Lean computes it
    cpath = os.path.join(proj, ns, "Certificate.lean")
    if not os.path.exists(cpath):
        write(cpath, "namespace %s\ndef cert : List (Nat × Nat × Nat) := []\nend %s\n" % (ns, ns))
    code, out, secs, _ = run("lake build %s.Encoding" % ns, proj)
    print(out[-2000:], "lake build %s.Encoding: exit code %d, %.0f s" % (ns, code, secs), flush=True)
    assert code == 0
    fpath = os.path.join(proj, "tools", "formula_from_lean.txt")
    if os.path.exists(fpath):
        os.remove(fpath)
    code, out, secs, _ = run("lake env lean tools/Dump.lean", proj)
    print(out[-2000:], "formula written by Lean: exit code %d, %.0f s" % (code, secs), flush=True)
    assert code == 0
    F = [[int(t) for t in line.split()] for line in open(fpath) if line.strip()]
    assert F == K.formula(n, T), "the formula computed by Lean differs from the Python mirror"
    print(len(F), "clauses, identical to the Python mirror", flush=True)

    # the certificate
    size, spec, cert = K.best_certificate(F, specs)
    write(cpath, K.certificate_lean(ns, F, size, spec, cert))
    print("written", cpath, "from", spec, ":", len(cert), "lemmas,", size, "hints", flush=True)
    write(os.path.join(proj, "tools", "prepare_report.txt"),
          "instance file: %s\nSHA-256: %s\nsize: %d\ntops: %s, %d entries, %d triples\nformula: %d clauses\n"
          "certificate: %s, %d lemmas, %d hints\n" % (iname, isha, n, tops_mode, total, triples, len(F), spec, len(cert), size))


def build(proj):
    ns = [f[:-5] for f in os.listdir(proj) if re.fullmatch(r"Cyc3N\d+\.lean", f)][0]
    rep = ["Build report for %s (written by the kit, pipeline.py build), %s UTC" %
           (ns, time.strftime("%d %B %Y %H:%M", time.gmtime())), ""]
    code, out, secs, _ = run("lean --version", proj)
    rep += ["lean --version: " + out.strip(), ""]
    run("lake clean", proj)
    code, out, secs, mem = run("lake build", proj)
    rep += ["lake clean; lake build: exit code %d, %.0f seconds%s" %
            (code, secs, "" if mem is None else ", peak memory of the process tree %.0f MB (sampled twice a second)" % mem),
            "output:", out.rstrip(), ""]
    print("\n".join(rep), flush=True)
    if code == 0:
        code2, out2, secs2, mem2 = run("lake env leanchecker %s" % ns, proj)
        line = ["lake env leanchecker %s: exit code %d, %.0f seconds%s" %
                (ns, code2, secs2, "" if mem2 is None else ", peak memory %.0f MB" % mem2),
                "output: " + (out2.strip() or "(none)"), ""]
        print("\n".join(line), flush=True)
        rep += line
    rep.append("SHA-256 of the sources:")
    files = [os.path.join(ns, f) for f in sorted(os.listdir(os.path.join(proj, ns))) if f.endswith(".lean")]
    files += [ns + ".lean", "lakefile.toml", "lean-toolchain", "tools/Dump.lean", "tools/check_data.py"]
    for f in files:
        rep.append("%s  %s" % (sha(os.path.join(proj, f)), f.replace("\\", "/")))
    bad = [f for f in files if f.endswith(".lean") and
           re.search(r"\b(sorry|native_decide|axiom|ofReduceBool|implemented_by|extern|unsafe)\b",
                     re.sub(r"/-.*?-/", "", open(os.path.join(proj, f), encoding="utf-8").read(), flags=re.S))]
    rep.append("")
    rep.append("words sorry / native_decide / axiom / ofReduceBool / implemented_by / extern / unsafe outside "
               "block comments: " + (", ".join(bad) if bad else "none in any source file"))
    write(os.path.join(proj, "build_report.txt"), "\n".join(rep) + "\n")
    print("\n".join(rep[-len(files) - 3:]), flush=True)
    return code


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = sys.argv[1:]
    tops_mode = opts[opts.index("--tops") + 1] if "--tops" in opts else "trim"
    specs = (opts[opts.index("--solvers") + 1] if "--solvers" in opts else "lingeling:1,lingeling:2,lingeling:3,glucose4").split(",")
    args = [a for a in args if a not in (tops_mode,) and a != ",".join(specs)]
    if args[0] == "prepare":
        prepare(os.path.abspath(args[1]), os.path.abspath(args[2]), tops_mode, specs)
    elif args[0] == "build":
        sys.exit(build(os.path.abspath(args[1])))
    elif args[0] == "all":
        prepare(os.path.abspath(args[1]), os.path.abspath(args[2]), tops_mode, specs)
        sys.exit(build(os.path.abspath(args[2])))
