#!/bin/bash
# Separate reading for version 2.1: rerun of the LRAT check of one size-6 formula (core 22), with two controls.
# Usage: bash run_lrat_core22.sh FORMULA_CNF CHECKLRAT_LEAN WORKDIR
#   FORMULA_CNF is n6_c22.cnf; CHECKLRAT_LEAN is CheckLRAT.lean; WORKDIR is an empty folder with about 400 MB free
#   (the proof has 161 MB; it is deleted at the end). LEAN_BIN = folder with lean and cadical (default: the elan
#   toolchain of Lean 4 v4.33.1, which ships CaDiCaL 2.1.2).
T="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin}"
mkdir -p "$3" && cp "$1" "$3/formula.cnf" && cp "$2" "$3/CheckLRAT.lean" && cd "$3" || exit 1
flt() { grep -E "variables|ACCEPTED|REJECTED|exception|error"; }
echo "rerun of the LRAT check of core 22 (separate reading for version 2.1)"
echo "formula $(basename "$1") sha256 $(sha256sum formula.cnf | cut -c1-64)"
echo "CaDiCaL $("$T/cadical" --version)"
s=$(date +%s); "$T/cadical" -q --lrat=true --binary=false formula.cnf proof.lrat > /dev/null; e=$?
echo "cadical exit $e (20 = unsatisfiable; $(( $(date +%s)-s )) s), LRAT $(stat -c %s proof.lrat) bytes, $(wc -l < proof.lrat) lines, sha256 $(sha256sum proof.lrat | cut -c1-64)"
s=$(date +%s); "$T/lean" --run CheckLRAT.lean formula.cnf proof.lrat 2>&1 | flt; echo "lean exit ${PIPESTATUS[0]} ($(( $(date +%s)-s )) s)"
echo "control 1: proof cut to its first 300000 lines (a well-formed file without its end)"
head -n 300000 proof.lrat > cut.lrat
"$T/lean" --run CheckLRAT.lean formula.cnf cut.lrat 2>&1 | flt; echo "lean exit ${PIPESTATUS[0]}"
echo "control 2: the full proof against the formula without its last clause"
python - <<'PY'
L = open("formula.cnf").read().split("\n")
body = [l for l in L[1:] if l.strip()]; nv, nc = L[0].split()[2:4]
open("minus1.cnf", "w").write("p cnf %s %d\n" % (nv, int(nc) - 1) + "\n".join(body[:-1]) + "\n")
PY
"$T/lean" --run CheckLRAT.lean minus1.cnf proof.lrat 2>&1 | flt; echo "lean exit ${PIPESTATUS[0]}"
rm -f proof.lrat cut.lrat minus1.cnf formula.cnf CheckLRAT.lean
echo FINISHED
