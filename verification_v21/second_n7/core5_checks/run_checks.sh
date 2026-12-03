#!/bin/bash
# Checks of the second instance of size 7 (instance_n7_core5.txt) and of its padding to size 8 (pad5_n8.txt).
# brute.py, check_instance.py, check_isomorphism.py and CheckLRAT.lean are unchanged copies of the programs
# published with versions 1.x and 2.0 (verification/ and verification_n7/ of this repository); instance_n7.txt is
# the published instance I_7. Needs Python 3 with python-sat (numba optional) and Lean 4 v4.33.1, whose bin
# folder has lean and the bundled CaDiCaL 2.1.2: set LEAN_BIN to it, or have both on PATH.
#   bash run_checks.sh [REPO_ROOT]
# Run from this folder; outputs go to outputs/, formulas/, refutations/. With REPO_ROOT (the root of this
# repository), the sha256 of each program is listed next to that of the published copy.
set -u
cd "$(dirname "$0")"
if [ -n "${LEAN_BIN:-}" ]; then LEAN="$LEAN_BIN/lean"; CADICAL="$LEAN_BIN/cadical"; else LEAN=lean; CADICAL=cadical; fi
mkdir -p formulas refutations outputs
{ echo "programs and instances (sha256):"; sha256sum brute.py check_instance.py check_isomorphism.py CheckLRAT.lean instance_n7.txt instance_n7_core5.txt pad5_n8.txt
  if [ -n "${1:-}" ]; then echo "published copies:"; (cd "$1" && sha256sum verification_n7/brute.py verification_n7/check_instance.py verification/check_isomorphism.py verification_n7/lean_lrat/CheckLRAT.lean verification_n7/instance_n7.txt); fi
  echo "python: $(python --version 2>&1)"; } > outputs/00_provenance.txt
python brute.py all instance_n7_core5.txt > outputs/01_brute_core5.txt 2>&1
python check_instance.py instance_n7_core5.txt formulas/F_n7_core5.cnf > outputs/02_check_instance_core5.txt 2>&1
python check_isomorphism.py instance_n7.txt instance_n7_core5.txt > outputs/03_isomorphism_I7_vs_core5.txt 2>&1
python check_isomorphism.py selftest > outputs/03b_isomorphism_selftest.txt 2>&1
python check_instance.py pad5_n8.txt formulas/F_pad5_n8.cnf > outputs/05_check_instance_pad5_n8.txt 2>&1
for X in core5:formulas/F_n7_core5.cnf pad5_n8:formulas/F_pad5_n8.cnf; do
  name=${X%%:*}; cnf=${X#*:}
  "$CADICAL" --lrat=true --binary=false $cnf refutations/$name.lrat > outputs/cadical_$name.txt 2>&1; echo "cadical exit $?" >> outputs/cadical_$name.txt
  "$LEAN" --run CheckLRAT.lean $cnf refutations/$name.lrat > outputs/lean_$name.txt 2>&1; echo "lean exit $?" >> outputs/lean_$name.txt
done
head -300 refutations/core5.lrat > refutations/core5_cut300.lrat
"$LEAN" --run CheckLRAT.lean formulas/F_n7_core5.cnf refutations/core5_cut300.lrat > outputs/lean_core5_control_cut300.txt 2>&1
rm -rf __pycache__
echo ALL DONE
