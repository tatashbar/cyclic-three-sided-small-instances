#!/bin/bash
# Separate reading for version 2.1: the reader's own formula of each instance, an LRAT refutation written by the
# CaDiCaL shipped with Lean 4 (v4.33.1: CaDiCaL 2.1.2), checked by the LRAT checker of Lean's standard library.
# Usage: bash run_lrat_own.sh SECOND_INSTANCE_OF_SIZE_7 PADDED_DIR CHECKLRAT_LEAN
#   PADDED_DIR holds pad_n8.txt ... pad_n12.txt and pad5_n8.txt; CHECKLRAT_LEAN is the file CheckLRAT.lean.
#   LEAN_BIN = folder with lean and cadical (default: the elan toolchain of Lean 4 v4.33.1).
# Run from the folder of this script; formulas and proofs go to own_formulas/.
T="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin}"
SEC="$1"; PD="$2"; CHK="$3"
mkdir -p own_formulas
echo "Reader's own formulas: CaDiCaL $($T/cadical --version) writes an LRAT refutation; Lean's LRAT checker checks it against the formula."
for pair in "$SEC core5_n7" "$PD/pad_n8.txt pad_n8" "$PD/pad_n9.txt pad_n9" "$PD/pad_n10.txt pad_n10" "$PD/pad_n11.txt pad_n11" "$PD/pad_n12.txt pad_n12" "$PD/pad5_n8.txt pad5_n8"; do
  set -- $pair
  python write_own_cnf.py "$1" own_formulas/$2.cnf
  "$T/cadical" -q --lrat=true --binary=false own_formulas/$2.cnf own_formulas/$2.lrat > /dev/null; e=$?
  r=$("$T/lean" --run "$CHK" own_formulas/$2.cnf own_formulas/$2.lrat 2>&1 | grep -E "ACCEPTED|REJECTED|exception|error" | tail -1)
  echo "   $2: cadical exit $e (20 = unsatisfiable), LRAT $(stat -c %s own_formulas/$2.lrat) bytes; $r"
done
echo "control: the refutation of pad_n8 cut to its first 200 lines:"
head -n 200 own_formulas/pad_n8.lrat > own_formulas/_cut.lrat
"$T/lean" --run "$CHK" own_formulas/pad_n8.cnf own_formulas/_cut.lrat 2>&1 | grep -E "ACCEPTED|REJECTED|exception|error" | tail -1
rm -f own_formulas/_cut.lrat
