#!/bin/bash
# Size-6 second checks (Report E), one stream over the cores:
#  (1) check_t2.py's own encoding of each core's recorded matchings (no code shared with the engine), solved by
#      CaDiCaL 2.1.2 as bundled with Lean 4 v4.33.1 (a different CaDiCaL than the engine's); no proof kept;
#  (2) the engine's own formula n6_c<k>.cnf: CaDiCaL 2.1.2 writes an LRAT proof (86 to 474 MB, into TMP_DIR),
#      which Lean's verified LRAT checker (CheckLRAT.lean) checks; the proof is deleted afterwards.
# Usage (from this folder):  bash run_lrat6.sh [CORE ...]        default: all cores 0 to 23
# Settings by environment variable (defaults in brackets):
#   LEAN_BIN     folder with lean and cadical of Lean 4 v4.33.1   [both taken from PATH]
#   MATCHINGS    folder with n6_c<k>.matchings.json              [matchings]
#   FORMULAS     folder with the engine formulas n6_c<k>.cnf      [formulas, unpacked from n6_formulas.zip]
#   CHECKER      the Lean file                                   [CheckLRAT.lean]
#   TMP_DIR      folder for the temporary proofs                 [lrat_tmp]
#   OUT          log, one line per check, appended               [summary_rerun.log]
# Each core takes about 2 to 15 minutes; all 24 about 3 hours on one processor.
set -u
cd "$(dirname "$0")"
if [ -n "${LEAN_BIN:-}" ]; then LEAN="$LEAN_BIN/lean"; CADICAL="$LEAN_BIN/cadical"; else LEAN=lean; CADICAL=cadical; fi
MATCHINGS=${MATCHINGS:-matchings}; FORMULAS=${FORMULAS:-formulas}; CHECKER=${CHECKER:-CheckLRAT.lean}
TMP_DIR=${TMP_DIR:-lrat_tmp}; OUT=${OUT:-summary_rerun.log}
[ -d "$FORMULAS" ] || { [ -f n6_formulas.zip ] && unzip -q n6_formulas.zip; }
mkdir -p "$TMP_DIR"
CORES=${*:-$(seq 0 23)}
for c in $CORES; do
  python check_t2.py --cnf "$MATCHINGS/n6_c$c.matchings.json" "$TMP_DIR/ind_c$c.cnf" > /dev/null 2>&1
  s=$(date +%s); "$CADICAL" -q "$TMP_DIR/ind_c$c.cnf" > /dev/null 2>&1; e=$?
  echo "core $c independent encoding: cadical-2.1.2 exit $e (20 = UNSAT) $(( $(date +%s)-s )) s" >> "$OUT"
  rm -f "$TMP_DIR/ind_c$c.cnf"
  s=$(date +%s); "$CADICAL" -q --lrat=true --binary=false "$FORMULAS/n6_c$c.cnf" "$TMP_DIR/c$c.lrat" > /dev/null 2>&1; e=$?
  sz=$(stat -c %s "$TMP_DIR/c$c.lrat" 2>/dev/null); t1=$(( $(date +%s)-s ))
  s=$(date +%s); r=$("$LEAN" --run "$CHECKER" "$FORMULAS/n6_c$c.cnf" "$TMP_DIR/c$c.lrat" 2>&1 | grep -E "ACCEPTED|REJECTED|error" | tail -1)
  echo "core $c engine formula: cadical exit $e ($t1 s, LRAT $sz bytes); Lean: $r ($(( $(date +%s)-s )) s)" >> "$OUT"
  rm -f "$TMP_DIR/c$c.lrat"
done
echo DONE >> "$OUT"
