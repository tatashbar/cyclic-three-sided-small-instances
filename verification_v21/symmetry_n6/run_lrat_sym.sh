#!/bin/bash
# Proof-checked closure of the symmetric classes at size 6: check_sym_sat.py's independent encoding is written
# as DIMACS, solved by CaDiCaL 2.1.2 (bundled with Lean 4 v4.33.1) with an LRAT proof, and the proof is checked
# by Lean's formally verified LRAT checker (CheckLRAT.lean). CNF and proof are written to a temporary folder
# and deleted after the check.
# Usage (from this folder): bash run_lrat_sym.sh JOB ...      JOB = C3, C2, R0 .. R24
# Settings by environment variable (defaults in brackets):
#   LEAN_BIN  folder with lean and cadical of Lean 4 v4.33.1    [both taken from PATH]
#   CHECKER   the Lean file                                    [CheckLRAT.lean]
#   S         temporary folder, at least 0.5 GB free           [lrat_tmp]
#   LOG       log, one line per job, appended                  [lrat_sym_rerun.log]
cd "$(dirname "$0")"
if [ -n "${LEAN_BIN:-}" ]; then LEAN="$LEAN_BIN/lean"; CADICAL="$LEAN_BIN/cadical"; else LEAN=lean; CADICAL=cadical; fi
CHECKER=${CHECKER:-CheckLRAT.lean}
S="${S:-lrat_tmp}"
mkdir -p "$S"; LOG=${LOG:-lrat_sym_rerun.log}
for job in "$@"; do
  case $job in
    C3) args="C3 runs/n6_C3.matchings.json" ;;
    C2) args="C2 runs/n6_C2.matchings.json" ;;
    R*) i=${job#R}; t=$(python -c "import json; print(json.dumps(json.load(open('runs/r_tops6.json'))[$i], separators=(',',':')))" | tr -d '\r')
        args="R runs/rsplit6_$i.matchings.json tops=$t" ;;
  esac
  python check_sym_sat.py $args "cnf=$S/$job.cnf" > /dev/null
  s=$(date +%s); "$CADICAL" -q --lrat=true --binary=false "$S/$job.cnf" "$S/$job.lrat" > /dev/null 2>&1; e=$?
  sz=$(stat -c %s "$S/$job.lrat" 2>/dev/null); t1=$(( $(date +%s)-s ))
  s=$(date +%s); r=$("$LEAN" --run "$CHECKER" "$S/$job.cnf" "$S/$job.lrat" 2>&1 | grep -E "ACCEPTED|REJECTED|error" | tail -1)
  echo "$job ($args): cadical exit $e (20 = UNSAT, $t1 s, LRAT $sz bytes); Lean: $r ($(( $(date +%s)-s )) s)" >> "$LOG"
  rm -f "$S/$job.lrat" "$S/$job.cnf"
done
