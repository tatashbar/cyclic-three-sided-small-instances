/-
Run Lean 4's formally verified LRAT checker (Std.Tactic.BVDecide.LRAT.check, proved sound by
Std.Tactic.BVDecide.LRAT.check_sound : check proof cnf = true → cnf.Unsat) on a DIMACS CNF file and an
LRAT proof file (as written by CaDiCaL with --lrat). Nothing is installed: core Lean 4 only.

Usage: lean --run CheckLRAT.lean FORMULA.cnf PROOF.lrat
DIMACS variable k (k ≥ 1) is the Nat k - 1 here; Lean's converter lifts it back to k for LRAT.
Literal (v, true) is the positive literal of v.
-/
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
open Std.Sat Std.Tactic.BVDecide.LRAT

def parseDimacs (s : String) : Except String (CNF Nat × Nat × Nat) := do
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut cur : List (Literal Nat) := []
  let mut nv := 0
  let mut nc := 0
  for line in s.splitOn "\n" do
    let t := line.trim
    if t.isEmpty || t.startsWith "c" then continue
    if t.startsWith "p" then
      let ws := (t.splitOn " ").filter (· ≠ "")
      nv := ws[2]!.toNat!
      nc := ws[3]!.toNat!
      continue
    for w in (t.splitOn " ").filter (· ≠ "") do
      match w.toInt? with
      | none => throw s!"bad token {w}"
      | some 0 =>
        clauses := clauses.push cur.reverse
        cur := []
      | some i =>
        let v := i.natAbs
        if v == 0 || v > nv then throw s!"variable out of range {i}"
        cur := (v - 1, decide (i > 0)) :: cur
  if !cur.isEmpty then throw "last clause not terminated"
  if clauses.size != nc then throw s!"header says {nc} clauses, found {clauses.size}"
  return ({ clauses := clauses }, nv, nc)

def main (args : List String) : IO UInt32 := do
  let txt ← IO.FS.readFile args[0]!
  match parseDimacs txt with
  | .error e => IO.println s!"DIMACS parse error: {e}"; return 2
  | .ok (cnf, nv, nc) =>
    let proof ← loadLRATProof args[1]!
    IO.println s!"{args[0]!}: {nv} variables, {nc} clauses; proof {args[1]!}: {proof.size} LRAT actions"
    if check proof cnf then
      IO.println "Lean verified LRAT checker: ACCEPTED (the formula is unsatisfiable)"
      return 0
    else
      IO.println "Lean verified LRAT checker: REJECTED"
      return 1
