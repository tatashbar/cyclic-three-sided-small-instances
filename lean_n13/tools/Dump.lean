import Cyc3N13.Encoding
/-! Writes the formula computed by Lean to `tools/formula_from_lean.txt` (one clause per line, literal codes).
Run from the project folder: `lake env lean tools/Dump.lean`.  Used only to make the certificate. -/
open Cyc3N13 in
#eval IO.FS.writeFile "tools/formula_from_lean.txt"
  (String.intercalate "\n" (formula.map fun c => String.intercalate " " (c.map toString)) ++ "\n")
