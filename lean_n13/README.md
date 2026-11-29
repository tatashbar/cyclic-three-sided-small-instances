# Lean 4 proof: the instance of size 13 has no weakly stable matching

A Lean 4 development, core Lean only (no Mathlib, no other package). Toolchain `leanprover/lean4:v4.33.1`.

Status: machine-checked. The project was built on the machine where it was written (29 November 2026; `lake clean` then `lake build`, 145 seconds, of which 93 for `Cyc3N13/Main.lean`, the kernel check; peak memory of the build about 2.7 GB). No `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern` occurs in the sources outside comments (a comment of `Cyc3N13/Main.lean` says that `native_decide` is not used). `leanchecker` accepted the compiled modules of that build. The log is `build_report.txt`. In a separate AI-assisted check, made without reading or running the scripts of `tools/`, the statement files were compared with the definition (Lerner, arXiv 2107.10102v3, formula (1)) and, by a reader written for that purpose, with the instance file, and found faithful for all four theorems (the statement file is that of the size-14 development with 14 replaced by 13 and the name changed; the 39 lists equal the instance file; the tops have 141 entries, none is empty, each is a beginning of its list); the sources were copied without the build directory and built again from scratch (exit code 0, same axioms for all four theorems); and `leanchecker` accepted all eight modules of that build. Limits: both builds were on the same machine and toolchain; `leanchecker` is the same kernel code and was run without `--fresh`; no independent kernel was run; the audit was AI-assisted, with the same AI system; not yet peer reviewed.

## What is proved

File `Cyc3N13/Main.lean`:

    theorem no_weakly_stable_matching (σ τ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ) :
        ∃ m w d, Blocks σ τ m w d

with, in `Cyc3N13/Statement.lean` (48 lines):

    def men (m : Fin 13) : List (Fin 13) := menL.getD m.val []        -- women, dogs alike
    def rank (l : List (Fin 13)) (a : Fin 13) : Nat := l.idxOf a       -- position in the list, 0 = best
    def Bijective (f : Fin 13 → Fin 13) : Prop := (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b)
    def Blocks (σ τ : Fin 13 → Fin 13) (m w d : Fin 13) : Prop :=
      rank (men m) w < rank (men m) (σ m) ∧
      rank (women w) d < rank (women w) (τ w) ∧
      ∀ m', τ (σ m') = d → rank (dogs d) m < rank (dogs d) m'

`σ m` is the woman of man `m` and `τ w` the dog of woman `w`; the triples of the matching are `(m, σ m, τ (σ m))`. The third line of `Blocks` says that dog `d` ranks `m` strictly above its man (the man `m'` with `τ (σ m') = d`; there is exactly one, because `σ` and `τ` are bijections). So the theorem says: every matching of the instance has a blocking triple. `no_weakly_stable_matching_inv` is the same statement with the man of each dog given by a function.

`Cyc3N13/Statement.lean` is the statement file of the size-14 development with 14 replaced by 13 and the name `Cyc3` by `Cyc3N13`; nothing else differs.

`Cyc3N13/Data.lean` holds the 39 lists. `lists_complete` and `lists_length` (in `Cyc3N13/Statement.lean`, proved by `decide`) say that every list contains all 13 agents and has length 13.

The development also proves the statement for tops of the lists (`Cyc3N13/Structure.lean`, `Cyc3N13/Tops.lean`, `Cyc3N13/Main.lean`):

    theorem no_weakly_stable_matching_structure (M W D : Fin 13 → List (Fin 13))
        (hM : ∀ m, menTop m <+: M m) (hW : ∀ w, womenTop w <+: W w) (hD : ∀ d, dogsTop d <+: D d)
        (σ τ) (hσ : Bijective σ) (hτ : Bijective τ) :
        ∃ m w d, rank (M m) w < rank (M m) (σ m) ∧ rank (W w) d < rank (W w) (τ w) ∧
          ∀ m', τ (σ m') = d → rank (D d) m < rank (D d) m'

(`<+:` means "is a beginning of"): for any lists that begin with the tops of `Cyc3N13/Tops.lean` (141 entries of 507), every matching has a blocking triple. The theorem for the instance is the case in which the lists are those of `Cyc3N13/Data.lean` (`tops_prefix`, proved by `decide`). The same tops, with the agents by number, are in `tools/structure_n13.txt`.

How the tops were chosen: for one list after the other (the men in order, then the women, then the dogs) the shortest beginning for which a SAT solver still found the formula of the tops unsatisfiable, the other tops being as they were at that moment. Nothing about this choice is assumed by the proof. The choice depends on the order in which the lists are treated; it is not claimed to be the smallest set of entries.

Not proved in Lean: that these tops are locally minimal. That was computed outside Lean (`tools/kit/check_minimal.py`, output in `tools/minimality_n13.txt`): for each of the 39 tops, the tops with that one top shortened by its last entry admit a completion of the lists with a weakly stable matching; the script builds the completed lists and the matching and checks by the definition that no triple blocks. Also not proved in Lean: anything about other sizes. Whether an instance of size 12 without a weakly stable matching exists is not known, and nothing here bears on it.

## How the proof goes

1. `Cyc3N13/Encoding.lean`: a formula in conjunctive normal form is computed inside Lean from the tops (507 variables, 8,447 clauses: the matching constraints, and one clause for each of the 88 triples `(m, w, d)` with `w` on the top of `m`, `d` on the top of `w`, `m` on the top of `d`). Theorem `formula_holds`: for every matching in which no such triple has three definite gains, the assignment read off the matching satisfies every clause. No clause list from outside is trusted.
2. `Cyc3N13/Checker.lean`: a checker of refutations by unit propagation, with its soundness theorem `unsat_of_check`: if the checker accepts a certificate for a formula, no assignment satisfies the formula. This file is the checker of the size-14 development with only the name changed.
3. `Cyc3N13/Certificate.lean`: the certificate (data): 327 lemmas with 4,711 hints. It was produced outside Lean by `tools/kit/cyc3kit.py` with a SAT solver; nothing about it is trusted.
4. `Cyc3N13/Main.lean`: `cert_ok : check (formula.map mask) cert = true := by decide +kernel`. The Lean kernel itself evaluates the checker. `native_decide` is not used, so there is no compiled code and no axiom `Lean.ofReduceBool`.

Axioms reported by `#print axioms` for the four theorems of `Cyc3N13/Main.lean`: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## What a reader must trust

- The Lean kernel, including its built-in arithmetic on large natural numbers (the checker uses bit operations on numbers of about 1,000 bits).
- For the theorem on the instance: `Cyc3N13/Statement.lean` and the lists in `Cyc3N13/Data.lean`. For the theorem on the tops also `Cyc3N13/Structure.lean` and `Cyc3N13/Tops.lean`.
- Nothing else: not the solver, not the Python scripts, not the choice of the tops, not the formula, not the certificate.

Second pass through the kernel: the checker shipped with the toolchain (`leanchecker`, the former `lean4checker`) was run on the compiled modules, `lake env leanchecker Cyc3N13`: exit code 0, no message, 150 seconds. It replays every declaration of the `Cyc3N13` modules through the kernel from the compiled files. It is the same kernel code (so it does not guard against an error in the kernel itself), and it was run without `--fresh`.

Not done: no independent kernel (lean4lean or another implementation) was run.

## Commands (in this folder)

    lake build                            everything, including the kernel check and the list of axioms (about 3 minutes)
    lake env leanchecker Cyc3N13          second pass of the compiled modules through the kernel (about 3 minutes)
    python tools/check_data.py tools/RECORD_n13.txt Cyc3N13/Data.lean
    python tools/check_tops.py tools/structure_n13.txt Cyc3N13/Tops.lean tools/RECORD_n13.txt
    python tools/kit/check_minimal.py tools/structure_n13.txt

`lake build` needs Lean 4 (installed through `elan`); the toolchain is fixed by the file `lean-toolchain`. The kernel check needs about 3 GB of memory. The two `check` scripts use only the Python standard library: the first reads the lists back out of `Cyc3N13/Data.lean` and compares them with the instance file, the second does the same for the tops and the structure file and checks that every top is a beginning of the list of the instance. `check_minimal.py` needs the package `python-sat`.

`tools/RECORD_n13.txt` is the instance file from which the Lean data were written; the comment at the head of `Cyc3N13/Data.lean` quotes its SHA-256 (467a970e...). The file `../verification/instance_n13.txt` of this package has the same 39 lists under other header lines, and `../verification/structure_n13.txt` is the same file as `tools/structure_n13.txt`. To compare the Lean data with another copy of the instance or of the structure, give that copy to the two `check` scripts instead.

## Reproducing the sources

All Lean sources of this folder are written by a script from the instance file and from templates (the sources of the size-14 development with the size as a placeholder):

    python tools/kit/pipeline.py prepare tools/RECORD_n13.txt <new folder>
    python tools/kit/pipeline.py build <new folder>

`prepare` reads the size from the instance file, writes the sources, writes `Data.lean` and compares it again with the instance file, chooses the tops, lets Lean compute the formula, compares it with its own copy of the formula, and writes the certificate (about 2 minutes; needs `python-sat`). `build` runs `lake clean`, `lake build` and `leanchecker`, and writes the log and the SHA-256 of the sources to `build_report.txt` (the memory figure needs the package `psutil`). Run once more on the machine where the project was written, `prepare` gave the same eight source files byte for byte. This was not tried on another machine or with other versions of the solvers; a different solver version may give different tops or a different certificate, which the kernel check would then decide on its own.

Other files of `tools`, kept for transparency (not needed for checking): `Dump.lean` and `formula_from_lean.txt` (the formula as Lean computes it), `kit/make_structure.py` (wrote `structure_n13.txt` from `Cyc3N13/Tops.lean`).

SHA-256 of the Lean sources as built (first 16 digits): Certificate 43d13b4a04a33134, Checker 2602a8e01a0cd4f9, Data 325fba845830e6ac, Encoding f4b7525d84f6aa94, Main d0df3a3fa794806b, Statement 15247656ac26ecd5, Structure 3ae7fbdffe6d7a06, Tops d8419de4b42f627d. The full values are in `build_report.txt`.
