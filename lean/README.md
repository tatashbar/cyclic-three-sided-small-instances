# Lean 4 proof: the instance of size 14 has no weakly stable matching

A Lean 4 development, core Lean only (no Mathlib, no other package). Toolchain `leanprover/lean4:v4.33.1`.

Status: machine-checked. The project was built on the machine where it was written (29 November 2026; `lake clean` then `lake build`, 175 seconds, of which 128 for `Cyc3/Main.lean`, the kernel check, which needs about 3 GB of memory). In a separate AI-assisted check, made without reading the other programs of this package, the statement files were compared with the definition (Lerner, arXiv 2107.10102v3, formula (1)) and with the instance and structure files, and found faithful; the sources were copied without the build directory and built again from scratch (same axioms for all four theorems); no `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` or `extern` occurs in the sources; `leanchecker` accepted all eight modules of that build. Limits: both builds were on the same machine and toolchain; `leanchecker` is the same kernel code and was run without `--fresh`; no independent kernel was run; the audit was AI-assisted, with the same AI system; not yet peer reviewed.

## What is proved

File `Cyc3/Main.lean`:

    theorem no_weakly_stable_matching (σ τ : Fin 14 → Fin 14) (hσ : Bijective σ) (hτ : Bijective τ) :
        ∃ m w d, Blocks σ τ m w d

with, in `Cyc3/Statement.lean` (48 lines):

    def men (m : Fin 14) : List (Fin 14) := menL.getD m.val []        -- women, dogs alike
    def rank (l : List (Fin 14)) (a : Fin 14) : Nat := l.idxOf a       -- position in the list, 0 = best
    def Bijective (f : Fin 14 → Fin 14) : Prop := (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b)
    def Blocks (σ τ : Fin 14 → Fin 14) (m w d : Fin 14) : Prop :=
      rank (men m) w < rank (men m) (σ m) ∧
      rank (women w) d < rank (women w) (τ w) ∧
      ∀ m', τ (σ m') = d → rank (dogs d) m < rank (dogs d) m'

`σ m` is the woman of man `m` and `τ w` the dog of woman `w`; the triples of the matching are `(m, σ m, τ (σ m))`. The third line of `Blocks` says that dog `d` ranks `m` strictly above its man (the man `m'` with `τ (σ m') = d`; there is exactly one, because `σ` and `τ` are bijections). So the theorem says: every matching of the instance has a blocking triple. This is Theorem 1 of the paper. `no_weakly_stable_matching_inv` is the same statement with the man of each dog given by a function.

`Cyc3/Data.lean` holds the 42 lists. `lists_complete` and `lists_length` (in `Cyc3/Statement.lean`, proved by `decide`) say that every list contains all 14 agents and has length 14.

The development also proves the statement for the tops of the lists (Theorem 2 of the paper), in this form (`Cyc3/Structure.lean`, `Cyc3/Tops.lean`, `Cyc3/Main.lean`):

    theorem no_weakly_stable_matching_structure (M W D : Fin 14 → List (Fin 14))
        (hM : ∀ m, menTop m <+: M m) (hW : ∀ w, womenTop w <+: W w) (hD : ∀ d, dogsTop d <+: D d)
        (σ τ) (hσ : Bijective σ) (hτ : Bijective τ) :
        ∃ m w d, rank (M m) w < rank (M m) (σ m) ∧ rank (W w) d < rank (W w) (τ w) ∧
          ∀ m', τ (σ m') = d → rank (D d) m < rank (D d) m'

(`<+:` means "is a beginning of"): for any lists that begin with the prescribed tops, every matching has a blocking triple. The theorem for the instance is the case in which the lists are those of `Cyc3/Data.lean` (`tops_prefix`, proved by `decide`).

Not proved in Lean: the chain of larger instances, and the local minimality statements (Propositions 4 and 5 of the paper).

## How the proof goes

1. `Cyc3/Encoding.lean`: a formula in conjunctive normal form is computed inside Lean from the tops (588 variables, 10,597 clauses: the matching constraints, and one clause for each of the 125 triples `(m, w, d)` with `w` on the top of `m`, `d` on the top of `w`, `m` on the top of `d`). Theorem `formula_holds`: for every matching in which no such triple has three definite gains, the assignment read off the matching satisfies every clause. No clause list from outside is trusted.
2. `Cyc3/Checker.lean`: a checker of refutations by unit propagation, with its soundness theorem `unsat_of_check`: if the checker accepts a certificate for a formula, no assignment satisfies the formula.
3. `Cyc3/Certificate.lean`: the certificate (data): 385 lemmas with hints. It was produced outside Lean by `tools/cert.py` with a SAT solver; nothing about it is trusted.
4. `Cyc3/Main.lean`: `cert_ok : check (formula.map mask) cert = true := by decide +kernel`. The Lean kernel itself evaluates the checker. `native_decide` is not used, so there is no compiled code and no axiom `Lean.ofReduceBool`.

Axioms reported by `#print axioms` for the four theorems of `Cyc3/Main.lean`: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## What a reader must trust

- The Lean kernel, including its built-in arithmetic on large natural numbers (the checker uses bit operations on numbers of about 1,200 bits).
- For the theorem on the instance: `Cyc3/Statement.lean` and the lists in `Cyc3/Data.lean`. For the theorem on the tops also `Cyc3/Structure.lean` and `Cyc3/Tops.lean`.
- Nothing else: not the solver, not the Python scripts, not the formula, not the certificate.

Second pass through the kernel: the checker shipped with the toolchain (`leanchecker`, the former `lean4checker`) was run on the compiled modules, `lake env leanchecker Cyc3`: exit code 0, no message, 167 seconds. It replays every declaration of the `Cyc3` modules through the kernel from the compiled files. It is the same kernel code (so it does not guard against an error in the kernel itself), and it was run without `--fresh`.

Not done: no independent kernel (lean4lean or another implementation) was run.

## Commands (in this folder)

    lake build                        everything, including the kernel check and the list of axioms (about 3 minutes)
    lake env leanchecker Cyc3         second pass of the compiled modules through the kernel (about 3 minutes)
    python tools/check_lists.py       the lists in Cyc3/Data.lean and Cyc3/Tops.lean equal those of ../verification

`lake build` needs Lean 4 (installed through `elan`); the toolchain is fixed by the file `lean-toolchain`.

The comments at the head of `Cyc3/Data.lean` and `Cyc3/Tops.lean` quote the SHA-256 of the two files from which the Lean data were written. Those files differ from `../verification/instance_n14.txt` and `../verification/structure_n14.txt` in their header lines only (and, for the structure file, in giving the agents by name instead of by number): the lists are the same, and `tools/check_lists.py` confirms that the lists in the Lean files equal those of the two files of this package. The structure file with the quoted hash (8685857d...) is included as `tools/structure_n14_names.txt`; the instance file with the quoted hash (76d485d4...) is not included, its lists being those of `../verification/instance_n14.txt`.

Tools that were used to write the data files and the certificate, kept for transparency (not needed for checking): `tools/make_data.py`, `tools/make_tops.py`, `tools/cert.py`, `tools/Dump.lean`, `tools/formula_from_lean.txt`.

SHA-256 of the Lean sources as built (first 16 digits): Certificate 583bafc35e02c38c, Checker 77fe67d1cb94d236, Data 586b2db343c6f093, Encoding b04818626cb7e0c8, Main 9da8220c4dac1ae5, Statement b926dc0771721dd6, Structure 0bff9d2505480f8c, Tops 740a974cd782378d.
