# An instance of size 14 with no weakly stable matching for three-sided matching with cyclic preferences

Tohid Atashbar. Version 1.0, November 2026. Preliminary draft; not yet peer reviewed.

## Contents

| Path | Content |
|---|---|
| `paper/cyc3_paper.pdf` | The paper (11 pages). |
| `paper/cyc3_paper.tex`, `paper/instance_table.tex`, `paper/verification_rows.tex` | LaTeX source. The two tables are generated from the files in `verification/` by `paper/make_tables.py` and `paper/make_rows.py`. Build with `pdflatex cyc3_paper.tex`, run twice (with MiKTeX add `--disable-installer`). |
| `verification/` | The instance, the chain of larger instances, the formulas, the refutations, the checkers, the controls, saved outputs, and a README with one command per statement. |
| `lean/` | A Lean 4 development (core Lean, no library) that proves statements 1 and 2 below; its README says what is proved, what must be trusted and how to build it (`lake build` in that folder, about 3 minutes; the kernel check needs about 3 GB of memory). The build directory is not included. |
| `LICENSE` | Licences: CC BY 4.0 for the paper and data, MIT for code. |
| `.zenodo.json` | Metadata for an archived release. |

## The statements, in plain words

There are n men, n women and n dogs. Every man ranks all the women, every woman ranks all the dogs, every dog ranks all the men. The agents are to be grouped into n triples (man, woman, dog). A grouping is *weakly stable* if there is no man, woman and dog who would all three strictly prefer each other to what they have: the man prefers that woman to his own, the woman prefers that dog to her own, the dog prefers that man to its own. The question is whether a weakly stable grouping always exists. (According to Cseh, Escamocher, Genç and Quesada, the extension of stable marriage to three sets was suggested by Knuth, and the form with cyclic preferences is from Ng and Hirschberg; that a weakly stable matching always exists was conjectured by Eriksson, Sjöstrand and Strimling.)

It always exists for n up to 5 (Boros, Gurvich, Jaslar, Krasner; Eriksson, Sjöstrand, Strimling; Pashkovich and Poirrier). It does not always exist: Lam and Plaxton disproved the conjecture (their reduction gives instances of sizes 90 and 45, as Lerner explains), and Lerner gave instances of sizes 24 and 20. Lerner's paper states that the smallest size without a weakly stable matching is not less than 6 and not greater than 20.

1. **An instance of size 14.** `verification/instance_n14.txt` (printed in full in the paper) has no weakly stable matching.
2. **A stronger form.** Only the tops of its lists matter: 171 of the 588 list entries (`verification/structure_n14.txt`). Whatever the order of the remaining entries, there is no weakly stable matching.
3. **A chain.** There are instances of sizes 19, 18, 17, 16, 15 with no weakly stable matching, each obtained from the previous one by deleting one man, one woman and one dog; the instance of size 14 is the end of the chain.
4. **Local minimality.** Deleting one more man, woman and dog from the instance of size 14, in any of the 2,744 ways, gives an instance that has a weakly stable matching. Shortening any one of the 41 nonempty list tops by its last entry allows an instance with a weakly stable matching.

So the smallest size without a weakly stable matching is between 6 and 14. Sizes 6 to 13 remain open; this work does not settle them.

## Status of each claim

| Claim | Status |
|---|---|
| 1. Instance of size 14 | Certified by exact Boolean computation with checked refutations: the question is translated into a propositional formula (the paper proves that the formula is satisfiable exactly when a weakly stable matching exists); three solvers find it unsatisfiable; the refutations of two solvers are accepted by a small checker written for this work. Reproduced by two separately written programs. |
| 2. Structure form (171 entries) | Same kind of certificate, twice: with a formula that also contains the order of the free entries, and with a small reduced system (213 values, 125 triple conditions) that is shown in the paper to have a solution whenever some completion has a weakly stable matching; both refutations accepted by the same checker. Reproduced by one separately written program with its own formula and its own refutation checker. |
| 3. Chain of sizes 19 to 15 | Not in Lean. Same kind of certificate for each instance; that each instance is the previous one with three agents deleted is checked by a program without solver. Reproduced by two separately written programs. |
| 1 and 2, in Lean 4 | Machine-checked in Lean 4 (checked by the kernel, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound`); the statement files were audited against the definition and the build was repeated from a clean copy by a separate AI-assisted check. Limits: both builds were on the same machine and toolchain; `leanchecker` is the same kernel code and was run without `--fresh`; no independent kernel; the audit was AI-assisted, with the same AI system; not yet peer reviewed. |
| 4. Local minimality | Not in Lean. Explicit witnesses: each of the 2,744 smaller instances and each of the 41 shortened structures comes with a matching that is checked directly from the definition. Does not depend on a solver or on a formula. |

The two separately written programs are in `verification/independent/`: the first as it was run, the second in a single-file form in which it was run again on the files of this package. They were written from the definition, without reading the other programs here, with the same AI system, and may share blind spots with them. A standard proof checker (drat-trim) was not run; the refutation files are in the standard DRAT text format so that anyone can do so. **The paper has not yet been peer reviewed.**

## What is not established

- A proof that a person can follow by hand. The statements rest on computations; there is no structural explanation of why the instance has no weakly stable matching. The reduced system is small, but simple case analyses of it had more than 3,000 cases in each of five trials.
- Lean proofs of the chain and of local minimality (statements 3 and 4), and any check of the Lean proof by an independent kernel or on a second machine.
- Anything about sizes 6 to 13. Local minimality is a statement about deletions from this one instance, not about all instances of size 13 or less.
- That 171 is the smallest number of prescribed entries.
- Novelty beyond a bounded search. No instance of size below 20 was found in: Lerner's paper, in its arXiv version (2107.10102, no version after January 2022) and in an author's revised version of its journal article; the works citing Lerner's papers and Lam and Plaxton's paper listed by OpenAlex on 29 November 2026 (42 records; titles, and abstracts where available); the paper of Cseh, Escamocher, Genç and Quesada (*Constraints* 2022) and that of Cseh, Escamocher and Quesada (*Constraints* 2023), both read in the publisher's version (the second states that the smallest known instance without a weakly stable matching has size 90); web searches; code and repository searches on GitHub. Not searched: Google Scholar, MathSciNet, zbMATH, the full texts of the citing works.
- The search that found the instances cannot be repeated from this folder: the search programs are not included; logs of the two search steps are in `verification/outputs/` (`search_step1_size19.txt`, `search_step2_descent.txt`). The statements do not depend on the search.
- The rebuild of Lerner's size-20 structure used as a starting point and as a control was made from the figures of his paper and was not compared with the author's own data. The statements above do not depend on it.

## How this work was carried out

This work was carried out by the author with extensive use of the AI system Claude (Anthropic), under the author's direction and step-by-step guidance. The author chose the problem, directed the work at each stage, decided which results to pursue, set the standards of verification, and required independent re-derivations, exact computations and adversarial readings before a claim was kept. Under that direction the AI system was used to derive and check proofs, to write the formal (Lean) proofs and the programs, to run the computations and to draft the text. For ideation and for checks the author uses Anthropic's Claude models and his own tool, Economic Modeling Studio ("The Studio"), https://github.com/tatashbar/Economic-Modeling-Studio. The author is responsible for the content and for any errors. The results have not yet been peer reviewed.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive Board, or IMF management.

## Licence

The paper, the instances, formulas, refutations and the other data and text are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). The programs in `verification/` and `lean/` are licensed under the MIT License. See `LICENSE`.

## How to cite

Tohid Atashbar, "An instance of size 14 with no weakly stable matching for three-sided matching with cyclic preferences", version 1.0, November 2026.
