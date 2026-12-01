# An instance of size 13 with no weakly stable matching for three-sided matching with cyclic preferences

Tohid Atashbar. Version 1.2, December 2026. Preliminary draft; not yet peer reviewed.

Archived on Zenodo: https://doi.org/10.5281/zenodo.24654696 (all versions). Version 1.2: https://doi.org/10.5281/zenodo.24728072 . Version 1.1: https://doi.org/10.5281/zenodo.24671959 . Version 1.0: https://doi.org/10.5281/zenodo.24654697 .

Version 1.2 (1 December 2026) adds, in the list of what is not established, an unpublished result of E. Lerner on sizes 6 and 7, which he communicated to the author, and an acknowledgement. No statement, proof, number, certificate or program has changed.

Version 1.1 (30 November 2026) changes only the wording of the section "How this work was carried out": The Studio is now named in its first sentence. No statement, proof, number, certificate or program has changed.

## Contents

| Path | Content |
|---|---|
| `paper/cyc3_paper.pdf` | The paper (15 pages). |
| `paper/cyc3_paper.tex`, `paper/instance_table_n13.tex`, `paper/instance_table.tex`, `paper/verification_rows.tex` | LaTeX source. The three tables are generated from the files in `verification/` by `paper/make_tables.py` and `paper/make_rows.py`. Build with `pdflatex cyc3_paper.tex`, run twice (with MiKTeX add `--disable-installer`). |
| `verification/` | The two instances of the paper, the chain of larger instances, the second instance of size 14 from which the instance of size 13 comes, two further instances of size 13, the formulas, the refutations, the checkers, the controls, saved outputs, and a README with one command per statement. |
| `lean_n13/` | A Lean 4 development (core Lean, no library) that proves statements 1 and 2 below (size 13); its README says what is proved, what must be trusted and how to build it (`lake build` in that folder, about 3 minutes; the kernel check needs about 3 GB of memory). The build directory is not included. |
| `lean/` | The same for statements 3 and 4 (size 14). It was written first, for the instance of size 14 alone; its README refers to Theorem 2 and Propositions 4 and 5 of the paper, which still carry these numbers. |
| `LICENSE` | Licences: CC BY 4.0 for the paper and data, MIT for code. |
| `.zenodo.json` | Metadata for an archived release. |

## The statements, in plain words

There are n men, n women and n dogs. Every man ranks all the women, every woman ranks all the dogs, every dog ranks all the men. The agents are to be grouped into n triples (man, woman, dog). A grouping is *weakly stable* if there is no man, woman and dog who would all three strictly prefer each other to what they have: the man prefers that woman to his own, the woman prefers that dog to her own, the dog prefers that man to its own. The question is whether a weakly stable grouping always exists. (According to Cseh, Escamocher, Genç and Quesada, the extension of stable marriage to three sets was suggested by Knuth, and the form with cyclic preferences is from Ng and Hirschberg; that a weakly stable matching always exists was conjectured by Eriksson, Sjöstrand and Strimling.)

It always exists for n up to 5 (Boros, Gurvich, Jaslar, Krasner; Eriksson, Sjöstrand, Strimling; Pashkovich and Poirrier). It does not always exist: Lam and Plaxton disproved the conjecture (their reduction gives instances of sizes 90 and 45, as Lerner explains), and Lerner gave instances of sizes 24 and 20. Lerner's paper states that the smallest size without a weakly stable matching is not less than 6 and not greater than 20.

1. **An instance of size 13.** `verification/instance_n13.txt` (printed in full in the paper, Theorem A) has no weakly stable matching.
2. **A stronger form.** Only the tops of its lists matter: 141 of the 507 list entries (`verification/structure_n13.txt`, Theorem B). Whatever the order of the remaining entries, there is no weakly stable matching.
3. **An instance of size 14.** `verification/instance_n14.txt` (also printed in the paper, Theorem 1) has no weakly stable matching.
4. **Its stronger form.** 171 of its 588 list entries suffice (`verification/structure_n14.txt`, Theorem 2).
5. **A chain.** There are instances of sizes 19, 18, 17, 16, 15 with no weakly stable matching, each obtained from the previous one by deleting one man, one woman and one dog; the instance of size 14 is the end of the chain (Proposition 4).
6. **Where the instance of size 13 comes from.** It is not obtained from the instance of size 14 by deleting agents. Another deletion from the instance of size 15 of the chain gives a second instance of size 14 with no weakly stable matching (`verification/branch/instance_n14_branch.txt`); the two instances of size 14 differ in one dog and are not isomorphic. The instance of size 13 has the agents of that second instance of size 14 without one man, one woman and one dog; 30 of its 39 lists are the lists of that instance with the deleted agent taken out, and 9 have their lower entries in another order (Proposition C). So it was obtained by a deletion and a reordering; the reordering concerns only ranks that Lerner's construction leaves free.
7. **Local minimality.** Deleting one more man, woman and dog from the instance of size 13, in any of the 2,197 ways, gives an instance that has a weakly stable matching; the same holds for the 2,744 deletions from the instance of size 14 and for the 2,744 deletions from the second instance of size 14 of statement 6. Shortening any one of the 39 list tops of statement 2, or any one of the 41 nonempty list tops of statement 4, by its last entry allows an instance with a weakly stable matching (Proposition 5; Proposition C).
8. **Two further instances of size 13** with no weakly stable matching, not isomorphic to the first or to each other, found in the same way: one from the second instance of size 14 of statement 6 by another deletion, one from a third instance of size 14 (`verification/further/`). They are mentioned in the paper, not printed there.

So the smallest size without a weakly stable matching is between 6 and 13. Sizes 6 to 12 remain open; this work does not settle them. A search aimed at size 12 found nothing; almost all of its attempts were stopped at a limit, so it establishes nothing about size 12.

## Status of each claim

| Claim | Status |
|---|---|
| 1 and 3. The instances of sizes 13 and 14 | Certified by exact Boolean computation with checked refutations: the question is translated into a propositional formula (the paper proves that the formula is satisfiable exactly when a weakly stable matching exists); three solvers find it unsatisfiable; the refutations of two solvers are accepted by a small checker written for this work. Reproduced by two separately written programs. |
| 2 and 4. Structure forms (141 and 171 entries) | Same kind of certificate, twice: with a formula that also contains the order of the free entries, and with a small reduced system (180 values and 88 triple conditions for size 13; 213 and 125 for size 14) that is shown in the paper to have a solution whenever some completion has a weakly stable matching; both refutations accepted by the same checker. Both claims were reproduced by one separately written program with its own formula and its own refutation checker. |
| 1 to 4, in Lean 4 | Machine-checked in Lean 4 (checked by the kernel, no `native_decide`, axioms `propext`, `Classical.choice`, `Quot.sound`). For both sizes the statement files were audited against the definition and the build was repeated from a clean copy by a separate AI-assisted check. Limits: all builds were on the same machine and toolchain; `leanchecker` is the same kernel code and was run without `--fresh`; no independent kernel; the audit was AI-assisted, with the same AI system; not yet peer reviewed. |
| 5. Chain of sizes 19 to 15 | Not in Lean. Same kind of certificate for each instance; that each instance is the previous one with three agents deleted is checked by a program without solver. Reproduced by two separately written programs. |
| 6. Origin of the instance of size 13 | Not in Lean. Same kind of certificate for the second instance of size 14; the comparison of the lists is made by a program without solver (`verification/check_origin.py`). Reproduced in a separate check by one separately written program: no weakly stable matching (three solvers, own checked refutation, Z3), the deletion from the instance of size 15, the comparison of the lists (30 and 9), no isomorphism with the instance of size 14, and a weakly stable matching for each of the 2,744 deletions. |
| 7. Local minimality | Not in Lean. Explicit witnesses: each of the 2,197 + 2,744 + 2,744 smaller instances and each of the 39 + 41 shortened structures comes with a matching that is checked directly from the definition. Does not depend on a solver or on a formula. |
| 8. Two further instances of size 13 | Not in Lean, no structure form. Certified like claim 1 (three solvers, one checked refutation each); each of their 2,197 deletions comes with a matching checked from the definition. That they have no weakly stable matching was reproduced by the two separately written programs. An exact test (all renamings of the agents within the sides, combined with the three rotations of the sides; `verification/check_isomorphism.py`, and a separately written program) finds that the three instances of size 13 are pairwise not isomorphic; they are not unrelated, since they come from the same search and share lists. |

The two separately written programs are in `verification/independent/`: the first as it was run, the second in a single-file form in which it was run again on the files of this package. They were written from the definition, without reading the other programs here, with the same AI system, and may share blind spots with them. A standard proof checker (drat-trim) was not run; the refutation files are in the standard DRAT text format so that anyone can do so. **The paper has not yet been peer reviewed.**

## What is not established

- A proof that a person can follow by hand. The statements rest on computations; there is no structural explanation of why the instances have no weakly stable matching. The reduced systems are small, but simple case analyses of them had more than 3,000 cases in each of five trials, for either size.
- Lean proofs of statements 5 to 8, and any check of the Lean proofs by an independent kernel or on a second machine.
- Anything about sizes 6 to 12. Local minimality is a statement about deletions from the instances named, not about all instances of size 12 or less. The search aimed at size 12 (1,241 attempts from the three instances of size 13: delete one agent of each side, keep the tops inherited from Lerner's construction, look for an order of the other ranks) was stopped at its limit in 1,218 attempts and excluded 23 particular cases; it gives no reason to think that size 12 is possible, and none to think that it is not.
- That 141 and 171 are the smallest numbers of prescribed entries.
- Novelty beyond a bounded search. No instance of size below 20 was found in: Lerner's paper, in its arXiv version (2107.10102, no version after January 2022) and in an author's revised version of its journal article; the works citing Lerner's papers and Lam and Plaxton's paper listed by OpenAlex on 29 November 2026 (42 records; titles, and abstracts where available); the paper of Cseh, Escamocher, Genç and Quesada (*Constraints* 2022) and that of Cseh, Escamocher and Quesada (*Constraints* 2023), both read in the publisher's version (the second states that the smallest known instance without a weakly stable matching has size 90); web searches; code and repository searches on GitHub. Not searched: Google Scholar, MathSciNet, zbMATH, the full texts of the citing works. This search was made for sizes below 20 when the instance of size 14 was found; nothing further was searched after the instance of size 13 was found.
- The search that found the instances cannot be repeated from this folder: the search programs are not included; logs of the search steps are in `verification/outputs/` (`search_step1_size19.txt`, `search_step2_descent.txt`, `search_step4_descent.txt`, `search_step5_size12.txt`). The statements do not depend on the search.
- The rebuild of Lerner's size-20 structure used as a starting point and as a control was made from the figures of his paper and was not compared with the author's own data. Statements 1 to 5, 7 and 8 do not depend on it; in statement 6, "the tops inherited from Lerner's construction" means the tops of this rebuild.

## How this work was carried out

This work was carried out by the author with extensive use of the AI system Claude (Anthropic) and his own tool, Economic Modeling Studio ("The Studio"), https://github.com/tatashbar/Economic-Modeling-Studio, under the author's direction and step-by-step guidance. The author chose the problem, directed the work at each stage, decided which results to pursue, set the standards of verification, and required independent re-derivations, exact computations and adversarial readings before a claim was kept. Under that direction the AI system was used to derive and check proofs, to write the formal (Lean) proofs and the programs, to run the computations and to draft the text. The author is responsible for the content and for any errors. The results have not yet been peer reviewed.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive Board, or IMF management.

## Licence

The paper, the instances, formulas, refutations and the other data and text are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0). The programs in `verification/`, `lean/` and `lean_n13/` are licensed under the MIT License. See `LICENSE`.

## How to cite

Tohid Atashbar, "An instance of size 13 with no weakly stable matching for three-sided matching with cyclic preferences", version 1.2, December 2026.
