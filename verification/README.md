# Verification

Everything behind the computational statements of the paper. Run the commands in this folder.

Software used for the saved outputs: Python 3.11.0, python-sat 1.9.dev25 (solvers CaDiCaL 1.5.3, Glucose 4.1, MiniSat 2.2, Lingeling), numpy 2.4.2, numba 0.68.1. `numba` is optional: without it `rup_check.py` and `brute.py` run as plain Python, much more slowly. No other package is needed. Times below were measured on a desktop computer that was busy with other jobs; they include the start of Python.

## Files

| File | Content |
|---|---|
| `instance_n13.txt` | The instance of size 13 (Theorem A): 39 lists of 13, best first. The header gives the names of the agents in Lerner's notation. |
| `structure_n13.txt` | The tops of its lists (Theorem B): 141 prescribed entries; same format, shorter lists. |
| `instance_n14.txt` | The instance of size 14 (Theorem 1): 42 lists of 14. |
| `structure_n14.txt` | The tops of its lists (Theorem 2): 171 prescribed entries. |
| `chain/instance_n15.txt` ... `instance_n19.txt` | The larger instances of the chain (Proposition 4). |
| `branch/instance_n14_branch.txt` | The instance called J14 in the paper (Proposition C): another deletion from `chain/instance_n15.txt`, with no weakly stable matching; the instance of size 13 was obtained from it. |
| `further/` | Two further instances of size 13 with no weakly stable matching (`instance_n13_second.txt`, `instance_n13_third.txt`). The third was obtained from `branch/instance_n14_branch.txt`, the second from `further/instance_n14_second.txt`, a third deletion from `chain/instance_n15.txt` with no weakly stable matching. |
| `controls/` | `control_sat_n14.txt` (an instance of size 14 that HAS a weakly stable matching), `lerner_n20_rebuilt.txt` and `lerner_n20_structure.txt` (Lerner's size-20 instance and structure, rebuilt by us from the figures of arXiv 2107.10102v3). |
| `formulas/` | The formulas in DIMACS form, as written by `check_instance.py`, `check_structure.py` and `check_reduced.py`. |
| `refutations/` | Refutations of these formulas in DRAT text form, as written by the solvers (Glucose 4.1 for all; Lingeling also for the two instances of the paper). |
| `check_instance.py` | Reads an instance, builds the formula F of the paper, asks three solvers. |
| `check_structure.py` | The same for a system of tops (formula G of the paper). |
| `check_reduced.py` | The reduced system for a system of tops (Proposition 8 of the paper): 180 values and 88 triple conditions at size 13, 213 and 125 at size 14. |
| `rup_check.py` | Checker of refutations: unit propagation only, no solver. |
| `make_refutation.py` | Produces a refutation file with a solver (to regenerate `refutations/`). |
| `check_chain.py` | Checks, without solver, that each instance of the chain is the previous one with one agent of each side deleted. |
| `check_origin.py` | Compares a smaller instance with a larger one, without solver: the agents deleted, whether every list begins with the top inherited from Lerner's structure, and how many lists are those of the larger instance with the deleted agent taken out (Proposition C). |
| `check_deletions.py` | All deletions of one agent of each side from an instance (Proposition 5 (a), (c); Proposition C). |
| `check_isomorphism.py` | Exact test, without solver, whether two complete instances are the same up to renaming the agents within each side and rotating the three sides. |
| `controls.py` | The formula against plain enumeration on small instances; the two control instances. |
| `brute.py` | The definition, applied to one matching or to all (n!)^2 matchings of a small instance. No formula, no solver. |
| `independent/independent_verifier_1.py` | A verifier written separately from the other programs, from the definition only: own reader, own formula, three solvers; before each run it compares its count of weakly stable matchings with brute force on 76 random instances of sizes 2 to 4. Included as it was run. |
| `independent/independent_verifier_2.py` | A second verifier, written separately from the other programs from the definition in Lerner's paper (formula (1)): own reader, own formulas for instances and for systems of tops, own refutation checker; optional use of Z3. Included in a single-file form in which it was run again on the files of this package. |
| `case_count.py` | Counts the cases of simple case analyses of the reduced system (the paper's remark that no short proof by cases was found). |
| `outputs/` | Saved outputs of the commands below, and logs of the search steps (`search_step1_size19.txt`, `search_step2_descent.txt`, `search_step4_descent.txt`, `search_step5_size12.txt`; the search programs are not part of the package). |

File format of instances: lines `man i: ...`, `woman i: ...`, `dog i: ...`; a man's list holds women, a woman's list dogs, a dog's list men; best first; agents of each side are numbered from 0.

## One command per statement: size 13

Saved outputs: `outputs/run_n13_main.txt`, `run_n13_rest.txt`, `run_n13_deletions.txt`, `deletions_n13.txt`, `one_blocking_triple_n13.txt`, `independent_verifier_1_n13.txt`, `independent_verifier_2_n13_timed.txt`, `isomorphism.txt`.

| Statement | Command | Expected output | Time |
|---|---|---|---|
| Theorem A, solvers | `python check_instance.py instance_n13.txt` | three lines "NO weakly stable matching (formula unsatisfiable)" | 2 s |
| Theorem A, checked refutation | `python rup_check.py formulas/formula_n13.cnf refutations/refutation_n13_glucose4.drat` | "REFUTATION ACCEPTED" (560 lemmas) | 45 s |
| the same, second solver | `python rup_check.py formulas/formula_n13.cnf refutations/refutation_n13_lingeling.drat` | "REFUTATION ACCEPTED" (754 lemmas) | 31 s |
| Theorem B, solvers | `python check_structure.py structure_n13.txt` | three lines "NO completion has a weakly stable matching" | 3 s |
| Theorem B, checked refutation | `python rup_check.py formulas/formula_structure_n13.cnf refutations/refutation_structure_n13_glucose4.drat` | "REFUTATION ACCEPTED" (1181 lemmas) | 46 s |
| Theorem B, reduced system | `python check_reduced.py structure_n13.txt` | three lines "the system has NO solution" (180 values, 1322 clauses, 88 triples) | 2 s |
| Theorem B, reduced system, checked refutation | `python rup_check.py formulas/formula_reduced_n13.cnf refutations/refutation_reduced_n13_glucose4.drat` | "REFUTATION ACCEPTED" (271 lemmas) | 28 s |
| Proposition 5 (c) | `python check_deletions.py instance_n13.txt` | "2197 give an instance WITH a weakly stable matching ...; 0 give an instance for which the solver finds none" | 6 minutes |
| Proposition 5 (d) | `python check_structure.py structure_n13.txt --minimal` | "39 lists have a nonempty top; ... 39 of them admit a completion with a weakly stable matching" | 43 s |
| Proposition C, the second instance of size 14 | `python check_instance.py branch/instance_n14_branch.txt` | three lines "NO weakly stable matching" | 2 s |
| Proposition C, checked refutation | `python rup_check.py formulas/formula_n14_branch.cnf refutations/refutation_n14_branch_glucose4.drat` | "REFUTATION ACCEPTED" (929 lemmas) | about 30 s |
| Proposition C, the second instance of size 14 is a deletion from the instance of size 15 | `python check_origin.py chain/instance_n15.txt branch/instance_n14_branch.txt` | "without man e36, woman e7, dog e58", "PLAIN DELETION" | 1 s |
| Proposition C, the instance of size 13 against the second instance of size 14 | `python check_origin.py branch/instance_n14_branch.txt instance_n13.txt` | "without man t4, woman t58, dog b0", "every list of both instances begins with the top inherited from Lerner's structure", "NOT a plain deletion: 30 of the 39 lists ...; 9 differ (below the inherited top)" | 1 s |
| Proposition C, deletions from the second instance of size 14 | `python check_deletions.py branch/instance_n14_branch.txt` | "2744 give an instance WITH a weakly stable matching ...; 0 give an instance for which the solver finds none" | 4 minutes |
| Proposition C and Section 2, isomorphism | `python check_isomorphism.py selftest`, `python check_isomorphism.py instance_n13.txt further/instance_n13_second.txt further/instance_n13_third.txt`, `python check_isomorphism.py instance_n14.txt branch/instance_n14_branch.txt further/instance_n14_second.txt` | the self-test line (200 of 200, 200 of 200); "NOT isomorphic" for every pair; each instance has one isomorphism onto itself | 1 s each |
| The two further instances of size 13, solvers | `python check_instance.py further/instance_n13_second.txt`, `python check_instance.py further/instance_n13_third.txt` | three lines "NO weakly stable matching" each | 2 s each |
| the same, checked refutations | `python rup_check.py formulas/formula_n13_second.cnf refutations/refutation_n13_second_glucose4.drat`, `python rup_check.py formulas/formula_n13_third.cnf refutations/refutation_n13_third_glucose4.drat` | "REFUTATION ACCEPTED" (446 and 737 lemmas) | 26 s each |
| the same, where they come from | `python check_origin.py branch/instance_n14_branch.txt further/instance_n13_third.txt`, `python check_origin.py chain/instance_n15.txt further/instance_n14_second.txt`, `python check_origin.py further/instance_n14_second.txt further/instance_n13_second.txt` | "NOT a plain deletion" for the instances of size 13 (28 of 39 lists equal for the third, 25 of 39 for the second); "PLAIN DELETION" for the instance of size 14 | 1 s each |
| the same, the instance of size 14 the second comes from | `python check_instance.py further/instance_n14_second.txt`, `python rup_check.py formulas/formula_n14_second.cnf refutations/refutation_n14_second_glucose4.drat` | "NO weakly stable matching"; "REFUTATION ACCEPTED" (481 lemmas) | 2 s and about 30 s |
| the same, deletions | `python check_deletions.py further/instance_n13_second.txt`, `python check_deletions.py further/instance_n13_third.txt` | "2197 give an instance WITH a weakly stable matching ...; 0 give an instance for which the solver finds none", for each | 4 to 7 minutes each |
| Theorem A, Proposition C and the further instances, separately written verifier | `python independent/independent_verifier_1.py instance_n13.txt branch/instance_n14_branch.txt further/instance_n13_second.txt further/instance_n13_third.txt further/instance_n14_second.txt` | a self-test line (76 random instances), then one line per file: "UNSAT" by three solvers for all five instances | 30 s |
| Theorems A and B, Propositions 5 (d) and C, second separately written verifier | `python independent/independent_verifier_2.py instance instance_n13.txt --z3 --least`, `... structure structure_n13.txt --z3 --minimal`, `... chain chain/instance_n15.txt branch/instance_n14_branch.txt`, `... refutation formulas/formula_n13.cnf refutations/refutation_n13_glucose4.drat` (the exact command lines are in `outputs/independent_verifier_2_n13_timed.txt`) | "unsatisfiable" by three solvers and by Z3, own refutation accepted (754 lemmas), least number of blocking triples 1; no weakly stable matching for the four other instances; for the tops a formula with 507 variables and 8447 clauses, unsatisfiable, and 39 of 39 for the shortened tops; the deletion that gives the second instance of size 14; "ACCEPTED" for the eight refutation files | 6 minutes in all |
| No short case analysis found | `python case_count.py structure_n13.txt` | five lines "more than 3000 (stopped)" | 6 s |
| A matching with exactly one blocking triple | `python brute.py one instance_n13.txt "3 0 11 8 5 6 4 9 10 1 2 7 12" "0 1 9 2 4 3 7 8 6 5 11 10 12"` | "has 1 blocking triples, first (man, woman, dog) = (11, 12, 1)" | 1 s |

## One command per statement: sizes 14 to 19

Saved outputs: `outputs/run_main.txt`, `run_rest.txt`, `run_reduced.txt`, `deletions_n15.txt`, `controls.txt`, `control_structure_n20.txt`, `case_count.txt`, `one_blocking_triple.txt`, `independent_verifier_1.txt`, `independent_verifier_2_timed.txt`.

| Statement | Command | Expected output | Time |
|---|---|---|---|
| Theorem 1, solvers | `python check_instance.py instance_n14.txt` | three lines "NO weakly stable matching (formula unsatisfiable)" | 2 s |
| Theorem 1, checked refutation | `python rup_check.py formulas/formula_n14.cnf refutations/refutation_n14_glucose4.drat` | "REFUTATION ACCEPTED" (578 lemmas) | 46 s |
| the same, second solver | `python rup_check.py formulas/formula_n14.cnf refutations/refutation_n14_lingeling.drat` | "REFUTATION ACCEPTED" (889 lemmas) | 39 s |
| Theorem 2, solvers | `python check_structure.py structure_n14.txt` | three lines "NO completion has a weakly stable matching" | 4 s |
| Theorem 2, checked refutation | `python rup_check.py formulas/formula_structure_n14.cnf refutations/refutation_structure_n14_glucose4.drat` | "REFUTATION ACCEPTED" (769 lemmas) | 51 s |
| Theorem 2, reduced system | `python check_reduced.py structure_n14.txt` | three lines "the system has NO solution" (213 values, 1897 clauses, 125 triples) | 1 s |
| Theorem 2, reduced system, checked refutation | `python rup_check.py formulas/formula_reduced_n14.cnf refutations/refutation_reduced_n14_glucose4.drat` | "REFUTATION ACCEPTED" (383 lemmas) | 10 s |
| Proposition 4, the chain is a chain | `python check_chain.py` | five lines "size k -> k-1: delete ..." | 2 s |
| Proposition 4, each instance (n = 15, ..., 19) | `python check_instance.py chain/instance_n15.txt` | three lines "NO weakly stable matching" | 2 to 3 s each |
| Proposition 4, checked refutations | `python rup_check.py formulas/formula_n15.cnf refutations/refutation_n15_glucose4.drat` | "REFUTATION ACCEPTED" (518, 1090, 1151, 1251, 1849 lemmas for n = 15, ..., 19) | 26 to 61 s each |
| Theorem 1 and Proposition 4, separately written verifier | `python independent/independent_verifier_1.py instance_n14.txt chain/instance_n15.txt chain/instance_n16.txt chain/instance_n17.txt chain/instance_n18.txt chain/instance_n19.txt controls/control_sat_n14.txt controls/lerner_n20_rebuilt.txt` | a self-test line (76 random instances), then one line per file: "UNSAT" by three solvers for the six instances and for Lerner's, "SAT, blocking triples of returned matching = 0" for the control | 67 s |
| Theorems 1 and 2, Propositions 4 and 5 (b), second separately written verifier | `python independent/independent_verifier_2.py selftest`, then `... instance instance_n14.txt --z3 --least`, `... instance chain/instance_n15.txt ... chain/instance_n19.txt`, `... structure structure_n14.txt --z3 --minimal`, `... chain chain/instance_n19.txt ... chain/instance_n15.txt instance_n14.txt`, `... refutation formulas/formula_n14.cnf refutations/refutation_n14_glucose4.drat` (the exact command lines are in `outputs/independent_verifier_2_timed.txt`) | "unsatisfiable" by three solvers and by Z3, own refutation accepted, least number of blocking triples 1; 41 of 41 for the shortened tops; the five deletions of the chain; "accepted" for the refutation files | 5 minutes in all (self-test 92 s) |
| No short case analysis found | `python case_count.py structure_n14.txt` | five lines "more than 3000 (stopped)" | 10 s |
| Proposition 5 (a) | `python check_deletions.py instance_n14.txt` | "2744 give an instance WITH a weakly stable matching ...; 0 give an instance for which the solver finds none" | 7 minutes |
| Remark after Proposition 5 (deletions from the instance of size 15) | `python check_deletions.py chain/instance_n15.txt` | "3367 give an instance WITH a weakly stable matching ...; 8 give an instance for which the solver finds none", with the eight deletions listed; the first, (12, 10, 10), gives `instance_n14.txt` | 8 minutes |
| Proposition 5 (b) | `python check_structure.py structure_n14.txt --minimal` | "41 lists have a nonempty top; ... 41 of them admit a completion with a weakly stable matching" | 1 minute |
| Controls of the formula | `python controls.py` | four lines: 55 random instances agree with plain enumeration; the control of size 14 has a matching; Lerner's instance has none; the refutation checker rejects three things that are not refutations | 1 minute |
| Control of the structure formula | `python check_structure.py controls/lerner_n20_structure.txt` | three lines "NO completion has a weakly stable matching" | 15 s |
| A matching with exactly one blocking triple | `python brute.py one instance_n14.txt "2 1 4 3 5 6 0 7 8 9 12 11 13 10" "5 8 2 3 10 4 9 6 0 7 13 11 1 12"` | "has 1 blocking triples, first (man, woman, dog) = (0, 0, 1)" | 1 s |

To write a formula again, add a file name: `python check_instance.py instance_n13.txt formulas/formula_n13.cnf`, `python check_structure.py structure_n13.txt formulas/formula_structure_n13.cnf`, `python check_reduced.py structure_n13.txt formulas/formula_reduced_n13.cnf` (and the same with 14). To produce a refutation again: `python make_refutation.py formulas/formula_n13.cnf refutations/refutation_n13_glucose4.drat glucose4` (the file may differ from the saved one with another version of the solver; any refutation that `rup_check.py` accepts will do).

The formula and refutation files are in standard formats. With a standard checker installed: `drat-trim formulas/formula_n13.cnf refutations/refutation_n13_glucose4.drat`. This was not run for the paper.

## What each check establishes

- `check_instance.py`: the formula F(I) of the paper is unsatisfiable according to a solver. By Proposition 6 of the paper, F(I) is satisfiable exactly when I has a weakly stable matching.
- `check_structure.py`: the formula G(T) is unsatisfiable according to a solver; by Proposition 7, G(T) is satisfiable exactly when some completion of the tops has a weakly stable matching. `check_reduced.py`: the reduced system has no solution; by Proposition 8 this again excludes every completion.
- `rup_check.py`: the formula is unsatisfiable, with no trust in a solver: every clause of the refutation follows by unit propagation from the formula and the earlier clauses, and the last clause is empty. Trust is in the 60 lines of this checker and in the formula builder.
- `controls.py`: the formula builder agrees with plain enumeration of all matchings on 55 small instances (same number of weakly stable matchings), the checker answers correctly on an instance with and an instance without a weakly stable matching, and `rup_check.py` rejects the second half of a refutation taken alone, the bare empty clause, and a refutation used against a satisfiable formula.
- `check_deletions.py` and `check_structure.py --minimal`: existence statements; every matching found is tested with the definition (`blocking_triples` in `check_instance.py`), so the answers do not depend on a solver or on a formula.
- `check_chain.py`, `check_origin.py` and `check_isomorphism.py`: comparisons of lists, no solver. "Inherited top" refers to our rebuild of Lerner's structure (`controls/lerner_n20_structure.txt`).

What is not here: a proof for a human reader; a run of a standard or formally verified proof checker; anything about sizes 6 to 12; the search programs.
