# Verification package: the instance of size 7 with no weakly stable matching

This folder belongs to version 2.0 of the note "An instance of size 7 with no weakly stable matching for
three-sided matching with cyclic preferences" (Tohid Atashbar, December 2026; not yet peer reviewed). It
contains every program and every output named in the paragraph "How the Main Theorem is verified" of the paper
and in its list.

**Statement (Main Theorem of the paper).** In `instance_n7.txt` (7 men, 7 women, 7 dogs; every man ranks all
women, every woman all dogs, every dog all men; strict lists, best first) every one of the (7!)^2 = 25,401,600
matchings has a blocking triple: a man, a woman and a dog such that the man prefers that woman to his own, the
woman that dog to her own, and the dog that man to its own, all strictly. So the instance has no weakly stable
matching. Since a weakly stable matching always exists up to size 5 (Boros, Gurvich, Jaslar and Krasner;
Eriksson, Sjöstrand and Strimling; Pashkovich and Poirrier), the least size without one is 6 or 7.

This is a computation, not a formal proof. All programs here were written with the same AI system; they share
no code beyond what is said below, but they may share blind spots.

Software used for the saved outputs: Python 3.11.0, python-sat 1.9.dev25 (CaDiCaL 1.5.3, Glucose 4.1,
MiniSat 2.2, Lingeling), numpy 2.4.2, numba 0.68.1 (optional for `brute.py`), z3 (only in `independent/`),
Lean 4 v4.33.1 (its bundled CaDiCaL 2.1.2 and the LRAT checker of its standard library). Times were measured
on a shared desktop busy with other jobs.

## Files

| File or folder | Content |
|---|---|
| `instance_n7.txt` | The instance, as printed in Table 1 of the paper. The header gives the names of the nine core agents in Lerner's notation; `f3` to `f6` are the agents outside the core. |
| `brute.py` | The definition applied to all (n!)^2 matchings; no formula, no solver. Unchanged from the folder `verification/` of versions 1.0 to 1.2. |
| `check_instance.py` | Builds the formula F of the paper (Proposition 6 there: F is satisfiable exactly when a weakly stable matching exists), asks three solvers, writes F. Unchanged from `verification/`. |
| `formulas/F_n7.cnf` | F for this instance: 294 variables, 1,757 clauses. |
| `refutations/F_n7_cadical.lrat` | Refutation of F in the LRAT format, written by CaDiCaL 2.1.2 (1,011 steps). |
| `lean_lrat/CheckLRAT.lean` | Reads a formula file and an LRAT file and runs `Std.Tactic.BVDecide.LRAT.check` from Lean 4's standard library, which is proved sound in Lean. Only the reader of the formula file is new code, and it is not verified. |
| `refutations/F_n7_glucose4.drat` | Refutation of F in the DRAT format, written by Glucose 4.1 (1,196 clauses). |
| `rup_check.py`, `make_refutation.py` | The checker of DRAT refutations by unit propagation (no solver) and the script that wrote the Glucose refutation. Unchanged from `verification/`. |
| `independent/independent_verifier_2.py` | A verifier written separately from the definition: own reader, own formula, own refutation checker, Z3. Unchanged from `verification/independent/`. |
| `check_near_miss.py` | A matching with exactly one blocking triple. |
| `deletions/` | `witnesses.txt`: for each of the 343 ways to delete one man, one woman and one dog, a weakly stable matching of the remaining instance of size 6. `check_witnesses.py` checks them from the definition, without solver; `make_witnesses.py` wrote the file. |
| `search_checker/` | `verify_instance_bf.py`, the exhaustive checker written with the search that found the instance, its input file and `output.txt`. |
| `separate_exhaustive_check/` | `exhaustive_check_n7.py`, a separate exhaustive check written from the definition, and `output.txt`. |
| `separate_reading/` | The programs and outputs of a separate verification, written from the definition without use of the other programs here: `sr_core.py` and `sr_sat.py` (three counting methods), `run_main.py`, `run_plain_python.py`, `run_controls.py`, `run_cores.py`, `run_extra.py`, `run_padding.py`, each with its output file `out_*.txt`. |
| `outputs/` | Saved output of commands 1 to 7 below. |

## One command per check

Run commands 1 to 9 in this folder and commands 10 to 15 in `separate_reading/`.

**The Main Theorem, by enumeration (rests on the definition only)**

1. `python brute.py all instance_n7.txt`
   Output: `25401600 matchings enumerated, 0 with no blocking triple` (4 to 17 s with numba). Saved: `outputs/brute_all.txt`.
8. `python search_checker/verify_instance_bf.py search_checker/instance_n7.json`
   The checker written with the search: all 25,401,600 matchings, none weakly stable. Saved: `search_checker/output.txt`.
9. `python separate_exhaustive_check/exhaustive_check_n7.py instance_n7.txt`
   A separate exhaustive check: all 25,401,600 matchings, none weakly stable. Saved: `separate_exhaustive_check/output.txt`.
10. `python run_main.py ../instance_n7.txt` (in `separate_reading/`, about 40 s)
    Three methods: a search that builds a matching triple by triple and abandons it as soon as three placed agents block, run from each of the three sides (no weakly stable matching; 4,334 matchings with exactly one blocking triple); all pairs of permutations without pruning (25,401,600 enumerated; none with no blocking triple, 4,334 with one, 16,843 with two, at most 121); and a formula of its own (147 variables, 10,250 clauses), unsatisfiable according to CaDiCaL, Glucose, MiniSat and Lingeling. Saved: `out_main.txt`.
11. `python run_plain_python.py ../instance_n7.txt` (in `separate_reading/`)
    The first method from the men's side, without compiler: no weakly stable matching. Saved: `out_plain_python.txt`.

**The Main Theorem, by formulas (rest on Proposition 6 of the paper, or on the separately written formula of command 5)**

2. `python check_instance.py instance_n7.txt formulas/F_n7.cnf`
   Output: CaDiCaL 1.5.3, Glucose 4.1, MiniSat 2.2: `NO weakly stable matching (formula unsatisfiable)`. Saved: `outputs/check_instance.txt`.
3. `cadical --lrat=true --binary=false formulas/F_n7.cnf refutations/F_n7_cadical.lrat` (CaDiCaL 2.1.2 from the Lean toolchain), then
   `lean --run lean_lrat/CheckLRAT.lean formulas/F_n7.cnf refutations/F_n7_cadical.lrat`
   Output: `Lean verified LRAT checker: ACCEPTED (the formula is unsatisfiable)` (about 95 s, mostly loading Lean). Control: the same refutation cut to its first 300 lines is `REJECTED`. Saved: `outputs/cadical_lrat.txt`, `outputs/lean_lrat_check.txt`, `outputs/lean_lrat_control_truncated.txt`.
4. `python rup_check.py formulas/F_n7.cnf refutations/F_n7_glucose4.drat`
   Output: `REFUTATION ACCEPTED` (6 s). Saved: `outputs/rup_check.txt` (and `outputs/make_refutation.txt` for the script that wrote the refutation).
5. `python independent/independent_verifier_2.py instance instance_n7.txt --z3 --least`
   Output: own formula with 147 variables and 1,610 clauses; three solvers and Z3 unsatisfiable; its own refutation of 763 clauses accepted by its own checker; least number of blocking triples 1. Saved: `outputs/independent_verifier_2.txt`.

**Proposition D of the paper (further facts)**

6. `python check_near_miss.py instance_n7.txt`
   The matching (man, woman, dog) = (0,2,2), (1,1,1), (2,0,0), (3,4,5), (4,3,3), (5,5,4), (6,6,6) has exactly one blocking triple, (man 0, woman 4, dog 3). Saved: `outputs/check_near_miss.txt`.
7. `cd deletions` and `python check_witnesses.py ../instance_n7.txt witnesses.txt`
   Output: all 343 deletions have the weakly stable matching given (1 s). Control: a corrupted matching is rejected with its blocking triple. Saved: `outputs/check_witnesses.txt`, `outputs/check_witnesses_control.txt`, `outputs/make_witnesses.txt`.
12. `python run_cores.py ../instance_n7.txt` (in `separate_reading/`)
    Every choice of three men, three women and three dogs (42,875) and every way of cutting their lists to beginnings that contain only chosen agents (3,172,396 instances with incomplete lists): exactly one choice gives unsolvable ones, the agents 0, 1, 2 of each side with the 16 entries before the bar in Table 1 (and one longer cut of the same lists). No two disjoint cores. Saved: `out_cores.txt`.
13. `python run_extra.py ../instance_n7.txt` (in `separate_reading/`)
    Exactly one renaming, with a rotation of the sides, carries these lists onto the core of Lerner's construction; cutting the last entry of any one of the nine lists gives an instance with a weakly stable matching; no triple in which each agent is the first choice of the previous one. Saved: `out_extra.txt`.

**Controls**

14. `python run_controls.py ../instance_n7.txt` (in `separate_reading/`, about 10 minutes)
    On 60 pseudo-random instances of size 7 the methods agree and every instance has weakly stable matchings (at least 2,532). Of the 126 instances obtained by exchanging two adjacent entries of one list, 91 have a weakly stable matching and 35 have none; none of the 35 is in the list of man 3 or man 4. The same numbers read in another way (lists worst first, lists as ranks, sides in the opposite direction) give instances with weakly stable matchings. The 343 deletions have between 138 and 1,206 weakly stable matchings. The instance has no symmetry; men 3 and 4 have the same list. Saved: `out_controls.txt`.

**Proposition F of the paper (padding), checked on this instance**

15. `python run_padding.py ../instance_n7.txt` (in `separate_reading/`)
    The instance padded once (size 8): no weakly stable matching, by a search over all (8!)^2 matchings and by four solvers. Padded twice (size 9): unsatisfiable according to four solvers. Saved: `out_padding.txt`. The proposition itself is proved in the paper; this is a check of two cases, not a proof.

Commands 1, 8, 9, 10 and 11 rest only on the definition. Commands 1 and 3 are two routes that have nothing
in common: plain enumeration, and a formula whose refutation is accepted by a checker that is proved sound in
Lean.

## How the instance relates to Lerner's construction

- Nine of its lists (those of the agents 0, 1, 2 of each side) begin with the lists of the core of Lerner's
  construction, an unsolvable instance of size 3 with incomplete lists (Lerner, arXiv 2107.10102; Lerner and
  Lerner, arXiv 2101.08223), as do Lerner's instances of sizes 24 and 20 and the instances of sizes 13 and 14
  of the paper. The sides are rotated relative to Lerner's numbering (see the header of the instance file).
- The other four agents of each side are not gadgets attached to single core agents as in that construction.
  They and all lower ranks came out of a counterexample-guided search over the instances of size 7 with that
  core at the top of the nine lists.
- The instance contains one such core, not two. An unpublished result of E. Lerner quoted in the paper (every
  instance of size 6 or 7 with two disjoint cores has a weakly stable matching) therefore does not apply to
  it.

## What is not established

- A proof that a person can follow by hand, or an explanation of why the instance has no weakly stable
  matching. The statement is a finite check of 25,401,600 matchings.
- A Lean proof of the statement. The check of command 3 is a Lean program run with `lean --run` on the files
  (compiled standard-library code, proved sound); it is not a theorem about this instance checked by the Lean
  kernel. The Lean developments of the repository are for sizes 13 and 14 only.
- A check in this folder that is independent of this work. All programs here were written with the same AI
  system. One check made outside this work, with four published constraint models, agrees (paper, version 2.2;
  its files are not here). The standard proof checker drat-trim was not run; the DRAT file is in the standard
  text format so that anyone can do so.
- Which comparisons inside the tops of Proposition K are needed. Which beginnings of the lists force the
  conclusion is settled since version 2.2 (Proposition K, `verification_v22/tops_n7/`); the 16 core entries alone
  do not suffice.
- Size 6. Whether some instance of size 6 has no weakly stable matching is open; it is the only open size. The
  343 deletions of command 7 are deletions from this one instance. The paper reports, without claiming it, a
  computation on the instances of size 6 that have an unsolvable instance of size 3 at the top of nine lists
  (Report E); its files are in verification_v21/size6_report/ (added with version 2.1).
- Sizes 8 to 12. Instances of every size from 7 on follow from this instance by padding (see the paper); the
  instances of sizes 8 to 12 obtained by padding this one, with formulas and refutations accepted by Lean's
  checker, are in verification_v21/padding/ (added with version 2.1).
- How many instances of size 7 without weakly stable matching there are. The search met a second one, not
  isomorphic to this one; it is printed in version 2.1 of the paper, and its files and checks are in
  verification_v21/second_n7/.
- The search itself: its program is included from version 2.1 (verification_v21/size6_report/t2_engine.py),
  with the log of the run that found the second instance (verification_v21/second_n7/search/); the log of the
  run that found this instance is not included. The statement does not depend on either.
- Novelty: we did not find a public instance of size below 13 or a public claim about sizes 6 to 12; see the paper.
- Peer review: none yet.

## Licence

The instance, formula, refutations, outputs and text: CC BY 4.0. The programs: MIT. See `LICENSE` in the
repository.
