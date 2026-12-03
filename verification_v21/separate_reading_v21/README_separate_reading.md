# Separate reading for version 2.1: programs and outputs

These files come from a separate reading of the statements new in version 2.1: the general padding proposition, the instances of sizes 8 to 12, the second instance of size 7, and the size-6 report. The reader's programs were written from the definitions in Section 1 of the paper, without reading the checking programs of the verification package. They share nothing with those programs except the instance files they read.

Like all programs of this work they were written with the same AI system, and they are not verified. The outputs are evidence, not proof.

## What is needed

- Python 3.11 with `numpy`, `numba` and `python-sat` (PySAT).
- For the two shell scripts only: Lean 4 v4.33.1, which ships CaDiCaL 2.1.2. Set `LEAN_BIN` to the folder that holds `lean` and `cadical` if it is not the default elan location.

## Input files

| Name used below | What it is |
|---|---|
| `I7` | the instance I_7 of the paper (`instance_n7.txt`) |
| `SECOND` | the second instance of size 7 (`instance_n7_core5.txt`) |
| `PADDED` | the folder holding `pad_n8.txt` … `pad_n12.txt` and `pad5_n8.txt` |
| `CORES` | the list of 24 minimal unsolvable instances of size 3 (`cores3.json`) |
| `FOUND` | the instance recorded by the search (`n7_c5.FOUND.json`) |
| `FORMULA6` | the size-6 formula of core 22 (`n6_c22.cnf`) |
| `CHECKLRAT` | the Lean file that calls the LRAT checker (`CheckLRAT.lean`) |

Give each as a path, relative or absolute. Run every command from the folder of these programs.

## Input files as read for the saved outputs (SHA-256)

| Name | File | SHA-256 |
|---|---|---|
| `I7` | `instance_n7.txt` | `5194cf70566a2898ba8526ca502db80dae8da3620c20b0eafefdc00b10cd95a7` |
| `SECOND` | `instance_n7_core5.txt` | `ca9c8e0818cf37b95ee63242b280e8c98e58f14b48bf0943c46bf85529c51671` |
| `in PADDED` | `pad_n8.txt` | `ccfeac1de3b509fd4c985ee24b94e2e0be6d3b6296db06dd449aefa6a9728431` |
| `in PADDED` | `pad_n9.txt` | `054fe5f7e4759a10ac44925544dfdc51f8b503e65e7c1863390178870ef59c28` |
| `in PADDED` | `pad_n10.txt` | `5b3f43e477a9ea41a46bdb4f435c46206c7e62f601ba4cc866d08e7b30988c87` |
| `in PADDED` | `pad_n11.txt` | `b68f2c89fef1d51aaae499aa09be1fb9d03ed360fd9b0589bff1d8d33444c6a9` |
| `in PADDED` | `pad_n12.txt` | `00586cf3b9421808ea263f7be6135dc67bd8737043347299d7d09cad207bbb5c` |
| `in PADDED` | `pad5_n8.txt` | `992eb4a2f4cb05fdb00ab8f55399b787757ad4fa3e719c745d3a9deb67508721` |
| `CORES` | `cores3.json` | `32b8e1aaeacd425270c409c72ca1ea590145014e4d6d21e7da08b1979140768c` |
| `FOUND` | `n7_c5.FOUND.json` | `575159d7449660411f7355ea8979263c479353f52eedaa783d1d47d725208e43` |
| `FORMULA6` | `n6_c22.cnf` | `153ce9517a3578727085146425ce6b3d7c9a26d01d58daf60aa752f19a6dae86` |
| `CHECKLRAT` | `CheckLRAT.lean` | `0143afa3b73b40421b9f78b999b83fe18acb0856e68f9a1de0f862ea4841beed` |

The programs read only the list lines of an instance file (lines of the form `man 0: …`). Comment lines, which begin with `#`, are skipped, so a change of a header line changes the hash of the file but not any output.

## Programs, commands and outputs

| Program | Needs | Command | Saved output | Time on our machine |
|---|---|---|---|---|
| `own_cyc3.py` | – | (library: enumeration, backtracking search, formula; used by the others) | – | – |
| `cores_own.py` | – | (library: instances of size 3 with incomplete lists) | – | – |
| `t0_controls.py` | `I7` | `python t0_controls.py I7` | `out_t0_controls.txt` | 2 minutes |
| `t4_core5.py` | `I7`, `SECOND`, `CORES` | `python t4_core5.py I7 SECOND CORES` | `out_t4_core5.txt` | 3 minutes |
| `t4b_found_file.py` | `FOUND`, `SECOND` | `python t4b_found_file.py FOUND SECOND` | `out_found_file.txt` | seconds |
| `t5a_lemma.py` | `I7`, `SECOND` | `python t5a_lemma.py I7 SECOND 150` | `out_t5a_lemma.txt` | 12 minutes |
| `t5b_padded.py` | `I7`, `SECOND`, `PADDED` | `python t5b_padded.py I7 SECOND PADDED enum` | `out_t5b_padded.txt` | 40 minutes (without `enum`: 12 minutes) |
| `write_own_cnf.py` | one instance file | `python write_own_cnf.py INSTANCE OUT.cnf` | (called by the next script) | seconds |
| `run_lrat_own.sh` | `SECOND`, `PADDED`, `CHECKLRAT` | `bash run_lrat_own.sh SECOND PADDED CHECKLRAT` | `out_lrat_own_formulas.txt`, and the folder `own_formulas` | 1 minute |
| `run_lrat_core22.sh` | `FORMULA6`, `CHECKLRAT`, an empty work folder | `bash run_lrat_core22.sh FORMULA6 CHECKLRAT WORKDIR` | `out_lrat_core22.txt` | 7 minutes |

A single instance can also be tested directly: `python own_cyc3.py INSTANCE`.

## What each output shows

- `out_t0_controls.txt`: the reader's three methods agree with each other and with a count made directly from the definition on random instances, and they reproduce the published numbers for I_7 (25,401,600 matchings, none weakly stable, 4,334 with exactly one blocking triple).
- `out_t4_core5.txt`: the second instance of size 7 has no weakly stable matching (all matchings enumerated; exhaustive search; four solvers). It is not isomorphic to I_7, also with the sides rotated. Exactly one choice of three men, three women and three dogs has an unsolvable instance of size 3 at the top of its lists; with 16 entries it is minimal and is core 5 of the list.
- `out_found_file.txt`: the instance recorded by the search is the instance of the file.
- `out_t5a_lemma.txt`: tests of the padding proposition. Part 1 follows the proof on small instances; Part 2 pads the two instances of size 7 with random lists for the three new agents; Part 3 is a control in which the hypothesis is dropped.
- `out_t5b_padded.txt`: each padded file is a padding of the instance before it, and none has a weakly stable matching (three solvers for all; exhaustive search for sizes 8 to 10; all 1,625,702,400 matchings enumerated for the two files of size 8).
- `out_lrat_own_formulas.txt` and `own_formulas`: for the second instance of size 7 and the six padded files, the reader's own formula, a refutation in the LRAT format, and its acceptance by the LRAT checker of Lean's standard library.
- `out_lrat_core22.txt`: the LRAT check of the size-6 formula of core 22, rerun, with two controls.

## Limits

- The programs are not verified, and no proof assistant checked them. Lean's LRAT checker was run as a compiled program through `CheckLRAT.lean`, whose reader of the formula file is not verified.
- Sizes 11 and 12 are decided by solvers and by the LRAT check only.
- For size 6 only the formula of core 22 was rechecked here. That the formula says what it is meant to say rests on the program that wrote it, which this reading did not examine.
- The random tests use fixed seeds; another seed gives other instances.
