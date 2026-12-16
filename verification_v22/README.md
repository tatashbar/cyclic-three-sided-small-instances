# verification_v22: the entries that matter at size 7 (Proposition K)

`tops_n7/` holds:

- `check_tops_n7.py`: the check, without solver. It enumerates all 25,401,600 matchings for each of the three
  systems of tops, and checks every line of the two witness files from the definition.
- `witnesses_I7.txt` (22 lines), `witnesses_second.txt` (21 lines): shorter choices of tops, each with an instance
  that begins with them and a weakly stable matching of it.
- `tops_n7_solver.py`: finds all minimal systems of tops with a solver and writes the two witness files.
- `output_check.txt`, `output_solver.txt`: saved outputs.

Run from this folder, with Python 3 (NumPy and Numba for the first program, python-sat 1.9.dev25 for the second):

```
python -I tops_n7/check_tops_n7.py
python -I tops_n7/tops_n7_solver.py
```

The first takes about a quarter of a minute, the second a few seconds. The last line of the first is

```
  21 shorter choices, each with an instance that has a weakly stable matching: all correct; the 1 system(s) above are exactly the minimal ones
```

The length of a top counts the entries at the beginning of a list that are prescribed; a top of six entries fixes the
whole list. All programs were written with the same AI system. Nothing here is in Lean.
