#!/bin/bash
# own encoding (sym_own.py) on every class: R subclasses from the smallest matchings list up, then C2.
# R24 and R18 were done first with MapleChrono (out_own_first.txt); the rest with CaDiCaL 1.9.5, which is faster.
cd "$(dirname "$0")"
for i in 23 17 9 19 13 22 20 21 16 8 15 7 12 0 2 11 6 14 10 5 4 1 3; do
  t=$(python -c "import json; print(json.dumps(json.load(open('../runs/r_tops6.json'))[$i], separators=(',',':')))" | tr -d '\r')
  echo -n "R$i: "; python sym_own.py check R ../runs/rsplit6_$i.matchings.json "tops=$t" solver=cadical195 2>&1 | grep -v "^c "
done
echo -n "C2: "; python sym_own.py check C2 ../runs/n6_C2.matchings.json solver=cadical195 2>&1 | grep -v "^c "
echo DONE
