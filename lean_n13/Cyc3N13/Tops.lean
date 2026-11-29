/-
The tops: for every agent a beginning of its list (141 entries in all; 88 triples (m, w, d) with w on the
top of m, d on the top of w, m on the top of d).
Row i of `menT` is the top of man i (women, best first); `womenT`: women over dogs; `dogsT`: dogs over men.
Chosen by the kit (`cyc3kit.trim_tops`): for one list after the other (men, women, dogs; agents in
order) the shortest beginning for which a SAT solver still finds the formula of the tops unsatisfiable.
Nothing about this choice is assumed: `tops_prefix` is proved in Lean, and the kernel checks a refutation
of the formula made from these tops.  The choice depends on the order of the lists; it is not claimed
to be the smallest possible.
-/
namespace Cyc3N13

def menT : List (List (Fin 13)) := [
  [0, 2, 3, 4, 1],
  [1, 0, 10, 11],
  [1, 10, 11],
  [3],
  [0, 5, 3],
  [0, 5, 6, 3],
  [5, 6, 3],
  [7, 8],
  [7, 8, 9],
  [1, 12, 11, 10],
  [2, 12, 11, 10],
  [12, 11, 10, 9, 8, 7, 6, 5, 4],
  [12, 11, 10, 9, 8, 7, 6, 5, 4]]

def womenT : List (List (Fin 13)) := [
  [0, 1, 3, 4],
  [1, 2, 0, 7, 8],
  [2, 9, 12, 11],
  [1, 12, 11, 10, 2, 9],
  [12, 11],
  [3, 4],
  [4],
  [0, 5],
  [0, 5, 6],
  [5, 6],
  [10, 11, 12, 9, 8],
  [10, 12, 11],
  [1, 2, 12, 11]]

def dogsT : List (List (Fin 13)) := [
  [1, 7, 8],
  [0, 1, 11, 12],
  [0, 2, 11, 12],
  [4, 5],
  [4, 5, 6],
  [7, 8],
  [8],
  [9],
  [9],
  [10, 12, 11, 9, 8, 7, 6, 5, 4, 3],
  [1, 2, 12, 11, 10, 9],
  [12, 11, 10, 9],
  [12, 11, 10]]

end Cyc3N13
