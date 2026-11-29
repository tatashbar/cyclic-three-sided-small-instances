/-
The prescribed tops: for every agent the beginning of its list that the proof uses (171 entries in all).
Row i of `menT` is the top of man i (women, best first); `womenT`: women over dogs; `dogsT`: dogs over men.
Written by `tools/make_tops.py` from `structure_n14.txt` (SHA-256 8685857dcf8f3de610f761bbaea833abd4adc67b15a47a724ddcad91fff5bf10),
agents' names replaced by their numbers.
-/
namespace Cyc3

def menT : List (List (Fin 14)) := [
  [0, 2, 3, 4],
  [1, 0, 10, 11],
  [1, 10, 11],
  [],
  [0, 5, 13, 12, 11, 10],
  [0, 5, 6, 13, 12, 11, 10],
  [5, 6, 13, 12, 11, 10],
  [7, 8, 13, 12, 11, 10, 9],
  [7, 8, 9],
  [1, 13, 12, 11, 10],
  [13, 12, 11, 10],
  [2],
  [12, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2],
  [12, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3]]

def womenT : List (List (Fin 14)) := [
  [0, 1, 4, 5],
  [1, 2, 0, 8, 9],
  [2, 13, 12, 11, 10],
  [3, 13],
  [3, 13],
  [4, 5],
  [5],
  [0],
  [0, 6, 7],
  [6, 7],
  [10, 11, 13, 12, 9, 8],
  [10, 13, 12, 11, 9, 8],
  [1, 2, 12, 13, 11],
  [12, 13, 11]]

def dogsT : List (List (Fin 14)) := [
  [1, 7, 8],
  [0, 1, 12, 13],
  [0, 2, 12, 13, 11],
  [0],
  [4, 5],
  [4, 5, 6],
  [7, 8],
  [8],
  [9, 13, 12, 11, 10],
  [9, 10],
  [1, 2, 13, 12, 11, 10, 9],
  [13, 12, 11, 10, 9, 8, 7, 6, 5, 4],
  [12, 13],
  [13, 12, 11, 10]]

end Cyc3
