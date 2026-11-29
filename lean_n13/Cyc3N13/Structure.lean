import Cyc3N13.Statement
import Cyc3N13.Tops

/-!
# The stronger statement: only the tops of the lists are fixed

For every agent a top is fixed in `Cyc3N13.Tops`: a beginning of its list (the header of that file says how
the tops were chosen).
A gain is *definite* when the offered agent is on the top and the present partner is below it on the top or
not on the top at all.  With `rank` (position in the list, the length of the list for an absent agent) this is
`rank top offered < rank top partner`.  A triple of three definite gains blocks under every way of
completing the lists (`rank_lt_of_prefix`).
-/

namespace Cyc3N13

/-- The top of the list of man `m`. -/
def menTop (m : Fin 13) : List (Fin 13) := menT.getD m.val []

/-- The top of the list of woman `w`. -/
def womenTop (w : Fin 13) : List (Fin 13) := womenT.getD w.val []

/-- The top of the list of dog `d`. -/
def dogsTop (d : Fin 13) : List (Fin 13) := dogsT.getD d.val []

/-- The triple `(m, w, d)` blocks the matching `(σ, τ)` by three definite gains. -/
def DefBlocks (σ τ : Fin 13 → Fin 13) (m w d : Fin 13) : Prop :=
  rank (menTop m) w < rank (menTop m) (σ m) ∧
  rank (womenTop w) d < rank (womenTop w) (τ w) ∧
  ∀ m', τ (σ m') = d → rank (dogsTop d) m < rank (dogsTop d) m'

/-- What `rank t b < rank t c` says: `b` is on the list `t`, and ... -/
theorem mem_of_rank_lt {t : List (Fin 13)} {b c : Fin 13} (h : rank t b < rank t c) : b ∈ t := by
  unfold rank at h
  have hc : t.idxOf c ≤ t.length := List.idxOf_le_length
  exact List.idxOf_lt_length_iff.1 (by omega)

/-- ... an agent that is not on the list counts as worse than every agent on it. -/
theorem rank_lt_of_not_mem {t : List (Fin 13)} {b c : Fin 13} (hb : b ∈ t) (hc : c ∉ t) :
    rank t b < rank t c := by
  unfold rank
  have h1 : t.idxOf b < t.length := List.idxOf_lt_length_iff.2 hb
  have h2 : ¬ t.idxOf c < t.length := fun h => hc (List.idxOf_lt_length_iff.1 h)
  omega

/-- A definite gain is a strict gain for every list that begins with the top. -/
theorem rank_lt_of_prefix {t l : List (Fin 13)} (h : t <+: l) {b c : Fin 13}
    (hlt : rank t b < rank t c) : rank l b < rank l c := by
  obtain ⟨s, rfl⟩ := h
  have hb : b ∈ t := mem_of_rank_lt hlt
  unfold rank at hlt ⊢
  rw [List.idxOf_append, List.idxOf_append, if_pos hb]
  split
  · exact hlt
  · have : t.idxOf b < t.length := List.idxOf_lt_length_iff.2 hb
    omega

/-- Every top is the beginning of the corresponding list of the instance. -/
theorem tops_prefix :
    (∀ m, menTop m <+: men m) ∧ (∀ w, womenTop w <+: women w) ∧ (∀ d, dogsTop d <+: dogs d) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Cyc3N13
