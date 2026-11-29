import Cyc3.Statement
import Cyc3.Tops

/-!
# The stronger statement: only the tops of the lists are prescribed

For every agent a top is prescribed (`Cyc3.Tops`, 171 entries in all): the beginning of its list.
A gain is *definite* when the offered agent is on the top and the present partner is below it on the top or
not on the top at all.  With `rank` (position in the list, the length of the list for an absent agent) this is
`rank top offered < rank top partner`.  A triple of three definite gains blocks under every way of
completing the lists (`rank_lt_of_prefix`).
-/

namespace Cyc3

/-- The prescribed top of the list of man `m`. -/
def menTop (m : Fin 14) : List (Fin 14) := menT.getD m.val []

/-- The prescribed top of the list of woman `w`. -/
def womenTop (w : Fin 14) : List (Fin 14) := womenT.getD w.val []

/-- The prescribed top of the list of dog `d`. -/
def dogsTop (d : Fin 14) : List (Fin 14) := dogsT.getD d.val []

/-- The triple `(m, w, d)` blocks the matching `(σ, τ)` by three definite gains. -/
def DefBlocks (σ τ : Fin 14 → Fin 14) (m w d : Fin 14) : Prop :=
  rank (menTop m) w < rank (menTop m) (σ m) ∧
  rank (womenTop w) d < rank (womenTop w) (τ w) ∧
  ∀ m', τ (σ m') = d → rank (dogsTop d) m < rank (dogsTop d) m'

/-- What `rank t b < rank t c` says: `b` is on the list `t`, and ... -/
theorem mem_of_rank_lt {t : List (Fin 14)} {b c : Fin 14} (h : rank t b < rank t c) : b ∈ t := by
  unfold rank at h
  have hc : t.idxOf c ≤ t.length := List.idxOf_le_length
  exact List.idxOf_lt_length_iff.1 (by omega)

/-- ... an agent that is not on the list counts as worse than every agent on it. -/
theorem rank_lt_of_not_mem {t : List (Fin 14)} {b c : Fin 14} (hb : b ∈ t) (hc : c ∉ t) :
    rank t b < rank t c := by
  unfold rank
  have h1 : t.idxOf b < t.length := List.idxOf_lt_length_iff.2 hb
  have h2 : ¬ t.idxOf c < t.length := fun h => hc (List.idxOf_lt_length_iff.1 h)
  omega

/-- A definite gain is a strict gain for every list that begins with the top. -/
theorem rank_lt_of_prefix {t l : List (Fin 14)} (h : t <+: l) {b c : Fin 14}
    (hlt : rank t b < rank t c) : rank l b < rank l c := by
  obtain ⟨s, rfl⟩ := h
  have hb : b ∈ t := mem_of_rank_lt hlt
  unfold rank at hlt ⊢
  rw [List.idxOf_append, List.idxOf_append, if_pos hb]
  split
  · exact hlt
  · have : t.idxOf b < t.length := List.idxOf_lt_length_iff.2 hb
    omega

/-- Every prescribed top is the beginning of the corresponding list of the instance. -/
theorem tops_prefix :
    (∀ m, menTop m <+: men m) ∧ (∀ w, womenTop w <+: women w) ∧ (∀ d, dogsTop d <+: dogs d) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Cyc3
