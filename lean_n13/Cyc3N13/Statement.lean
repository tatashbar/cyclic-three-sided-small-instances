import Cyc3N13.Data

/-!
# Three-sided stable matching with cyclic preferences: the statement

Men rank women, women rank dogs, dogs rank men (complete strict lists, `Cyc3N13.Data`).
A matching is given by `σ` (the woman of each man) and `τ` (the dog of each woman), both bijections;
its triples are `(m, σ m, τ (σ m))`.
A triple `(m, w, d)` blocks the matching when `m` ranks `w` strictly above his woman, `w` ranks `d`
strictly above her dog, and `d` ranks `m` strictly above its man.
-/

namespace Cyc3N13

/-- The list of man `m` over the women, best first. -/
def men (m : Fin 13) : List (Fin 13) := menL.getD m.val []

/-- The list of woman `w` over the dogs, best first. -/
def women (w : Fin 13) : List (Fin 13) := womenL.getD w.val []

/-- The list of dog `d` over the men, best first. -/
def dogs (d : Fin 13) : List (Fin 13) := dogsL.getD d.val []

/-- Position of `a` in the list `l` (0 = best). -/
def rank (l : List (Fin 13)) (a : Fin 13) : Nat := l.idxOf a

/-- `f` is a bijection of `Fin 13`. -/
def Bijective (f : Fin 13 → Fin 13) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b)

/-- The triple `(m, w, d)` blocks the matching `(σ, τ)`: three strict preferences.
The man of dog `d` is the man `m'` with `τ (σ m') = d`. -/
def Blocks (σ τ : Fin 13 → Fin 13) (m w d : Fin 13) : Prop :=
  rank (men m) w < rank (men m) (σ m) ∧
  rank (women w) d < rank (women w) (τ w) ∧
  ∀ m', τ (σ m') = d → rank (dogs d) m < rank (dogs d) m'

/-- Every list contains every agent of the next side (so each list is a permutation of `Fin 13`,
its length being 13, see `lists_length`). -/
theorem lists_complete :
    (∀ m w, w ∈ men m) ∧ (∀ w d, d ∈ women w) ∧ (∀ d m, m ∈ dogs d) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem lists_length :
    (∀ m, (men m).length = 13) ∧ (∀ w, (women w).length = 13) ∧ (∀ d, (dogs d).length = 13) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Cyc3N13
