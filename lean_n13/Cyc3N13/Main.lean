import Cyc3N13.Encoding
import Cyc3N13.Certificate

/-!
# The theorems

* `no_weakly_stable_matching`: the size-13 instance (`Cyc3N13.Data`, `Cyc3N13.Statement`) has no weakly stable
  matching.  This is the headline statement.
* `definitely_blocked`: with only the tops of the lists fixed (`Cyc3N13.Tops`, `Cyc3N13.Structure`), every
  matching has a triple that blocks by three definite gains.
* `no_weakly_stable_matching_structure`: hence no weakly stable matching for ANY lists that begin with the
  fixed tops.  The instance is one such choice (`tops_prefix`).
-/

namespace Cyc3N13

/-- The Lean kernel evaluates the checker on the formula computed from the tops and on the certificate.
No compiled code is used (`decide +kernel` is evaluation by the kernel, not `native_decide`). -/
theorem cert_ok : check (formula.map mask) cert = true := by decide +kernel

/-- Every matching has a triple that blocks by three definite gains (only the fixed tops are used). -/
theorem definitely_blocked (σ τ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ) :
    ∃ m w d, DefBlocks σ τ m w d := by
  apply Classical.byContradiction
  intro hno
  exact unsat_of_check formula cert cert_ok (asg σ τ)
    (formula_holds σ τ hσ hτ (fun m w d h => hno ⟨m, w, d, h⟩))

/-- For any lists `M`, `W`, `D` that begin with the fixed tops, every matching has a blocking triple. -/
theorem no_weakly_stable_matching_structure (M W D : Fin 13 → List (Fin 13))
    (hM : ∀ m, menTop m <+: M m) (hW : ∀ w, womenTop w <+: W w) (hD : ∀ d, dogsTop d <+: D d)
    (σ τ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ) :
    ∃ m w d, rank (M m) w < rank (M m) (σ m) ∧ rank (W w) d < rank (W w) (τ w) ∧
      ∀ m', τ (σ m') = d → rank (D d) m < rank (D d) m' := by
  obtain ⟨m, w, d, h1, h2, h3⟩ := definitely_blocked σ τ hσ hτ
  exact ⟨m, w, d, rank_lt_of_prefix (hM m) h1, rank_lt_of_prefix (hW w) h2,
    fun m' e => rank_lt_of_prefix (hD d) (h3 m' e)⟩

/-- **The instance has no weakly stable matching**: every matching of the instance has a blocking triple. -/
theorem no_weakly_stable_matching (σ τ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ) :
    ∃ m w d, Blocks σ τ m w d :=
  no_weakly_stable_matching_structure men women dogs tops_prefix.1 tops_prefix.2.1 tops_prefix.2.2
    σ τ hσ hτ

/-- The same statement with the man of each dog given by a function `ρ` (`ρ (τ (σ m)) = m` for every
man `m`): dog `d` ranks `m` strictly above its man `ρ d`. -/
theorem no_weakly_stable_matching_inv (σ τ ρ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ)
    (hρ : ∀ m, ρ (τ (σ m)) = m) :
    ∃ m w d, rank (men m) w < rank (men m) (σ m) ∧ rank (women w) d < rank (women w) (τ w) ∧
      rank (dogs d) m < rank (dogs d) (ρ d) := by
  obtain ⟨m, w, d, h1, h2, h3⟩ := no_weakly_stable_matching σ τ hσ hτ
  obtain ⟨w', hw'⟩ := hτ.2 d
  obtain ⟨m', hm'⟩ := hσ.2 w'
  have e : τ (σ m') = d := by rw [hm', hw']
  have hρd : ρ d = m' := by rw [← e, hρ]
  refine ⟨m, w, d, h1, h2, ?_⟩
  rw [hρd]
  exact h3 m' e

end Cyc3N13

#print axioms Cyc3N13.no_weakly_stable_matching
#print axioms Cyc3N13.no_weakly_stable_matching_inv
#print axioms Cyc3N13.no_weakly_stable_matching_structure
#print axioms Cyc3N13.definitely_blocked
