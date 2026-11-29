import Cyc3N13.Structure
import Cyc3N13.Checker

/-!
# The formula, generated from the lists, and the reduction

Variables: `xv m w` ("the woman of `m` is `w`"), `yv w d` ("the dog of `w` is `d`"), `zv d m` ("the dog of
`m`'s woman is `d`").  `formula` is computed from the fixed tops (`Cyc3N13.Tops`) by the functions below.
`formula_holds`: for every matching in which no triple blocks by three definite gains, the assignment read
off the matching satisfies every clause of `formula`.  Only this direction is needed.
-/

namespace Cyc3N13

def fins : List (Fin 13) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

theorem mem_fins : ∀ i : Fin 13, i ∈ fins := by decide

def xv (m w : Fin 13) : Nat := 13 * m.val + w.val
def yv (w d : Fin 13) : Nat := 169 + 13 * w.val + d.val
def zv (d m : Fin 13) : Nat := 338 + 13 * d.val + m.val

/-- The beginning of the list `l` up to and including `b`. -/
def upto : List (Fin 13) → Fin 13 → List (Fin 13)
  | [], _ => []
  | a :: as, b => bif a == b then [a] else a :: upto as b

/-- `V p q` for exactly one `q` in each row `p`, and for exactly one `p` in each column `q`. -/
def exactlyOne (V : Fin 13 → Fin 13 → Nat) : List (List Nat) :=
  fins.map (fun p => fins.map fun q => 2 * V p q) ++
  fins.map (fun q => fins.map fun p => 2 * V p q) ++
  (fins.flatMap fun p => fins.flatMap fun q =>
    (fins.filter fun q' => q.val < q'.val).map fun q' => [2 * V p q + 1, 2 * V p q' + 1]) ++
  (fins.flatMap fun q => fins.flatMap fun p =>
    (fins.filter fun p' => p.val < p'.val).map fun p' => [2 * V p q + 1, 2 * V p' q + 1])

/-- If the woman of `m` is `w` and the dog of `w` is `d`, then the dog of `m`'s woman is `d`. -/
def comp : List (List Nat) :=
  fins.flatMap fun m => fins.flatMap fun w => fins.map fun d =>
    [2 * xv m w + 1, 2 * yv w d + 1, 2 * zv d m]

/-- For every triple `(m, w, d)` with `w` on the top of `m`, `d` on the top of `w` and `m` on the top of
`d`: the triple does not block by three definite gains, that is, the woman of `m` is `w` or above `w` on his
top, or the dog of `w` is `d` or above `d` on her top, or the man of `d` is `m` or above `m` on its top. -/
def block : List (List Nat) :=
  fins.flatMap fun m => (menTop m).flatMap fun w =>
    ((womenTop w).filter fun d => (dogsTop d).contains m).map fun d =>
      (upto (menTop m) w).map (fun v => 2 * xv m v) ++
      (upto (womenTop w) d).map (fun v => 2 * yv w v) ++
      (upto (dogsTop d) m).map (fun v => 2 * zv d v)

def formula : List (List Nat) :=
  exactlyOne xv ++ exactlyOne yv ++ exactlyOne (fun m d => zv d m) ++ comp ++ block

/-- The assignment read off a matching. -/
noncomputable def asg (σ τ : Fin 13 → Fin 13) (v : Nat) : Bool :=
  @decide ((∃ m w, v = xv m w ∧ σ m = w) ∨ (∃ w d, v = yv w d ∧ τ w = d) ∨
    (∃ d m, v = zv d m ∧ τ (σ m) = d)) (Classical.propDecidable _)

theorem asg_x (σ τ : Fin 13 → Fin 13) (m w : Fin 13) : asg σ τ (xv m w) = true ↔ σ m = w := by
  unfold asg
  refine (@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_
  constructor
  · rintro (⟨m', w', h, e⟩ | ⟨w', d', h, _⟩ | ⟨d', m', h, _⟩)
    · have hm : m = m' := Fin.ext (by unfold xv at h; omega)
      have hw : w = w' := Fin.ext (by unfold xv at h; omega)
      rw [hm, hw]
      exact e
    · exact absurd h (by unfold xv yv; omega)
    · exact absurd h (by unfold xv zv; omega)
  · intro e
    exact Or.inl ⟨m, w, rfl, e⟩

theorem asg_y (σ τ : Fin 13 → Fin 13) (w d : Fin 13) : asg σ τ (yv w d) = true ↔ τ w = d := by
  unfold asg
  refine (@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_
  constructor
  · rintro (⟨m', w', h, _⟩ | ⟨w', d', h, e⟩ | ⟨d', m', h, _⟩)
    · exact absurd h (by unfold xv yv; omega)
    · have hw : w = w' := Fin.ext (by unfold yv at h; omega)
      have hd : d = d' := Fin.ext (by unfold yv at h; omega)
      rw [hw, hd]
      exact e
    · exact absurd h (by unfold yv zv; omega)
  · intro e
    exact Or.inr (Or.inl ⟨w, d, rfl, e⟩)

theorem asg_z (σ τ : Fin 13 → Fin 13) (d m : Fin 13) : asg σ τ (zv d m) = true ↔ τ (σ m) = d := by
  unfold asg
  refine (@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_
  constructor
  · rintro (⟨m', w', h, _⟩ | ⟨w', d', h, _⟩ | ⟨d', m', h, e⟩)
    · exact absurd h (by unfold xv zv; omega)
    · exact absurd h (by unfold yv zv; omega)
    · have hd : d = d' := Fin.ext (by unfold zv at h; omega)
      have hm : m = m' := Fin.ext (by unfold zv at h; omega)
      rw [hd, hm]
      exact e
  · intro e
    exact Or.inr (Or.inr ⟨d, m, rfl, e⟩)

/-- A positive literal that is true. -/
theorem holds_pos {a : Nat → Bool} {c : List Nat} {v : Nat} (hm : 2 * v ∈ c) (h : a v = true) :
    HoldsL a c :=
  ⟨2 * v, hm, by rw [litTrue_pos]; exact h⟩

/-- A negative literal that is true. -/
theorem holds_neg {a : Nat → Bool} {c : List Nat} {v : Nat} (hm : 2 * v + 1 ∈ c) (h : ¬ a v = true) :
    HoldsL a c :=
  ⟨2 * v + 1, hm, by rw [litTrue_neg]; simpa using h⟩

theorem exactlyOne_holds (a : Nat → Bool) (V : Fin 13 → Fin 13 → Nat) (f : Fin 13 → Fin 13)
    (hinj : ∀ p p', f p = f p' → p = p') (hsurj : ∀ q, ∃ p, f p = q)
    (hV : ∀ p q, a (V p q) = true ↔ f p = q) :
    ∀ c, c ∈ exactlyOne V → HoldsL a c := by
  intro c hc
  simp only [exactlyOne, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hc
  rcases hc with ((⟨p, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨p, -, q, -, q', ⟨-, hlt⟩, rfl⟩) |
    ⟨q, -, p, -, p', ⟨-, hlt⟩, rfl⟩
  · exact holds_pos (List.mem_map.2 ⟨f p, mem_fins _, rfl⟩) ((hV _ _).2 rfl)
  · obtain ⟨p, hp⟩ := hsurj q
    exact holds_pos (List.mem_map.2 ⟨p, mem_fins _, rfl⟩) ((hV _ _).2 hp)
  · have hne : q ≠ q' := by
      intro e
      rw [e] at hlt
      simp at hlt
    cases h : decide (f p = q)
    · have h' : ¬ f p = q := by simpa using h
      exact holds_neg (List.mem_cons_self ..) (fun e => h' ((hV _ _).1 e))
    · have h' : f p = q := by simpa using h
      refine holds_neg (v := V p q') (by simp) (fun e => hne ?_)
      rw [← h', (hV _ _).1 e]
  · have hne : p ≠ p' := by
      intro e
      rw [e] at hlt
      simp at hlt
    cases h : decide (f p = q)
    · have h' : ¬ f p = q := by simpa using h
      exact holds_neg (List.mem_cons_self ..) (fun e => h' ((hV _ _).1 e))
    · have h' : f p = q := by simpa using h
      refine holds_neg (v := V p' q) (by simp) (fun e => hne ?_)
      exact hinj _ _ (h'.trans ((hV _ _).1 e).symm)

theorem mem_upto : ∀ (l : List (Fin 13)) (b c : Fin 13), c ∈ l → ¬ rank l b < rank l c → c ∈ upto l b
  | [], _, _, h, _ => by cases h
  | a :: as, b, c, hc, hr => by
    unfold rank at hr
    rw [List.idxOf_cons, List.idxOf_cons] at hr
    unfold upto
    cases hab : (a == b)
    · rw [hab] at hr
      simp only [cond_false]
      cases hac : (a == c)
      · have hca : c ≠ a := by
          intro e
          rw [e] at hac
          simp at hac
        have hc' : c ∈ as := by
          rcases List.mem_cons.1 hc with e | h
          · exact absurd e hca
          · exact h
        rw [hac] at hr
        simp only [cond_false] at hr
        exact List.mem_cons_of_mem _ (mem_upto as b c hc' (by unfold rank; omega))
      · have : a = c := by simpa using hac
        rw [this]
        exact List.mem_cons_self ..
    · rw [hab] at hr
      simp only [cond_true]
      cases hac : (a == c)
      · rw [hac] at hr
        simp at hr
      · have : a = c := by simpa using hac
        rw [this]
        exact List.mem_cons_self ..

/-- The form used below: `b` is on the list, and `c` is not strictly below `b`. -/
theorem mem_upto' (l : List (Fin 13)) (b c : Fin 13) (hb : b ∈ l) (h : ¬ rank l b < rank l c) :
    c ∈ upto l b := by
  refine mem_upto l b c ?_ h
  apply Classical.byContradiction
  intro hc
  exact h (rank_lt_of_not_mem hb hc)

theorem comp_holds (σ τ : Fin 13 → Fin 13) : ∀ c, c ∈ comp → HoldsL (asg σ τ) c := by
  intro c hc
  simp only [comp, List.mem_map, List.mem_flatMap] at hc
  obtain ⟨m, -, w, -, d, -, rfl⟩ := hc
  cases h1 : decide (σ m = w)
  · have h1' : ¬ σ m = w := by simpa using h1
    exact holds_neg (v := xv m w) (by simp) (fun e => h1' ((asg_x σ τ m w).1 e))
  · have h1' : σ m = w := by simpa using h1
    cases h2 : decide (τ w = d)
    · have h2' : ¬ τ w = d := by simpa using h2
      exact holds_neg (v := yv w d) (by simp) (fun e => h2' ((asg_y σ τ w d).1 e))
    · have h2' : τ w = d := by simpa using h2
      refine holds_pos (v := zv d m) (by simp) ((asg_z σ τ d m).2 ?_)
      rw [h1', h2']

theorem block_holds (σ τ : Fin 13 → Fin 13) (hno : ∀ m w d, ¬ DefBlocks σ τ m w d) :
    ∀ c, c ∈ block → HoldsL (asg σ τ) c := by
  intro c hc
  simp only [block, List.mem_map, List.mem_flatMap, List.mem_filter, List.contains_iff_mem] at hc
  obtain ⟨m, -, w, hw, d, ⟨hd, hmd⟩, rfl⟩ := hc
  apply Classical.byContradiction
  intro hn
  apply hno m w d
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    apply hn
    have hm := mem_upto' (menTop m) w (σ m) hw h
    refine holds_pos (v := xv m (σ m)) ?_ ((asg_x σ τ m (σ m)).2 rfl)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨σ m, hm, rfl⟩))
  · apply Classical.byContradiction
    intro h
    apply hn
    have hm := mem_upto' (womenTop w) d (τ w) hd h
    refine holds_pos (v := yv w (τ w)) ?_ ((asg_y σ τ w (τ w)).2 rfl)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨τ w, hm, rfl⟩))
  · intro m' hm'
    apply Classical.byContradiction
    intro h
    apply hn
    have hm := mem_upto' (dogsTop d) m m' hmd h
    refine holds_pos (v := zv d m') ?_ ((asg_z σ τ d m').2 hm')
    exact List.mem_append_right _ (List.mem_map.2 ⟨m', hm, rfl⟩)

/-- The reduction: a matching in which no triple blocks by three definite gains satisfies every clause
of the formula. -/
theorem formula_holds (σ τ : Fin 13 → Fin 13) (hσ : Bijective σ) (hτ : Bijective τ)
    (hno : ∀ m w d, ¬ DefBlocks σ τ m w d) : ∀ c, c ∈ formula → HoldsL (asg σ τ) c := by
  intro c hc
  simp only [formula, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · exact exactlyOne_holds _ xv σ hσ.1 hσ.2 (asg_x σ τ) c hc
  · exact exactlyOne_holds _ yv τ hτ.1 hτ.2 (asg_y σ τ) c hc
  · refine exactlyOne_holds _ (fun m d => zv d m) (fun m => τ (σ m)) ?_ ?_ (fun m d => asg_z σ τ d m) c hc
    · intro p p' h
      exact hσ.1 _ _ (hτ.1 _ _ h)
    · intro q
      obtain ⟨w, hw⟩ := hτ.2 q
      obtain ⟨m, hm⟩ := hσ.2 w
      exact ⟨m, by rw [hm, hw]⟩
  · exact comp_holds σ τ c hc
  · exact block_holds σ τ hno c hc

end Cyc3N13
