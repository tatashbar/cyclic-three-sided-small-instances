/-!
# A small checker for refutations by unit propagation, with its soundness proof

Variables are natural numbers.  A literal is a natural number `l`: variable `l / 2`, negated when `l` is odd.
A clause is a bit mask: bit `l` is set when literal `l` occurs.  The clause table is a binary tree indexed by
the bits of the clause number.  A certificate is a list of lemmas `(C, n, H)`: clause `C`, and `n` hints packed
in `H` (25 bits each: 14 bits for the number of a clause, 11 bits for a literal): the clauses that become
unit, one after the other, when all literals of `C` are assumed false, each with the literal that is left;
the last clause is falsified.  Nothing about the certificate is assumed: `check_sound` holds for every
certificate.  (The literal is given because the kernel of this Lean version has no fast `Nat.log2`.)
-/

namespace Cyc3N13

/-- Truth value of literal `l` under the assignment `a`. -/
def litTrue (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) != (l % 2 == 1)

/-- The opposite literal. -/
def negLit (l : Nat) : Nat := bif l % 2 == 0 then l + 1 else l - 1

theorem litTrue_pos (a : Nat → Bool) (v : Nat) : litTrue a (2 * v) = a v := by
  have h1 : 2 * v / 2 = v := by omega
  have h2 : 2 * v % 2 = 0 := by omega
  simp [litTrue, h1, h2]

theorem litTrue_neg (a : Nat → Bool) (v : Nat) : litTrue a (2 * v + 1) = !a v := by
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  simp [litTrue, h1, h2]

theorem litTrue_negLit (a : Nat → Bool) (l : Nat) : litTrue a (negLit l) = !litTrue a l := by
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [litTrue, negLit, h, h1, h2]
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    simp [litTrue, negLit, h, h1, h2]

/-- The clause with bit mask `D` holds under `a`: some literal of it is true. -/
def HoldsM (a : Nat → Bool) (D : Nat) : Prop := ∃ l, D.testBit l = true ∧ litTrue a l = true

/-- The clause given as a list of literals holds under `a`. -/
def HoldsL (a : Nat → Bool) (c : List Nat) : Prop := ∃ l, l ∈ c ∧ litTrue a l = true

/-- Bit mask of a list of literals. -/
def mask : List Nat → Nat
  | [] => 0
  | l :: ls => 2 ^ l ||| mask ls

theorem testBit_mask {l : Nat} : ∀ {c : List Nat}, l ∈ c → (mask c).testBit l = true
  | [], h => by cases h
  | k :: ks, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · simp [mask, Nat.testBit_or]
    · simp [mask, Nat.testBit_or, testBit_mask h']
-- (first case: bit `l` of `2 ^ l ||| _`; second case: induction)

theorem holdsM_mask {a : Nat → Bool} {c : List Nat} (h : HoldsL a c) : HoldsM a (mask c) := by
  obtain ⟨l, hl, ht⟩ := h
  exact ⟨l, testBit_mask hl, ht⟩

/-- Clause table. -/
inductive T where
  | nil : T
  | leaf : Nat → T
  | node : T → T → T

namespace T

/-- Clause number `k` in a table of depth `d` (bit `d - 1` of `k` is read first). -/
def get : Nat → T → Nat → Option Nat
  | 0, leaf c, _ => some c
  | d + 1, node l r, k => bif k.testBit d then get d r k else get d l k
  | _, _, _ => none

/-- Store clause `c` under number `k`. -/
def ins : Nat → T → Nat → Nat → T
  | 0, _, _, c => leaf c
  | d + 1, node l r, k, c => bif k.testBit d then node l (ins d r k c) else node (ins d l k c) r
  | d + 1, _, k, c => bif k.testBit d then node nil (ins d nil k c) else node (ins d nil k c) nil

/-- The table of depth `d` holding the first `2 ^ d` clauses of a list, numbered from 0. -/
def build : Nat → List Nat → T
  | 0, [] => nil
  | 0, c :: _ => leaf c
  | d + 1, l => node (build d l) (build d (l.drop (2 ^ d)))

/-- Every clause stored in the table has property `P`. -/
def Good (P : Nat → Prop) : T → Prop
  | nil => True
  | leaf c => P c
  | node l r => Good P l ∧ Good P r

theorem good_get {P : Nat → Prop} : ∀ (d : Nat) (t : T) (k c : Nat), Good P t → get d t k = some c → P c
  | 0, nil, _, _, _, h => by simp [get] at h
  | 0, leaf c', _, c, hg, h => by
    simp [get] at h
    exact h ▸ hg
  | 0, node _ _, _, _, _, h => by simp [get] at h
  | d + 1, nil, _, _, _, h => by simp [get] at h
  | d + 1, leaf _, _, _, _, h => by simp [get] at h
  | d + 1, node l r, k, c, hg, h => by
    simp only [get] at h
    cases hb : k.testBit d
    · rw [hb] at h
      exact good_get d l k c hg.1 h
    · rw [hb] at h
      exact good_get d r k c hg.2 h

theorem good_ins {P : Nat → Prop} {c : Nat} (hc : P c) :
    ∀ (d : Nat) (t : T) (k : Nat), Good P t → Good P (ins d t k c)
  | 0, _, _, _ => by simpa [ins, Good] using hc
  | d + 1, nil, k, _ => by
    simp only [ins]
    cases k.testBit d
    · exact ⟨good_ins hc d nil k trivial, trivial⟩
    · exact ⟨trivial, good_ins hc d nil k trivial⟩
  | d + 1, leaf _, k, _ => by
    simp only [ins]
    cases k.testBit d
    · exact ⟨good_ins hc d nil k trivial, trivial⟩
    · exact ⟨trivial, good_ins hc d nil k trivial⟩
  | d + 1, node l r, k, hg => by
    simp only [ins]
    cases k.testBit d
    · exact ⟨good_ins hc d l k hg.1, hg.2⟩
    · exact ⟨hg.1, good_ins hc d r k hg.2⟩

theorem good_build {P : Nat → Prop} : ∀ (d : Nat) (l : List Nat), (∀ c, c ∈ l → P c) → Good P (build d l)
  | 0, [], _ => trivial
  | 0, c :: _, h => h c (List.mem_cons_self ..)
  | d + 1, l, h =>
    ⟨good_build d l h, good_build d (l.drop (2 ^ d)) (fun c hc => h c (List.mem_of_mem_drop hc))⟩

end T

/-- One lemma: `F` is the mask of the literals known to be false, `n` hints are packed in `H`.
Each hint names a stored clause (low 14 bits) and a literal (next 11 bits).  The clause must have no
literal outside `F` (conflict: the lemma is accepted) or exactly the named one (that literal becomes
true, so its opposite goes into `F`). -/
def rup (db : T) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, H, F =>
    match db.get 14 H with
    | none => false
    | some D =>
      let r := D ^^^ (D &&& F)
      bif r == 0 then true
      else bif r == 2 ^ (H / 16384 % 2048) then
        rup db n (H / 33554432) (F ||| 2 ^ negLit (H / 16384 % 2048))
      else false

/-- All lemmas in order; each accepted lemma is stored under the next number; stop at the empty clause. -/
def run (db : T) (next : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (C, n, H) :: rest =>
    bif rup db n H C then (bif C == 0 then true else run (db.ins 14 next C) (next + 1) rest)
    else false

/-- The checker: `masks` is the formula, `cert` the refutation. -/
def check (masks : List Nat) (cert : List (Nat × Nat × Nat)) : Bool :=
  run (T.build 14 masks) masks.length cert

theorem rup_sound (a : Nat → Bool) (db : T) (hdb : T.Good (HoldsM a) db) :
    ∀ (n H F : Nat), (∀ l, F.testBit l = true → litTrue a l = false) → rup db n H F = true → False
  | 0, _, _, _, h => by simp [rup] at h
  | n + 1, H, F, hF, h => by
    unfold rup at h
    split at h
    · exact Bool.noConfusion h
    · rename_i D hD
      obtain ⟨l, hl, hlt⟩ := T.good_get 14 db H D hdb hD
      have hFl : F.testBit l = false := by
        cases hb : F.testBit l
        · rfl
        · rw [hF l hb] at hlt
          exact Bool.noConfusion hlt
      have hr : (D ^^^ (D &&& F)).testBit l = true := by
        simp [Nat.testBit_xor, Nat.testBit_and, hl, hFl]
      simp only [] at h
      cases h0 : (D ^^^ (D &&& F) == 0)
      · rw [h0] at h
        simp only [cond_false] at h
        cases h1 : (D ^^^ (D &&& F) == 2 ^ (H / 16384 % 2048))
        · rw [h1] at h
          exact Bool.noConfusion h
        · rw [h1] at h
          simp only [cond_true] at h
          have e1 : D ^^^ (D &&& F) = 2 ^ (H / 16384 % 2048) := by simpa using h1
          rw [e1, Nat.testBit_two_pow] at hr
          have ek : H / 16384 % 2048 = l := by simpa using hr
          rw [ek] at h
          refine rup_sound a db hdb n _ _ ?_ h
          intro l' hl'
          rw [Nat.testBit_or, Nat.testBit_two_pow] at hl'
          cases hb : F.testBit l'
          · rw [hb] at hl'
            have : negLit l = l' := by simpa using hl'
            rw [← this, litTrue_negLit, hlt]
            rfl
          · exact hF l' hb
      · have e0 : D ^^^ (D &&& F) = 0 := by simpa using h0
        rw [e0, Nat.zero_testBit] at hr
        exact Bool.noConfusion hr

theorem run_sound (a : Nat → Bool) :
    ∀ (cert : List (Nat × Nat × Nat)) (db : T) (next : Nat),
      T.Good (HoldsM a) db → run db next cert = true → False
  | [], _, _, _, h => by simp [run] at h
  | (C, n, H) :: rest, db, next, hdb, h => by
    simp only [run] at h
    cases hr : rup db n H C
    · rw [hr] at h
      exact Bool.noConfusion h
    · rw [hr] at h
      simp only [cond_true] at h
      have hC : HoldsM a C := by
        apply Classical.byContradiction
        intro hn
        refine rup_sound a db hdb n H C ?_ hr
        intro l hl
        cases ht : litTrue a l
        · rfl
        · exact absurd ⟨l, hl, ht⟩ hn
      cases h0 : (C == 0)
      · rw [h0] at h
        simp only [cond_false] at h
        exact run_sound a rest _ _ (T.good_ins hC 14 db next hdb) h
      · have e0 : C = 0 := by simpa using h0
        obtain ⟨l, hl, _⟩ := hC
        rw [e0, Nat.zero_testBit] at hl
        exact Bool.noConfusion hl

/-- Soundness: if the checker accepts, no assignment satisfies all clauses. -/
theorem check_sound (a : Nat → Bool) (masks : List Nat) (cert : List (Nat × Nat × Nat))
    (h : ∀ D, D ∈ masks → HoldsM a D) (hc : check masks cert = true) : False :=
  run_sound a cert _ _ (T.good_build 14 masks h) hc

/-- The same for a formula given as lists of literals. -/
theorem unsat_of_check (F : List (List Nat)) (cert : List (Nat × Nat × Nat))
    (hc : check (F.map mask) cert = true) (a : Nat → Bool) (h : ∀ c, c ∈ F → HoldsL a c) : False := by
  refine check_sound a _ cert ?_ hc
  intro D hD
  obtain ⟨c, hcF, rfl⟩ := List.mem_map.1 hD
  exact holdsM_mask (h c hcF)

end Cyc3N13
