import PolygonWalks

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def turnsLeft {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  s (σ i) (σ (next66 i)) (σ (next66 (next66 i)))

def leftTurns {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i => turnsLeft s σ i = true).card

def admitsWalk {n : ℕ} (s : Signs66 n) (g : Finset (Arc66 n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i,
    cyclicArcs σ i ∈ g ∧
    cyclicArcs σ (next66 i) ∈ g ∧
    σ i ≠ σ (next66 (next66 i)) ∧
    (turnsLeft s σ i = true ∨ (σ (next66 i)).val ≠ 0)

theorem cyclic_product_eq {n b : ℕ} (s : Signs66 n) (g : Finset (Arc66 n))
    (σ : Equiv.Perm (Fin n)) [Decidable (admitsWalk s g σ)] :
    (∏ i, step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i))) =
      if admitsWalk s g σ then (b : ℤ) ^ (2 * leftTurns s σ) else 0 := by
  classical
  have form (i : Fin n) :
      step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) =
        if cyclicArcs σ i ∈ g ∧ cyclicArcs σ (next66 i) ∈ g ∧
            σ i ≠ σ (next66 (next66 i)) then
          if turnsLeft s σ i = true then (b : ℤ)^2
          else if (σ (next66 i)).val = 0 then 0 else 1
        else 0 := by
    simp only [step66, Matrix.of_apply, cyclicArcs, turnsLeft, mem_univ, and_true,
      eq_self, true_and]
    by_cases h : (σ i, σ (next66 i)) ∈ g ∧
        (σ (next66 i), σ (next66 (next66 i))) ∈ g ∧ σ i ≠ σ (next66 (next66 i))
    · rw [ite_eq_left h]
      exact (ite_eq_left (show cyclicArcs σ i ∈ g ∧
        cyclicArcs σ (next66 i) ∈ g ∧ σ i ≠ σ (next66 (next66 i)) from h)).symm
    · rw [ite_eq_right h]
      exact (ite_eq_right (show ¬ (cyclicArcs σ i ∈ g ∧
        cyclicArcs σ (next66 i) ∈ g ∧ σ i ≠ σ (next66 (next66 i))) from h)).symm
  by_cases h : admitsWalk s g σ
  · rw [ite_eq_left h]
    have entry (i : Fin n) :
        step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) =
          if turnsLeft s σ i = true then (b : ℤ)^2 else 1 := by
      obtain ⟨h1,h2,h3,h4⟩ := h i
      rw [form, ite_eq_left ⟨h1,h2,h3⟩]
      by_cases hl : turnsLeft s σ i = true
      · simp [hl]
      · simp [hl, h4.resolve_left hl]
    simp_rw [entry, ← Finset.prod_filter]
    rw [Finset.prod_const, ← pow_mul]
    rfl
  · rw [ite_eq_right h]
    unfold admitsWalk at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    rw [form]
    split_ifs with hgood hl hz
    · exact False.elim (hi ⟨hgood.1,hgood.2.1,hgood.2.2,Or.inl hl⟩)
    · rfl
    · exact False.elim (hi ⟨hgood.1,hgood.2.1,hgood.2.2,Or.inr hz⟩)
    · rfl

noncomputable def walkTerm {n : ℕ} (b : ℕ) (s : Signs66 n)
    (g : Finset (Arc66 n)) (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if plane66 s g = true ∧ admitsWalk s g σ then b ^ (2 * leftTurns s σ) else 0

theorem weight66_eq_sum (m b : ℕ) (s : Signs66 (m + 1)) :
    weight66 b s = ∑ g : Finset (Arc66 (m + 1)), ∑ σ : Equiv.Perm (Fin (m + 1)), walkTerm b s g σ := by
  classical
  unfold weight66
  have cast_eq (g : Finset (Arc66 (m + 1))) :
      (if plane66 s g = true then total66 b s g else 0) =
        ((∑ σ : Equiv.Perm (Fin (m + 1)), walkTerm b s g σ : ℕ) : ℤ) := by
    rw [total66_polygon_weights]
    push_cast
    by_cases h : plane66 s g = true
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro σ _
      rw [cyclic_product_eq]
      by_cases ha : admitsWalk s g σ <;> simp [walkTerm, h, ha]
    · simp [walkTerm, h]
  simp_rw [cast_eq]
  rw [← Nat.cast_sum, Int.natAbs_natCast]

#print axioms cyclic_product_eq
#print axioms weight66_eq_sum

end ReflexivityWalk
