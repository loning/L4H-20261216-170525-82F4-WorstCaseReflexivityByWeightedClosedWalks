import Target
import Mathlib.Tactic

open scoped BigOperators

namespace ReflexivityWalk

open Finset

private def complementEquiv (α : Type*) [DecidableEq α] [Fintype α] :
    Finset α ≃ Finset α where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv s := compl_compl s
  right_inv s := compl_compl s

theorem coefficient {α : Type*} [DecidableEq α] [Fintype α] (seen : Finset α) :
    (∑ A : Finset α, if seen ⊆ A then (-1 : ℤ) ^ (Fintype.card α - A.card) else 0) =
      if seen = univ then 1 else 0 := by
  classical
  let g : α → ℤ := fun i => if i ∈ seen then 0 else 1
  calc
    _ = ∑ T : Finset α, (-1 : ℤ) ^ T.card * (∏ i ∈ T, g i) := by
      apply Fintype.sum_equiv (complementEquiv α)
      intro A
      change _ = (-1 : ℤ) ^ (Aᶜ : Finset α).card * ∏ i ∈ (Aᶜ : Finset α), g i
      rw [Finset.card_compl]
      by_cases h : seen ⊆ A
      · rw [ite_eq_left h]
        have hg : (∏ i ∈ (Aᶜ : Finset α), g i) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          exact ite_eq_right (fun hs => (Finset.mem_compl.mp hi) (h hs))
        rw [hg, mul_one]
      · rw [ite_eq_right h]
        rw [Finset.subset_iff] at h
        push Not at h
        obtain ⟨i, hi, hiA⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hiA) (show g i = 0 from ite_eq_left hi),
          mul_zero]
    _ = ∏ i : α, (1 - g i) := by
      simpa using (Finset.prod_sub (fun _ : α => (1 : ℤ)) g univ).symm
    _ = _ := by
      by_cases h : seen = univ
      · have hg (i : α) : g i = 0 := ite_eq_left (h ▸ mem_univ i)
        simp [h, hg]
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ seen := by
          by_contra! H
          exact h (eq_univ_of_forall H)
        have hz : 1 - g i = 0 := by simp [g, hi]
        rw [ite_eq_right h, Finset.prod_eq_zero (mem_univ i) hz]

theorem alternating_walk_sum {α W : Type*} [DecidableEq α] [Fintype α] [Fintype W]
    (seen : W → Finset α) (weight : W → ℤ) :
    (∑ A : Finset α, (-1 : ℤ) ^ (Fintype.card α - A.card) *
        ∑ w : W, if seen w ⊆ A then weight w else 0) =
      ∑ w : W, if seen w = univ then weight w else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have h (A : Finset α) :
      (-1 : ℤ) ^ (Fintype.card α - A.card) * (if seen w ⊆ A then weight w else 0) =
        (if seen w ⊆ A then (-1 : ℤ) ^ (Fintype.card α - A.card) else 0) * weight w := by
    split_ifs <;> simp
  simp_rw [h, ← Finset.sum_mul, coefficient]
  split_ifs <;> simp

def pathProduct {α R : Type*} [Monoid R] (M : Matrix α α R) (j : α) :
    (m : ℕ) → α → (Fin m → α) → R
  | 0, i, _ => M i j
  | m + 1, i, w => M i (w 0) * pathProduct M j m (w 0) (Fin.tail w)

theorem pow_apply_sum_path {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (M : Matrix α α R) (m : ℕ) (i j : α) :
    (M ^ (m + 1)) i j = ∑ w : Fin m → α, pathProduct M j m i w := by
  induction m generalizing i with
  | zero => simp [pathProduct]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    let term (p : α × (Fin m → α)) := M i p.1 * pathProduct M j m p.1 p.2
    calc
      _ = ∑ p : α × (Fin m → α), term p := (Fintype.sum_prod_type term).symm
      _ = _ := (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => α)).symm
        _ term (fun w => rfl)).symm

#print axioms coefficient
#print axioms alternating_walk_sum
#print axioms pow_apply_sum_path

end ReflexivityWalk
