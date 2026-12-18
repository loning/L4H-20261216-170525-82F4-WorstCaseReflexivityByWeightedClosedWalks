import VerticalSections
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators

namespace ReflexivityWalk

open Finset

abbrev rises {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  (p i).1 < x ∧ x < (p (next66 i)).1

abbrev falls {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  (p (next66 i)).1 < x ∧ x < (p i).1

theorem section_count_balanced {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (h : ∀ i, (p i).1 ≠ x) :
    (Finset.univ.filter fun i => rises p i x).card =
      (Finset.univ.filter fun i => falls p i x).card := by
  classical
  let a (i : Fin n) : ℤ := if (p i).1 < x then 1 else 0
  have balance : (∑ i, (a i - a (next66 i))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (finRotate n).symm _ _ (fun i => by
      rw [next_eq_rotate, Equiv.apply_symm_apply])
  have delta (i : Fin n) : a i - a (next66 i) =
      (if rises p i x then 1 else 0) - (if falls p i x then 1 else 0) := by
    have hn := h (next66 i)
    rcases lt_or_gt_of_ne (h i) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne hn with h₂ | h₂ <;>
      simp [a,rises,falls,h₁,h₂,h₁.not_gt,h₂.not_gt]
  simp_rw [delta] at balance
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at balance
  simp only [nsmul_eq_mul, mul_one, sub_eq_zero] at balance
  exact_mod_cast balance

abbrev crossesLine {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  rises p i x ∨ falls p i x

theorem section_intersects_even {n : ℕ} (p : Fin n → Pt66) (x : ℝ)
    (h : ∀ i, (p i).1 ≠ x) :
    Even (Finset.univ.filter fun i => crossesLine p i x).card := by
  classical
  have he : (univ.filter fun i => crossesLine p i x) =
      (univ.filter fun i => rises p i x) ∪ (univ.filter fun i => falls p i x) := by
    ext i
    simp [crossesLine]
  rw [he, Finset.card_union_of_disjoint]
  · rw [section_count_balanced p x h]
    exact ⟨_,rfl⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hi).2.1.not_gt (Finset.mem_filter.mp hj).2.2

#print axioms section_intersects_even

end ReflexivityWalk
