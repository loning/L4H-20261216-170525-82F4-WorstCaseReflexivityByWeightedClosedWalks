import ShearPlacement
import OrderTypeMinima

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem area_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    twiceArea66 (shear t ∘ p) = twiceArea66 p := by
  unfold twiceArea66
  apply Finset.sum_congr rfl
  intro i _
  have hzero : shear t (0,0) = (0,0) := by simp [shear]
  simpa only [hzero, Function.comp_apply] using turn_shear t (0,0) (p i) (p (next66 i))

theorem reflex_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    reflex66 (shear t ∘ p) = reflex66 p := by
  unfold reflex66
  simp only [area_shear, Function.comp_apply, turn_shear]

theorem minimum_shear {n k : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    isMinimum (shear t ∘ p) k ↔ isMinimum p k := by
  unfold isMinimum
  simp only [Function.comp_assoc, simple_shear, reflex_shear]

theorem finite_positive_lower {α : Type*} [Fintype α]
    (P : α → Prop) (f : α → ℝ) (hp : ∀ a, P a → 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a, P a → ε ≤ f a := by
  classical
  let values : Finset ℝ := insert 1 ((univ.filter P).image f)
  have hne : values.Nonempty := ⟨1,mem_insert_self _ _⟩
  refine ⟨values.min' hne, ?_, values.min'_le _ (mem_insert_self _ _), ?_⟩
  · have hmem := values.min'_mem hne
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      norm_num
    · obtain ⟨a,ha,he⟩ := mem_image.mp h
      rw [← he]
      exact hp a (mem_filter.mp ha).2
  · intro a ha
    exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩))

theorem unit_margin_scale {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : general66 p)
    (hleft : ∀ i : Fin (m+1), i.val ≠ 0 → (p 0).1 < (p i).1) :
    ∃ scale : ℝ, 1 ≤ scale ∧
      (∀ i j : Fin (m+1), i.val = 0 → j.val ≠ 0 →
        (scale • p i).1 + 1 ≤ (scale • p j).1) ∧
      (∀ i j k : Fin (m+1), i ≠ j → i ≠ k → j ≠ k →
        1 ≤ |turn66 (scale • p i) (scale • p j) (scale • p k)|) ∧
      realSigns (fun i => scale • p i) = realSigns p := by
  obtain ⟨a,ha,ha1,ha_min⟩ := finite_positive_lower
    (fun i : Fin (m+1) => i.val ≠ 0) (fun i => (p i).1 - (p 0).1)
    (fun i hi => sub_pos.mpr (hleft i hi))
  obtain ⟨b,hb,hb1,hb_min⟩ := finite_positive_lower
    (fun ijk : Fin (m+1) × Fin (m+1) × Fin (m+1) =>
      ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2)
    (fun ijk => |turn66 (p ijk.1) (p ijk.2.1) (p ijk.2.2)|)
    (fun ijk h => abs_pos.mpr (hp.2 _ _ _ h.1 h.2.1 h.2.2))
  let ε := min a b
  have he : 0 < ε := lt_min ha hb
  have he1 : ε ≤ 1 := (min_le_left _ _).trans ha1
  let l : ℝ := 1 / ε
  have hl : 1 ≤ l := (le_div_iff₀ he).mpr (by simpa using he1)
  have hlp : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hprod : l * ε = 1 := by dsimp [l]; field_simp
  have turn_scale (x y z : Pt66) : turn66 (l • x) (l • y) (l • z) =
      l^2 * turn66 x y z := by
    change (l*y.1-l*x.1)*(l*z.2-l*x.2) - (l*y.2-l*x.2)*(l*z.1-l*x.1) =
      l^2 * turn66 x y z
    unfold turn66
    ring
  refine ⟨l,hl,?_,?_,?_⟩
  · intro i j hi hj
    have hi' : i = 0 := Fin.ext hi
    subst i
    have hmin := (min_le_left a b).trans (ha_min j hj)
    have hh := mul_le_mul_of_nonneg_left hmin hlp.le
    change l*(p 0).1 + 1 ≤ l*(p j).1
    linarith
  · intro i j k hij hik hjk
    rw [turn_scale, abs_mul, abs_of_nonneg (sq_nonneg l)]
    have hmin := (min_le_right a b).trans (hb_min (i,j,k) ⟨hij,hik,hjk⟩)
    have hh := mul_le_mul_of_nonneg_left hmin hlp.le
    have hx : 1 ≤ l * |turn66 (p i) (p j) (p k)| := hprod ▸ hh
    have hy := mul_le_mul_of_nonneg_left hx hlp.le
    calc
      1 ≤ l := hl
      _ ≤ l^2 * |turn66 (p i) (p j) (p k)| := by nlinarith only [hy]
  · funext i j k
    apply Bool.eq_iff_iff.mpr
    simp only [realSigns, decide_eq_true_eq, turn_scale, mul_pos_iff_of_pos_left (sq_pos_of_pos hlp)]

#print axioms minimum_shear
#print axioms unit_margin_scale

end ReflexivityWalk
