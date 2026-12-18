import PlaneCycles
import Mathlib.Algebra.Order.Floor.Semiring

namespace ReflexivityWalk

abbrev PointFamily (n : ℕ) := Fin n → Pt66

noncomputable def roundCoord (R : ℕ) (x : ℝ) : ℕ :=
  ⌊(64 * (R : ℝ)) * (x + R)⌋₊

theorem roundCoord_le (R : ℕ) (x : ℝ) (hx : |x| ≤ (R : ℝ)) :
    roundCoord R x ≤ 128 * R ^ 2 := by
  apply (Nat.cast_le (α := ℝ)).mp
  unfold roundCoord
  have h := abs_le.mp hx
  have hR : 0 ≤ (R : ℝ) := by positivity
  have hb := mul_nonneg (show 0 ≤ 64 * (R : ℝ) by positivity)
    (show 0 ≤ x + R by linarith)
  apply (Nat.floor_le hb).trans
  push_cast
  nlinarith [mul_nonneg hR (show 0 ≤ (R : ℝ) - x by linarith [h.2])]

noncomputable def roundGrid (R : ℕ) (x : Pt66)
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)) : Grid66 (128 * R ^ 2) :=
  (⟨roundCoord R x.1, Nat.lt_succ_of_le (roundCoord_le R x.1 hx.1)⟩,
   ⟨roundCoord R x.2, Nat.lt_succ_of_le (roundCoord_le R x.2 hx.2)⟩)

noncomputable def unroundCoord (R : ℕ) (x : ℝ) : ℝ :=
  (roundCoord R x : ℝ) / (64 * (R : ℝ)) - R

noncomputable def unroundPoint (R : ℕ) (x : Pt66) : Pt66 :=
  (unroundCoord R x.1, unroundCoord R x.2)

theorem unroundCoord_error {R : ℕ} (hR : 1 ≤ R) (x : ℝ) (hx : |x| ≤ (R : ℝ)) :
    |unroundCoord R x - x| ≤ 1 / (64 * (R : ℝ)) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hScale : 0 < 64 * (R : ℝ) := by positivity
  have ht : 0 ≤ (64 * (R : ℝ)) * (x+R) :=
    mul_nonneg hScale.le (by linarith [(abs_le.mp hx).1])
  have hlo := Nat.floor_le ht
  have hhi := Nat.lt_floor_add_one ((64 * (R : ℝ)) * (x + R))
  apply abs_le.mpr
  constructor
  · unfold unroundCoord roundCoord
    have hq : x + R - 1 / (64 * (R : ℝ)) ≤
        (⌊64 * (R : ℝ) * (x + R)⌋₊ : ℝ) / (64 * (R : ℝ)) := by
      apply (le_div_iff₀ hScale).mpr
      have hmul : (x + R - 1 / (64 * (R : ℝ))) * (64 * (R : ℝ)) =
          (64 * (R : ℝ)) * (x + R) - 1 := by field_simp
      rw [hmul]
      linarith
    linarith
  · unfold unroundCoord roundCoord
    have hq : (⌊64 * (R : ℝ) * (x + R)⌋₊ : ℝ) / (64 * (R : ℝ)) ≤ x + R :=
      (div_le_iff₀ hScale).2 (by simpa [mul_comm] using hlo)
    linarith [show 0 ≤ 1 / (64 * (R : ℝ)) from by positivity]

theorem unroundPoint_error {R : ℕ} (hR : 1 ≤ R) (x : Pt66)
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)) :
    |(unroundPoint R x).1 - x.1| ≤ 1 / (64 * (R : ℝ)) ∧
    |(unroundPoint R x).2 - x.2| ≤ 1 / (64 * (R : ℝ)) :=
  ⟨unroundCoord_error hR x.1 hx.1,unroundCoord_error hR x.2 hx.2⟩

theorem turn_roundGrid {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ)) :
    (orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) : ℝ) =
      (64 * (R : ℝ)) ^ 2 * turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [← grid_turn]
  unfold turn66
  dsimp [gridInReal, roundGrid, unroundPoint, unroundCoord]
  field_simp
  ring

#print axioms turn_roundGrid

end ReflexivityWalk
