import RealGridTheorem
import Mathlib.Algebra.BigOperators.Intervals

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def edgeHeight (a b : Pt66) (x : ℝ) : ℝ :=
  a.2 + (x - a.1) * ((b.2 - a.2) / (b.1 - a.1))

theorem edgeHeight_symm (a b : Pt66) (h : a.1 ≠ b.1) (x : ℝ) :
    edgeHeight a b x = edgeHeight b a x := by
  have h₁ := sub_ne_zero.mpr h
  have h₂ := sub_ne_zero.mpr h.symm
  unfold edgeHeight
  field_simp
  ring

@[simp] theorem edgeHeight_first (a b : Pt66) : edgeHeight a b a.1 = a.2 := by
  simp [edgeHeight]

theorem edgeHeight_last (a b : Pt66) (h : a.1 ≠ b.1) :
    edgeHeight a b b.1 = b.2 := by
  have h' := sub_ne_zero.mpr h.symm
  unfold edgeHeight
  field_simp
  ring

theorem section_point (a b : Pt66) (h : a.1 < b.1) (x : ℝ)
    (h₁ : a.1 < x) (h₂ : x < b.1) :
    (x, edgeHeight a b x) ∈ openSegment ℝ a b := by
  let t := (x-a.1)/(b.1-a.1)
  have d := sub_pos.mpr h
  refine (mem_segment_iff_between _ _ _).mpr ⟨t, div_pos (sub_pos.mpr h₁) d,
    (div_lt_one d).mpr (by linarith), ?_⟩
  apply Prod.ext
  · change (1-t)*a.1+t*b.1 = x
    dsimp [t]
    field_simp
    ring
  · change (1-t)*a.2+t*b.2 = edgeHeight a b x
    dsimp [t, edgeHeight]
    field_simp
    ring

theorem section_heights_ne (a b c d : Pt66) (x : ℝ)
    (ha : a.1 < x) (hb : x < b.1) (hc : c.1 < x) (hd : x < d.1)
    (hdis : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    edgeHeight a b x ≠ edgeHeight c d x := by
  intro h
  have h1 := section_point a b (ha.trans hb) x ha hb
  have h2 := section_point c d (hc.trans hd) x hc hd
  exact Set.disjoint_left.mp hdis h1 (h.symm ▸ h2)

theorem height_interpolate (a b : Pt66) (x y t : ℝ) :
    edgeHeight a b ((1-t)*x+t*y) = (1-t)*edgeHeight a b x+t*edgeHeight a b y := by
  unfold edgeHeight
  ring

theorem section_order_constant (a b c d : Pt66) (x y : ℝ)
    (xa : a.1 < x) (xb : x < b.1) (xc : c.1 < x) (xd : x < d.1)
    (ya : a.1 < y) (yb : y < b.1) (yc : c.1 < y) (yd : y < d.1)
    (hdis : Disjoint (openSegment ℝ a b) (openSegment ℝ c d)) :
    edgeHeight a b x < edgeHeight c d x ↔ edgeHeight a b y < edgeHeight c d y := by
  have no_switch (x y : ℝ) (xa : a.1 < x) (xb : x < b.1) (xc : c.1 < x) (xd : x < d.1)
      (ya : a.1 < y) (yb : y < b.1) (yc : c.1 < y) (yd : y < d.1)
      (hx : edgeHeight a b x < edgeHeight c d x) :
      edgeHeight a b y < edgeHeight c d y := by
    by_contra! hy
    let u := edgeHeight a b x - edgeHeight c d x
    let v := edgeHeight a b y - edgeHeight c d y
    have hu : u < 0 := sub_neg.mpr hx
    have hv : 0 < v := sub_pos.mpr
      (lt_of_le_of_ne hy (section_heights_ne a b c d y ya yb yc yd hdis).symm)
    let t := u/(u-v)
    have hden : u-v ≠ 0 := by linarith
    obtain ⟨ht,ht'⟩ := ratio_between (mul_neg_of_neg_of_pos hu hv)
    have hz : (1-t)*u+t*v = 0 := by
      dsimp [t]
      field_simp
      ring
    let z := (1-t)*x+t*y
    have lower {w : ℝ} (hw₁ : w < x) (hw₂ : w < y) : w < z := by
      dsimp [z]
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hw₁),
        mul_pos ht (sub_pos.mpr hw₂)]
    have upper {w : ℝ} (hw₁ : x < w) (hw₂ : y < w) : z < w := by
      dsimp [z]
      nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hw₁),
        mul_pos ht (sub_pos.mpr hw₂)]
    apply section_heights_ne a b c d z (lower xa ya) (upper xb yb)
      (lower xc yc) (upper xd yd) hdis
    dsimp [z]
    rw [height_interpolate, height_interpolate]
    dsimp [u,v] at hz
    linarith only [hz]
  exact ⟨no_switch x y xa xb xc xd ya yb yc yd, no_switch y x ya yb yc yd xa xb xc xd⟩

#print axioms section_order_constant

end ReflexivityWalk
