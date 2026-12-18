import SegmentSigns
import Mathlib.Data.Finset.Sort

namespace ReflexivityWalk

noncomputable def raySlope (o p : Pt66) : ℝ := (p.2 - o.2) / (p.1 - o.1)

theorem turn_slope (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1) :
    turn66 o a b = (a.1-o.1)*(b.1-o.1)*(raySlope o b - raySlope o a) := by
  have da := sub_pos.mpr ha
  have db := sub_pos.mpr hb
  unfold turn66 raySlope
  field_simp

theorem strict_x_between (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : o.1 < (betweenPoint a b t).1 := by
  change o.1 < (1-t)*a.1 + t*b.1
  nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr ha), mul_pos ht (sub_pos.mpr hb)]

theorem slope_between (o a b : Pt66) (ha : o.1 < a.1) (hb : o.1 < b.1)
    (hs : raySlope o a < raySlope o b) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    raySlope o a < raySlope o (betweenPoint a b t) ∧
      raySlope o (betweenPoint a b t) < raySlope o b := by
  have hc := strict_x_between o a b ha hb ht ht'
  have hpos : 0 < turn66 o a b := by
    rw [turn_slope o a b ha hb]
    positivity
  have zero_a : turn66 o a a = 0 := by unfold turn66; ring
  have zero_b : turn66 o b b = 0 := by unfold turn66; ring
  have neg : turn66 o b a = -turn66 o a b := by unfold turn66; ring
  have one : 0 < turn66 o a (betweenPoint a b t) := by
    rw [turn_between, zero_a, mul_zero, zero_add]
    positivity
  have two : turn66 o b (betweenPoint a b t) < 0 := by
    rw [turn_between, zero_b, neg, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ht') (neg_lt_zero.mpr hpos)
  rw [turn_slope o a _ ha hc] at one
  rw [turn_slope o b _ hb hc] at two
  have hpa : 0 < (a.1 - o.1) * ((betweenPoint a b t).1 - o.1) := by positivity
  have hpb : 0 < (b.1 - o.1) * ((betweenPoint a b t).1 - o.1) := by positivity
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left hpa).mp one),
    sub_neg.mp ((mul_neg_iff.mp two).elim (fun h => h.2) (fun h => (h.1.not_gt hpb).elim))⟩

theorem slope_radial (o a : Pt66) (ha : o.1 < a.1)
    {t : ℝ} (ht : 0 < t) (_ht' : t < 1) :
    raySlope o (betweenPoint o a t) = raySlope o a := by
  have hc : o.1 < (betweenPoint o a t).1 := by
    change o.1 < (1-t)*o.1 + t*a.1
    nlinarith [mul_pos ht (sub_pos.mpr ha)]
  have h := turn_slope o a _ ha hc
  have z : turn66 o a (betweenPoint o a t) = 0 := turn_between_self o a t
  rw [z] at h
  have hh := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (sub_pos.mpr ha).ne' (sub_pos.mpr hc).ne')
  exact sub_eq_zero.mp hh

theorem slope_segments_disjoint (o a b c d : Pt66)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hc : o.1 < c.1) (hd : o.1 < d.1)
    (h1 : raySlope o a < raySlope o b) (h2 : raySlope o c < raySlope o d)
    (h3 : raySlope o b ≤ raySlope o c) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨t,ht,ht',rfl⟩ := (mem_segment_iff_between a b z).mp hz1
  obtain ⟨u,hu,hu',hu_eq⟩ := (mem_segment_iff_between c d _).mp hz2
  have hfirst := (slope_between o a b ha hb h1 ht ht').2
  have hsecond := (slope_between o c d hc hd h2 hu hu').1
  rw [hu_eq] at hsecond
  exact (not_lt_of_ge h3) (hfirst.trans' hsecond)

theorem radial_disjoint_segment (o a b c : Pt66)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hc : o.1 < c.1)
    (h : raySlope o b < raySlope o c)
    (houter : raySlope o a ≤ raySlope o b ∨ raySlope o c ≤ raySlope o a) :
    Disjoint (openSegment ℝ o a) (openSegment ℝ b c) := by
  apply Set.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨t,ht,ht',hzt⟩ := (mem_segment_iff_between o a z).mp hz1
  obtain ⟨u,hu,hu',hzu⟩ := (mem_segment_iff_between b c z).mp hz2
  have hrad := slope_radial o a ha ht ht'
  have hloc := slope_between o b c hb hc h hu hu'
  rw [hzt] at hrad
  rw [hzu, hrad] at hloc
  exact houter.elim (not_le_of_gt hloc.1) (not_le_of_gt hloc.2)

#print axioms slope_segments_disjoint
#print axioms radial_disjoint_segment

end ReflexivityWalk
