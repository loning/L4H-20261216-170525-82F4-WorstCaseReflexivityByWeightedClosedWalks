import GridRounding

namespace ReflexivityWalk

theorem abs_sub_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a-b| ≤ A+B := by
  simpa only [sub_eq_add_neg,abs_neg] using
    (abs_add_le a (-b)).trans (add_le_add ha (by simpa only [abs_neg] using hb))

theorem difference_error {R : ℕ} (hR : 1 ≤ R) (x y : ℝ)
    (hx : |x| ≤ (R : ℝ)) (hy : |y| ≤ (R : ℝ)) :
    |(unroundCoord R x - unroundCoord R y) - (x-y)| ≤ 2 / (64 * (R : ℝ)) := by
  rw [show (unroundCoord R x - unroundCoord R y) - (x-y) =
    (unroundCoord R x - x) - (unroundCoord R y - y) by ring]
  convert abs_sub_of_abs_le (unroundCoord_error hR x hx) (unroundCoord_error hR y hy) using 1
  ring

theorem local_product_error (R δ x y u v : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hx : |x| ≤ 2*R) (hy : |y| ≤ 2*R) (hu : |u-x| ≤ δ) (hv : |v-y| ≤ δ) :
    |u*v - x*y| ≤ (4*R + δ)*δ := by
  have huv : |v| ≤ 2*R + δ := by
    have h := abs_add_le y (v-y)
    rw [show y + (v-y) = v by ring] at h
    exact h.trans (add_le_add hy hv)
  rw [show u*v-x*y = (u-x)*v + x*(v-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hu huv (abs_nonneg _) hδ
  have h2 := mul_le_mul hx hv (abs_nonneg _) (by positivity : 0 ≤ 2*R)
  nlinarith only [h1,h2]

theorem turn_rounding_error {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ)) :
    |turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) - turn66 a b c| ≤ 1/2 := by
  let u := 2 / (64 * (R : ℝ))
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hrp : 0 < (R : ℝ) := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu32 : u ≤ 1/32 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 64 * (R : ℝ))).mpr
    linarith
  have hmul : (R : ℝ)*u = 1/32 := by dsimp [u]; field_simp; norm_num
  have husq : u*u ≤ (1/32:ℝ)*(1/32) := mul_le_mul hu32 hu32 hu (by norm_num)
  have hb' (x y : ℝ) (hx : |x| ≤ (R : ℝ)) (hy : |y| ≤ (R : ℝ)) : |x-y| ≤ 2*(R : ℝ) := by
    simpa [two_mul] using abs_sub_of_abs_le hx hy
  have h₁ := local_product_error (R : ℝ) u (b.1-a.1) (c.2-a.2) _ _ hrp.le hu
    (hb' _ _ hb.1 ha.1) (hb' _ _ hc.2 ha.2)
    (difference_error hR _ _ hb.1 ha.1) (difference_error hR _ _ hc.2 ha.2)
  have h₂ := local_product_error (R : ℝ) u (b.2-a.2) (c.1-a.1) _ _ hrp.le hu
    (hb' _ _ hb.2 ha.2) (hb' _ _ hc.1 ha.1)
    (difference_error hR _ _ hb.2 ha.2) (difference_error hR _ _ hc.1 ha.1)
  have hsum := abs_sub_of_abs_le h₁ h₂
  have he : turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) - turn66 a b c =
      ((unroundCoord R b.1-unroundCoord R a.1)*(unroundCoord R c.2-unroundCoord R a.2)
        -(b.1-a.1)*(c.2-a.2)) -
      ((unroundCoord R b.2-unroundCoord R a.2)*(unroundCoord R c.1-unroundCoord R a.1)
        -(b.2-a.2)*(c.1-a.1)) := by
    unfold turn66 unroundPoint
    dsimp
    ring
  rw [he]
  refine hsum.trans ?_
  nlinarith only [hmul, husq]

#print axioms turn_rounding_error

end ReflexivityWalk

namespace ReflexivityWalk

theorem rounded_order {R : ℕ} (hR : 1 ≤ R) {x y : Pt66}
    (hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ))
    (hy : |y.1| ≤ (R : ℝ) ∧ |y.2| ≤ (R : ℝ))
    (hxy : x.1 + 1 ≤ y.1) :
    (roundGrid R x hx).1.val < (roundGrid R y hy).1.val := by
  have h := abs_le.mp (difference_error hR y.1 x.1 hy.1 hx.1)
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hscale : 0 < 64 * (R : ℝ) := by positivity
  have he : 2 / (64 * (R : ℝ)) ≤ 1/2 := by
    apply (div_le_iff₀ hscale).mpr
    linarith
  have hlt : unroundCoord R x.1 < unroundCoord R y.1 := by linarith [h.1]
  unfold unroundCoord at hlt
  have hlt' : (roundCoord R x.1 : ℝ) < (roundCoord R y.1 : ℝ) :=
    (div_lt_div_iff_of_pos_right hscale).mp (by linarith)
  exact_mod_cast hlt'

theorem rounded_turn_sign {R : ℕ} (hR : 1 ≤ R) (a b c : Pt66)
    (ha : |a.1| ≤ (R : ℝ) ∧ |a.2| ≤ (R : ℝ))
    (hb : |b.1| ≤ (R : ℝ) ∧ |b.2| ≤ (R : ℝ))
    (hc : |c.1| ≤ (R : ℝ) ∧ |c.2| ≤ (R : ℝ))
    (hm : 1 ≤ |turn66 a b c|) :
    let d := orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc)
    d ≠ 0 ∧ (0 < d ↔ 0 < turn66 a b c) := by
  dsimp
  have hz : 0 < (64 * (R : ℝ)) ^ 2 := by positivity
  have hx := abs_le.mp (turn_rounding_error hR a b c ha hb hc)
  have hcast := turn_roundGrid hR a b c ha hb hc
  by_cases h : 0 < turn66 a b c
  · rw [abs_of_pos h] at hm
    have ht : 0 < turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) := by
      linarith [hx.1]
    have hdp := mul_pos hz ht
    rw [← hcast] at hdp
    have hd : 0 < orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) := by
      exact_mod_cast hdp
    exact ⟨hd.ne', iff_of_true hd h⟩
  · rw [abs_of_nonpos (le_of_not_gt h)] at hm
    have ht : turn66 (unroundPoint R a) (unroundPoint R b) (unroundPoint R c) < 0 := by
      linarith [hx.2]
    have hdn := mul_neg_of_pos_of_neg hz ht
    rw [← hcast] at hdn
    have hd : orient66 (roundGrid R a ha) (roundGrid R b hb) (roundGrid R c hc) < 0 := by
      exact_mod_cast hdn
    exact ⟨hd.ne, iff_of_false (not_lt_of_gt hd) h⟩

theorem valid_roundGrid {n R : ℕ} (hR : 1 ≤ R)
    (p : PointFamily n) (hbounded : ∀ i, |(p i).1| ≤ (R : ℝ) ∧ |(p i).2| ≤ (R : ℝ))
    (hx : ∀ i j, i.val = 0 → j.val ≠ 0 → (p i).1 + 1 ≤ (p j).1)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |turn66 (p i) (p j) (p k)|) :
    let q := fun i => roundGrid R (p i) (hbounded i)
    valid66 q = true ∧ signs66 q = realSigns p := by
  dsimp
  constructor
  · rw [valid66, decide_eq_true_eq]
    exact ⟨fun i j hi hj => rounded_order hR (hbounded i) (hbounded j) (hx i j hi hj),
      fun i j k hij hik hjk =>
        (rounded_turn_sign hR _ _ _ (hbounded i) (hbounded j) (hbounded k)
          (ht i j k hij hik hjk)).1⟩
  · funext i j k
    unfold signs66 realSigns
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases hij : i = j
    · subst j
      simp [turn66, orient66]
    by_cases hik : i = k
    · subst k
      simp [turn66, orient66]
    by_cases hjk : j = k
    · subst k
      simp [turn66, orient66, mul_comm]
    exact (rounded_turn_sign hR _ _ _ (hbounded i) (hbounded j) (hbounded k)
      (ht i j k hij hik hjk)).2

#print axioms valid_roundGrid

end ReflexivityWalk
