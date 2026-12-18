import MarginCoefficients

namespace ReflexivityWalk

open MvPolynomial

def strictEffectiveBound (m R : ℕ) : Prop :=
  ∀ family : MarginIndex (m+1) → MvPolynomial (PointVariables (m+1)) ℤ,
    (∀ a, (family a).totalDegree ≤ 2) →
    (∀ a u, |(family a).coeff u| ≤ 9) →
    ∀ p : Fin (m+1) → Pt66,
      ∃ q : Fin (m+1) → Pt66,
        (∀ i, |(q i).1| ≤ (R : ℝ) ∧ |(q i).2| ≤ (R : ℝ)) ∧
        ∀ a, (polynomialValue p (family a) < 0 ↔ polynomialValue q (family a) < 0) ∧
          (0 < polynomialValue p (family a) ↔ 0 < polynomialValue q (family a))

theorem bounded_from_strict_effective (m R : ℕ) (h : strictEffectiveBound m R) :
    boundedUnitMargins m R := by
  intro p hp hl
  obtain ⟨scale,_,hg,ht,hs⟩ := unit_margin_scale p hp hl
  let r : Fin (m+1) → Pt66 := fun i => scale • p i
  let poly := marginPolynomial (realSigns p)
  have hreal : ∀ a, 0 ≤ polynomialValue r (poly a) := by
    apply (marginPolynomial_values (realSigns p) r).2
    refine ⟨fun j hj => hg 0 j rfl (fun e => hj (Fin.ext e)), ?_⟩
    intro i j k hij hik hjk
    have hm := ht i j k hij hik hjk
    have hsign := congrFun (congrFun (congrFun hs i) j) k
    unfold realSigns at hsign
    change decide (0 < turn66 (r i) (r j) (r k)) = (realSigns p) i j k at hsign
    rw [← hsign]
    by_cases hh : 0 < turn66 (r i) (r j) (r k)
    · rw [abs_of_pos hh] at hm
      simp [hh, hm]
    · rw [abs_of_nonpos (le_of_not_gt hh)] at hm
      have hh' : turn66 (r i) (r j) (r k) ≤ -1 := by linarith
      simp [hh, hh']
  obtain ⟨q,hbox,htransfer⟩ := h poly (marginPolynomial_degree _) (marginPolynomial_coeff _) r
  have hq : ∀ a, 0 ≤ polynomialValue q (poly a) := fun a =>
    le_of_not_gt fun he => (not_lt_of_ge (hreal a)) ((htransfer a).1.mpr he)
  obtain ⟨hx,ht⟩ := (marginPolynomial_values (realSigns p) q).mp hq
  refine ⟨q, ?_, hbox, ?_, ?_⟩
  · funext i j k
    apply Bool.eq_iff_iff.mpr
    simp only [realSigns, decide_eq_true_eq]
    by_cases hij : i = j
    · subst j; simp [turn66]
    by_cases hik : i = k
    · subst k; simp [turn66]
    by_cases hjk : j = k
    · subst k; simp [turn66, mul_comm]
    have h := ht i j k hij hik hjk
    change (if decide (0 < turn66 (p i) (p j) (p k)) = true then
      1 ≤ turn66 (q i) (q j) (q k) else turn66 (q i) (q j) (q k) ≤ -1) at h
    by_cases hp' : 0 < turn66 (p i) (p j) (p k) <;> simp [hp'] at h ⊢ <;> linarith
  · intro i j hi hj
    have hi' : i = 0 := Fin.ext hi
    rw [hi']
    exact hx j (fun h => hj (congrArg Fin.val h))
  · intro i j k hij hik hjk
    have h := ht i j k hij hik hjk
    split_ifs at h
    · exact h.trans (le_abs_self _)
    · exact (show 1 ≤ -(turn66 (q i) (q j) (q k)) by linarith).trans (neg_le_abs _)

theorem frozen_from_orientation_and_strict_bound
    (orient : ∀ m, 2 ≤ m → orientationLaw m)
    (effective : ∀ m, 2 ≤ m → strictEffectiveBound m (2 ^ (2 ^ (80*(m+1))))) :
    wishpool_target_prop :=
  frozen_of_geometry orient fun m hm => bounded_from_strict_effective m _ (effective m hm)

#print axioms frozen_from_orientation_and_strict_bound

end ReflexivityWalk
