import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

namespace ReflexivityWalk

open Filter Set
open scoped BigOperators Topology

private def violation (x : ℝ) : ℝ := (min x 0)^2

private theorem violation_nonneg (x : ℝ) : 0 ≤ violation x := sq_nonneg _

private theorem violation_eq_zero {x : ℝ} : violation x = 0 ↔ 0 ≤ x := by
  by_cases h : x < 0
  · simp [violation, min_eq_left h.le, h.ne, not_le_of_gt h]
  · simp [violation, le_of_not_gt h]

private theorem continuous_violation : Continuous violation :=
  (continuous_id.min continuous_const).pow _

private theorem hasDerivAt_violation (x : ℝ) : HasDerivAt violation (2 * min x 0) x := by
  by_cases hn : x < 0
  · rw [min_eq_left hn.le]
    have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2*x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hn] with y hy
    exact congrArg (fun t : ℝ => t^2) (min_eq_left (mem_Iio.mp hy).le)
  by_cases hp : 0 < x
  · rw [min_eq_right hp.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hp] with y hy
    simp [violation, min_eq_right (mem_Ioi.mp hy).le]
  have hx : x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
  subst x
  rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_left_right]
  have hsquare : HasDerivAt (fun y : ℝ => y^2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
  constructor
  · have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun y hy => ne_of_lt (mem_Iio.mp hy))
    apply (hsquare.tendsto_slope.mono_left hle).congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
    simp [slope, violation, min_eq_left (mem_Iio.mp hy).le]
  · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun y hy => ne_of_gt (mem_Ioi.mp hy))
    apply ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).tendsto_slope.mono_left hle).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    simp [slope, violation, min_eq_right (mem_Ioi.mp hy).le]

private def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i)^6

private theorem energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ energy x :=
  Finset.sum_nonneg fun i _ => even_two.mul_right 3 |>.pow_nonneg (x i)

private theorem coord_pow_le_energy {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    (x i)^6 ≤ energy x :=
  Finset.single_le_sum (f := fun j => (x j)^6)
    (fun j _ => even_two.mul_right 3 |>.pow_nonneg (x j)) (Finset.mem_univ i)

private theorem continuous_energy {ι : Type*} [Fintype ι] :
    Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow _

private theorem compact_energy_sublevel {ι : Type*} [Fintype ι] (x₀ : ι → ℝ) :
    IsCompact {x : ι → ℝ | energy x ≤ energy x₀} := by
  apply (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := -(energy x₀ + 1))
    (b := energy x₀ + 1)).of_isClosed_subset
    (isClosed_le continuous_energy continuous_const)
  intro y hy
  let C := energy x₀ + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith [energy_nonneg x₀]
  have hCpow : energy x₀ < C^6 := by
    have hh : C ≤ C^6 := by
      simpa using pow_le_pow_right₀ hC (show 1 ≤ (6 : ℕ) by decide)
    dsimp [C] at *
    linarith
  rw [mem_univ_pi]
  intro i
  change y i ∈ Icc (-C) C
  rw [mem_Icc, ← abs_le]
  by_contra! hn
  have h := pow_lt_pow_left₀ hn (by linarith : 0 ≤ C) (by decide : (6 : ℕ) ≠ 0)
  have ha : |y i|^6 = (y i)^6 := by
    rw [← abs_pow]
    exact abs_of_nonneg ((show Even (6 : ℕ) by decide).pow_nonneg (y i))
  rw [ha] at h
  exact (not_lt_of_ge ((coord_pow_le_energy y i).trans hy)) (hCpow.trans h)

private def cost {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → (ι → ℝ) → ℝ) (ε : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ a, violation (p a x)) + ε * energy x

private theorem exists_regularized_minimum {ι α : Type*} [Fintype ι] [Fintype α]
    {p : α → (ι → ℝ) → ℝ} (hc : ∀ a, Continuous (p a))
    {ε : ℝ} (hε : 0 < ε) (x₀ : ι → ℝ) (h₀ : ∀ a, 0 ≤ p a x₀) :
    ∃ x, IsMinOn (cost p ε) univ x ∧ energy x ≤ energy x₀ ∧
      ∀ a, violation (p a x) ≤ ε * energy x₀ := by
  let B : Set (ι → ℝ) := {x | energy x ≤ energy x₀}
  have hcompact : IsCompact B := compact_energy_sublevel x₀
  have hcont : Continuous (cost p ε) :=
    (continuous_finsetSum _ fun a _ => continuous_violation.comp (hc a)).add
      (continuous_const.mul continuous_energy)
  have hx₀ : x₀ ∈ B := show energy x₀ ≤ energy x₀ from le_rfl
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn ⟨x₀, hx₀⟩ hcont.continuousOn
  have hbase : cost p ε x₀ = ε * energy x₀ := by
    simp [cost, fun a => violation_eq_zero.mpr (h₀ a)]
  have hx0 : cost p ε x ≤ ε * energy x₀ := (hmin hx₀).trans_eq hbase
  refine ⟨x, ?_, hx, ?_⟩
  · intro y _
    by_cases hy : y ∈ B
    · exact hmin hy
    · have h₁ : ε * energy x₀ ≤ ε * energy y :=
        mul_le_mul_of_nonneg_left (le_of_not_ge (show ¬energy y ≤ energy x₀ from hy)) hε.le
      have h₂ : 0 ≤ ∑ a, violation (p a y) :=
        Finset.sum_nonneg fun a _ => violation_nonneg _
      change cost p ε x ≤ cost p ε y
      unfold cost at hx0 ⊢
      linarith
  · intro a
    have hax : violation (p a x) ≤ ∑ b, violation (p b x) :=
      Finset.single_le_sum (fun b _ => violation_nonneg (p b x)) (Finset.mem_univ a)
    have hxx := mul_nonneg hε.le (energy_nonneg x)
    unfold cost at hx0
    linarith


open MvPolynomial

noncomputable def intPolynomialValue {ι : Type*} (x : ι → ℝ) :
    MvPolynomial ι ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x

private theorem continuous_intPolynomialValue {ι : Type*} (p : MvPolynomial ι ℤ) :
    Continuous (fun x => intPolynomialValue x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [intPolynomialValue, eval₂Hom_C] using
      (continuous_const : Continuous fun _ : ι → ℝ => Int.castRingHom ℝ a)
  | add p q hp hq =>
    simpa only [map_add, Pi.add_apply] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, intPolynomialValue, eval₂Hom_X', Pi.mul_apply] using hp.fun_mul (continuous_apply i)

private theorem hasDerivAt_intPolynomialValue_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℤ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun y => intPolynomialValue (Function.update x i y) p)
      (intPolynomialValue x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [pderiv_C, map_zero, intPolynomialValue, eval₂Hom_C] using
      hasDerivAt_const (x i) (Int.castRingHom ℝ a)
  | add p q hp hq =>
    simpa only [map_add, Pi.add_apply] using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun y => intPolynomialValue (Function.update x i y) (X j))
        (intPolynomialValue x (pderiv i (X j))) (x i) := by
      by_cases h : j = i
      · subst j
        simp only [intPolynomialValue, eval₂Hom_X', Function.update_self, pderiv_X_self, map_one]
        exact hasDerivAt_id (x i)
      · simpa only [intPolynomialValue, eval₂Hom_X', Function.update_of_ne h, pderiv_X_of_ne h, map_zero] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, Function.update_eq_self, add_comm, mul_comm, Pi.mul_apply] using
      hp.fun_mul hj

private noncomputable def activeSquare {α ι : Type*}
    (p : α → MvPolynomial ι ℤ) (active : Finset α) : MvPolynomial ι ℤ :=
  ∑ a ∈ active, p a ^ 2

private theorem stationary_of_regularized_min {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (ε : ℝ) (x : ι → ℝ)
    (hm : IsMinOn (cost (fun a y => intPolynomialValue y (p a)) ε) univ x)
    (i : ι) :
    let active := Finset.univ.filter (fun a => intPolynomialValue x (p a) < 0)
    ε * (6 * (x i)^5) + intPolynomialValue x (pderiv i (activeSquare p active)) = 0 := by
  classical
  let v : ℝ → ι → ℝ := Function.update x i
  have hv : v (x i) = x := Function.update_eq_self i x
  let d := ∑ a, (2 * min (intPolynomialValue x (p a)) 0) * intPolynomialValue x (pderiv i (p a))
  have hpenalty : HasDerivAt (fun y => ∑ a, violation (intPolynomialValue (v y) (p a))) d (x i) := by
    apply HasDerivAt.fun_sum
    intro a _
    have hu := hasDerivAt_intPolynomialValue_update (p a) x i
    change HasDerivAt (fun y => intPolynomialValue (v y) (p a)) _ _ at hu
    have hh := (hasDerivAt_violation (intPolynomialValue (v (x i)) (p a))).comp (x i) hu
    rw [hv] at hh
    exact hh
  have henergy : HasDerivAt (fun y => energy (v y)) (6 * (x i)^5) (x i) := by
    have hsum : HasDerivAt (fun y => ∑ j, (v y j)^6)
        (∑ j, if j = i then 6 * (x i)^5 else 0) (x i) := by
      apply HasDerivAt.fun_sum
      intro j _
      by_cases h : j = i
      · subst j
        simpa [v] using (hasDerivAt_id (x i)).fun_pow 6
      · simpa [v, h, Function.update_of_ne h] using hasDerivAt_const (x i) ((x j)^6)
    simpa only [energy, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum
  have hder : HasDerivAt (fun y => cost (fun a y => intPolynomialValue y (p a)) ε (v y))
      (d + ε * (6 * (x i)^5)) (x i) :=
    hpenalty.fun_add (henergy.const_mul ε)
  have hmin : IsMinOn (fun y => cost (fun a y => intPolynomialValue y (p a)) ε (v y)) univ (x i) := by
    intro y _
    change cost (fun a y => intPolynomialValue y (p a)) ε (v (x i)) ≤ _
    rw [hv]
    exact hm (mem_univ (v y))
  have hz := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hder
  have hd : intPolynomialValue x (pderiv i (activeSquare p (Finset.univ.filter
      (fun a => intPolynomialValue x (p a) < 0)))) = d := by
    simp only [activeSquare, map_sum, Finset.sum_filter, d]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hn : intPolynomialValue x (p a) < 0
    · simp only [hn, ite_true, min_eq_left hn.le, pderiv_pow, map_mul, Nat.reduceSub,
        pow_one]
      rw [map_natCast]
      rfl
    · simp [hn, min_eq_right (le_of_not_gt hn)]
  dsimp
  rw [hd, add_comm]
  exact hz

/-- Feasible weak polynomial inequalities have a feasible limit of positive
regularizations obeying one fixed system of polynomial stationary equations. -/
theorem stationary_approximation {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (x₀ : ι → ℝ)
    (h₀ : ∀ a, 0 ≤ intPolynomialValue x₀ (p a)) :
    ∃ (q : ι → ℝ) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) (active : Finset α),
      (∀ a, 0 ≤ intPolynomialValue q (p a)) ∧
      Tendsto x atTop (𝓝 q) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ l, 0 < t l) ∧
      ∀ l i, t l * (x l i)^5 +
        intPolynomialValue (x l) (pderiv i (∑ a ∈ active, p a ^ 2)) = 0 := by
  classical
  let ε : ℕ → ℝ := fun l => 1 / ((l : ℝ) + 1)
  have hε (l : ℕ) : 0 < ε l := by
    dsimp [ε]
    positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hmin henergy herr using fun l => exists_regularized_minimum
    (fun a => continuous_intPolynomialValue (p a)) (hε l) x₀ h₀
  obtain ⟨q, _, φ, hφ, hq⟩ := (compact_energy_sublevel x₀).tendsto_subseq
    (x := x) (fun l => henergy l)
  have hfeas (a : α) : 0 ≤ intPolynomialValue q (p a) := by
    apply violation_eq_zero.mp
    apply le_antisymm _ (violation_nonneg _)
    have hleft : Tendsto (fun l => violation (intPolynomialValue (x (φ l)) (p a)))
        atTop (𝓝 (violation (intPolynomialValue q (p a)))) :=
      (continuous_violation.comp (continuous_intPolynomialValue (p a))).continuousAt.tendsto.comp hq
    have hright : Tendsto (fun l => ε (φ l) * energy x₀) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply] using (ht.comp hφ.tendsto_atTop).mul_const (energy x₀)
    exact le_of_tendsto_of_tendsto' hleft hright (fun l => herr (φ l) a)
  let active : ℕ → Finset α := fun l =>
    Finset.univ.filter (fun a => intPolynomialValue (x (φ l)) (p a) < 0)
  obtain ⟨A, hA⟩ : ∃ A : Finset α, ∃ᶠ l in atTop, active l = A :=
    frequently_exists.mp (Frequently.of_forall (fun l => ⟨active l, rfl⟩))
  choose θ hθge hθ using frequently_atTop.mp hA
  have hθt : Tendsto θ atTop atTop := tendsto_atTop_mono hθge tendsto_id
  refine ⟨q, x ∘ φ ∘ θ, (fun l => 6 * ε (φ (θ l))), A, hfeas, hq.comp hθt, ?_, ?_, ?_⟩
  · simpa only [mul_zero, Function.comp_apply] using ((ht.comp hφ.tendsto_atTop).comp hθt).const_mul (6 : ℝ)
  · intro l
    exact mul_pos (by norm_num) (hε _)
  · intro l i
    have hs := stationary_of_regularized_min p (ε (φ (θ l))) (x (φ (θ l)))
      (hmin (φ (θ l))) i
    change ε (φ (θ l)) * (6 * x (φ (θ l)) i ^ 5) +
      intPolynomialValue (x (φ (θ l))) (pderiv i (activeSquare p (active (θ l)))) = 0 at hs
    rw [hθ l] at hs
    simpa only [Function.comp_apply, activeSquare, ← mul_assoc, mul_comm (6 : ℝ) (ε _)]
      using hs




end ReflexivityWalk
