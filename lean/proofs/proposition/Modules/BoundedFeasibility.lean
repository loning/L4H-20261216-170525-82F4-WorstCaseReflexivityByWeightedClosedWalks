import AlgebraicFeasibility
import TailBound
import Mathlib.Analysis.Polynomial.CauchyBound

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology NNReal
open MvPolynomial Filter

private theorem integer_root_bound (p : ℤ[X]) (h : p ≠ 0) (L : ℕ)
    (hL : ∀ j, (p.coeff j).natAbs ≤ L) (x : ℝ)
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    |x| < (L : ℝ) + 1 := by
  let f := Int.castRingHom ℝ
  let r := p.map f
  have hf : Function.Injective f := Int.cast_injective
  have hr : r ≠ 0 := fun h0 => h ((Polynomial.map_injective f hf) (by simpa only [Polynomial.map_zero] using h0))
  have hn (i : ℕ) : (‖r.coeff i‖₊ : ℝ) = ((p.coeff i).natAbs : ℝ) := by
    rw [coe_nnnorm, Real.norm_eq_abs, Polynomial.coeff_map]
    change |((p.coeff i : ℤ) : ℝ)| = _
    calc
      _ = (((|(p.coeff i)| : ℤ)) : ℝ) := Int.cast_abs.symm
      _ = _ := by
        have hcast := congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (p.coeff i)).symm
        simpa only [Int.cast_natCast] using hcast
  have hlead : 1 ≤ (‖r.leadingCoeff‖₊ : ℝ) := by
    unfold Polynomial.leadingCoeff
    rw [hn, Polynomial.natDegree_map_eq_of_injective hf]
    exact_mod_cast Nat.succ_le_of_lt
      (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr h))
  have hsup : (Finset.range r.natDegree).sup (fun j => ‖r.coeff j‖₊) ≤ (L : ℝ≥0) := by
    apply Finset.sup_le
    intro j _
    apply NNReal.coe_le_coe.mp
    rw [hn]
    exact_mod_cast hL j
  have hcb : Polynomial.cauchyBound r ≤ (L : ℝ≥0) + 1 := by
    unfold Polynomial.cauchyBound
    apply add_le_add_left
    have hnorm : (1 : ℝ≥0) ≤ ‖r.leadingCoeff‖₊ := NNReal.coe_le_coe.mp hlead
    calc
      _ ≤ (Finset.range r.natDegree).sup (fun j => ‖r.coeff j‖₊) :=
        div_le_self zero_le hnorm
      _ ≤ _ := hsup
  have his : r.IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact hx
  have result := (Polynomial.IsRoot.norm_lt_cauchyBound hr his).trans_le hcb
  have hreal : (‖x‖₊ : ℝ) < ((L : ℝ≥0) + 1 : ℝ≥0) := NNReal.coe_lt_coe.mpr result
  simpa only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hreal

/-- An effective bound for a feasible point of a finite system of integer
quadratic inequalities with all coefficients of absolute value at most nine. -/
theorem exists_bounded_feasible {α ι : Type*} [Fintype α] [Fintype ι]
    (p : α → MvPolynomial ι ℤ) (hd : ∀ a, (p a).totalDegree ≤ 2)
    (hc : ∀ a u, ((p a).coeff u).natAbs ≤ 9)
    (x₀ : ι → ℝ) (h₀ : ∀ a, 0 ≤ intPolynomialValue x₀ (p a)) :
    let B : ℕ := 324 * Fintype.card α * 20 ^ Fintype.card ι + 1
    let N : ℕ := 5 ^ Fintype.card ι
    let L : ℕ := N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N
    ∃ q : ι → ℝ, (∀ a, 0 ≤ intPolynomialValue q (p a)) ∧
      ∀ i, |q i| < (L : ℝ) + 1 := by
  classical
  dsimp
  let B : ℕ := 324 * Fintype.card α * 20 ^ Fintype.card ι + 1
  let N : ℕ := 5 ^ Fintype.card ι
  let L : ℕ := N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N
  obtain ⟨q,x,t,A,hfeas,hx,ht,htpos,hs⟩ := stationary_approximation p x₀ h₀
  refine ⟨q,hfeas,fun i => ?_⟩
  let G : MvPolynomial ι ℤ := ∑ a ∈ A, p a ^ 2
  let g (j : ι) := pderiv j G
  have hg (j : ι) : (g j).totalDegree ≤ 3 :=
    partial_derivative_cubic j G (active_square_degree p A hd)
  obtain ⟨P,hP,hsize,hzero⟩ := exists_stationary_elimination
    (ι := ι) (fun _ => cubicExponent) (fun j => scaledTailCoefficient (g j))
    (fun _ v => v.2) B (by dsimp [B]; omega)
    (fun j => (stationary_tail_bounded p A hc j).trans (Nat.le_succ _)) i
  have hlim : Tendsto (fun l => x l i) atTop (𝓝 (q i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hx
  obtain ⟨d,h₁,h₂⟩ := root_of_parameter_limit P hP t (fun l => x l i) (q i) ht hlim
    (fun l => (htpos l).ne') (fun l => hzero (t l) (fun j => t l * x l j)
      (fun j => scaled_stationary_equations g hg (t l) (x l) (hs l) j) _ rfl)
  change |q i| < (L : ℝ) + 1
  apply integer_root_bound _ h₁ L _ _ h₂
  intro j
  rw [bivariate_coefficient_swap]
  exact (bivariateLength_coeff P j d).trans hsize


end ReflexivityWalk
