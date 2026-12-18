import StationaryElimination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology
open Polynomial Filter

private noncomputable def limitEvaluation (z t : ℝ) : ParameterPolynomial →+* ℝ :=
  ((aevalAeval z t : ParameterPolynomial →ₐ[ℤ] ℝ).toRingHom)

private theorem int_aeval_eq_eval₂ {x : ℝ} (p : ℤ[X]) :
    aeval x p = p.eval₂ (Int.castRingHom ℝ) x := rfl

private theorem limitEvaluation_eq (z t : ℝ) :
    limitEvaluation z t = evaluateParameters z t := by
  apply Polynomial.ringHom_ext
  · intro a
    change aevalAeval z t (C a) = _
    rw [aevalAeval_C, int_aeval_eq_eval₂]
    exact (eval₂_C (eval₂RingHom (Int.castRingHom ℝ) z) t).symm
  · change aevalAeval z t (X : ParameterPolynomial) = _
    rw [aevalAeval_Y]
    exact (eval₂_X (eval₂RingHom (Int.castRingHom ℝ) z) t).symm

private theorem evaluateParameters_swap (t z : ℝ) (p : ParameterPolynomial) :
    limitEvaluation z t (Bivariate.swap p) = evaluateParameters t z p := by
  change aevalAeval z t (Bivariate.swap p) = _
  rw [Bivariate.aevalAeval_swap]
  exact congrArg (fun f : ParameterPolynomial →+* ℝ => f p) (limitEvaluation_eq t z)

private theorem continuous_evaluateParameters (p : ParameterPolynomial) :
    Continuous (fun tz : ℝ × ℝ => evaluateParameters tz.1 tz.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | monomial n a =>
    simp only [evaluateParameters, coe_eval₂RingHom, eval₂_monomial]
    exact (a.continuous_eval₂ (Int.castRingHom ℝ)).comp continuous_fst |>.fun_mul
      (continuous_snd.pow n)

/-- The first nonzero coefficient in the parameter is an integer polynomial
in the coordinate and vanishes at any finite limit along nonzero parameters. -/
theorem root_of_parameter_limit (P : ParameterPolynomial) (hP : P ≠ 0)
    (t x : ℕ → ℝ) (q : ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 q)) (htnz : ∀ l, t l ≠ 0)
    (hroot : ∀ l, evaluateParameters (t l) (x l) P = 0) :
    ∃ d : ℕ, (Bivariate.swap P).coeff d ≠ 0 ∧
      ((Bivariate.swap P).coeff d).eval₂ (Int.castRingHom ℝ) q = 0 := by
  let S := Bivariate.swap P
  have hS : S ≠ 0 := (map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hP
  let d := S.natTrailingDegree
  have hd : S.coeff d ≠ 0 :=
    Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_nonzero hS)
  have hdiv : X^d ∣ S := X_pow_dvd_iff.2 (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)
  obtain ⟨U,hU⟩ := hdiv
  have hconst : U.coeff 0 = S.coeff d := by
    rw [hU]
    simpa using (coeff_X_pow_mul U d 0).symm
  have hz (l : ℕ) : limitEvaluation (x l) (t l) U = 0 := by
    have h := hroot l
    rw [← evaluateParameters_swap] at h
    change limitEvaluation (x l) (t l) S = 0 at h
    rw [hU, map_mul, map_pow] at h
    have hX : limitEvaluation (x l) (t l) X = t l := aevalAeval_Y _ _
    rw [hX] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (htnz l))
  have heq (z t : ℝ) : limitEvaluation z t U =
      evaluateParameters t z (Bivariate.swap U) := by
    rw [← evaluateParameters_swap, Bivariate.swap_swap_apply]
  have hconv : Tendsto (fun l => limitEvaluation (x l) (t l) U) atTop
      (𝓝 (limitEvaluation q 0 U)) := by
    simp only [heq]
    exact (continuous_evaluateParameters (Bivariate.swap U)).continuousAt.tendsto.comp
      (ht.prodMk_nhds hx)
  have hval : limitEvaluation q 0 U = 0 := by
    simp only [hz] at hconv
    exact tendsto_nhds_unique hconv tendsto_const_nhds
  have hzero : limitEvaluation q 0 U = aeval q (U.coeff 0) := by
    rw [limitEvaluation_eq, int_aeval_eq_eval₂]
    exact eval₂_at_zero (f := eval₂RingHom (Int.castRingHom ℝ) q)
  rw [hzero, hconst, int_aeval_eq_eval₂] at hval
  exact ⟨d, hd, hval⟩


end ReflexivityWalk
