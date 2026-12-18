import RegularizedMinimum
import MonomialReduction
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open MvPolynomial

abbrev CubicExponents (ι : Type*) [Fintype ι] :=
  {v : ι → Fin 4 // exponentWeight (fun i => (v i).val) ≤ 3}

def cubicExponent {ι : Type*} [Fintype ι] (v : CubicExponents ι) : ι → ℕ := fun i => (v.1 i).val

noncomputable def asFinsupp {ι : Type*} [Fintype ι] (u : ι → ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm u

@[simp] theorem asFinsupp_apply {ι : Type*} [Fintype ι] (u : ι → ℕ) (i : ι) :
    asFinsupp u i = u i := by
  simp [asFinsupp]

private theorem sum_exponent_eq {ι : Type*} [Fintype ι] (m : ι →₀ ℕ) :
    m.sum (fun _ e => e) = exponentWeight m :=
  m.sum_fintype _ (fun _ => rfl)

private theorem cubicExponent_injective {ι : Type*} [Fintype ι] :
    Function.Injective (cubicExponent : CubicExponents ι → ι → ℕ) := by
  intro a b hab
  apply Subtype.ext
  funext i
  exact Fin.ext (congrFun hab i)

theorem cubic_full_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℤ)
    (hp : p.totalDegree ≤ 3) (x : ι → ℝ) :
    intPolynomialValue x p =
      ∑ v : CubicExponents ι, (p.coeff (asFinsupp (cubicExponent v)) : ℝ) *
        monomialPoint x (cubicExponent v) := by
  classical
  have himage : p.support ⊆ Finset.univ.image
      (fun v : CubicExponents ι => asFinsupp (cubicExponent v)) := by
    intro m hm
    have hdeg := (sum_exponent_eq m).symm ▸ (le_totalDegree hm).trans hp
    have hb (i : ι) : m i < 4 := by
      have hh : m i ≤ exponentWeight m :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    let v : CubicExponents ι := ⟨fun i => ⟨m i, hb i⟩, hdeg⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by ext; simp [cubicExponent, v]⟩
  have hinj : Function.Injective (fun v : CubicExponents ι => asFinsupp (cubicExponent v)) :=
    Finsupp.equivFunOnFinite.symm.injective.comp cubicExponent_injective
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) x p = _
  rw [MvPolynomial.eval₂_eq]
  have hprod (m : ι →₀ ℕ) : (∏ i ∈ m.support, x i ^ m i) = monomialPoint x m :=
    m.prod_fintype (fun i e => x i ^ e) (fun _ => pow_zero _)
  simp_rw [hprod]
  simp only [Int.coe_castRingHom]
  let summand (m : ι →₀ ℕ) := (p.coeff m : ℝ) * monomialPoint x m
  change ∑ m ∈ p.support, summand m = _
  rw [Finset.sum_subset himage (f := summand) (by
    intro m _ hm
    simp [summand, MvPolynomial.notMem_support_iff.mp hm])]
  rw [Finset.sum_image (by intro a _ b _ h; exact hinj h)]
  apply Finset.sum_congr rfl
  intro v _
  congr 1

theorem partial_derivative_cubic {ι : Type*} [Fintype ι] (i : ι)
    (p : MvPolynomial ι ℤ) (hd : p.totalDegree ≤ 4) :
    (pderiv i p).totalDegree ≤ 3 := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  have hcoeff : (pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hmem : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr fun h => hcoeff (by rw [h, zero_mul])
  have hsum := (le_totalDegree hmem).trans hd
  rw [sum_exponent_eq] at hsum ⊢
  have hadd : exponentWeight (⇑(m + Finsupp.single i 1 : ι →₀ ℕ)) = exponentWeight m + 1 := by
    unfold exponentWeight
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
    simp
  omega

noncomputable def scaledTailCoefficient {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℤ) (v : CubicExponents ι) : ℤ[X] :=
  Polynomial.C (-p.coeff (asFinsupp (cubicExponent v))) *
    Polynomial.X ^ (4 - exponentWeight (cubicExponent v))

theorem scaled_stationary_equations {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial ι ℤ) (hp : ∀ i, (p i).totalDegree ≤ 3)
    (t : ℝ) (x : ι → ℝ) (h : ∀ i, t * (x i)^5 + intPolynomialValue x (p i) = 0) (i : ι) :
    (t * x i)^5 = ∑ v : CubicExponents ι,
      (scaledTailCoefficient (p i) v).eval₂ (Int.castRingHom ℝ) t *
        monomialPoint (fun j => t * x j) (cubicExponent v) := by
  classical
  have hv (v : CubicExponents ι) :
      monomialPoint (fun j => t * x j) (cubicExponent v) =
        t ^ exponentWeight (cubicExponent v) * monomialPoint x (cubicExponent v) := by
    simp only [monomialPoint, mul_pow, Finset.prod_mul_distrib, exponentWeight,
      Finset.prod_pow_eq_pow_sum]
  have hterm (v : CubicExponents ι) :
      (scaledTailCoefficient (p i) v).eval₂ (Int.castRingHom ℝ) t *
          monomialPoint (fun j => t*x j) (cubicExponent v) =
        -(t^4) * ((p i).coeff (asFinsupp (cubicExponent v)) * monomialPoint x (cubicExponent v)) := by
    rw [scaledTailCoefficient, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X, map_neg, Int.coe_castRingHom, hv]
    have hv' : 4 - exponentWeight (cubicExponent v) + exponentWeight (cubicExponent v) = 4 :=
      Nat.sub_add_cancel (v.2.trans (by decide))
    calc
      _ = -(t^(4 - exponentWeight (cubicExponent v)) * t^(exponentWeight (cubicExponent v))) *
          ((p i).coeff (asFinsupp (cubicExponent v)) * monomialPoint x (cubicExponent v)) := by ring
      _ = _ := by rw [← pow_add, hv']
  simp_rw [hterm, ← Finset.mul_sum, ← cubic_full_sum _ (hp i), mul_pow]
  have he := congrArg (fun z : ℝ => t^4 * z) (h i)
  simp only [mul_add, mul_zero] at he
  linear_combination he


end ReflexivityWalk
