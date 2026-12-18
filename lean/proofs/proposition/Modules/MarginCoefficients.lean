import MarginPolynomials

namespace ReflexivityWalk

open MvPolynomial

private theorem coeff_X_abs {ι : Type*} [DecidableEq ι] (v : ι) (m : ι →₀ ℕ) :
    |(X v : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  rw [coeff_X]
  split_ifs <;> norm_num

private theorem coeff_XX_abs {ι : Type*} [DecidableEq ι] (v w : ι) (m : ι →₀ ℕ) :
    |(X v * X w : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  unfold X
  rw [monomial_mul_monomial, coeff_monomial]
  split_ifs <;> norm_num

private theorem coeff_one_abs {ι : Type*} [DecidableEq ι] (m : ι →₀ ℕ) :
    |(1 : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  rw [coeff_one]
  split_ifs <;> norm_num

private theorem coeff_turn_abs {n : ℕ} (i j k : Fin n) (m : PointVariables n →₀ ℕ) :
    |(turnPolynomial i j k).coeff m| ≤ 8 := by
  unfold turnPolynomial xVar yVar
  simp only [sub_mul, mul_sub, coeff_sub]
  have h1 := coeff_XX_abs (j,false) (k,true) m
  have h2 := coeff_XX_abs (j,false) (i,true) m
  have h3 := coeff_XX_abs (i,false) (k,true) m
  have h4 := coeff_XX_abs (i,false) (i,true) m
  have h5 := coeff_XX_abs (j,true) (k,false) m
  have h6 := coeff_XX_abs (j,true) (i,false) m
  have h7 := coeff_XX_abs (i,true) (k,false) m
  have h8 := coeff_XX_abs (i,true) (i,false) m
  rw [abs_le] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  constructor <;> linarith

theorem marginPolynomial_coeff {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1))
    (u : PointVariables (m+1) →₀ ℕ) : |(marginPolynomial s a).coeff u| ≤ 9 := by
  unfold marginPolynomial
  split_ifs
  · unfold xVar
    have h1 := coeff_X_abs (a.2.2,false) u
    have h2 := coeff_X_abs (0,false) u
    have h3 := coeff_one_abs u
    simp only [coeff_sub]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  · simp
  · have h := coeff_turn_abs a.1 a.2.1 a.2.2 u
    have h1 := coeff_one_abs u
    rw [coeff_sub, abs_le]
    rw [abs_le] at h h1
    constructor <;> linarith
  · have h := coeff_turn_abs a.1 a.2.1 a.2.2 u
    have h1 := coeff_one_abs u
    rw [coeff_sub, coeff_neg, abs_le]
    rw [abs_le] at h h1
    constructor <;> linarith
  · simp

#print axioms marginPolynomial_coeff

end ReflexivityWalk
