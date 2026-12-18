import MonomialReduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace ReflexivityWalk

open scoped BigOperators Polynomial Matrix
open Polynomial

private def successorExponent {ι : Type*} [DecidableEq ι]
    (i : ι) (v : BasisExponents ι) (j : ι) : ℕ :=
  basisExponent v j + if j = i then 1 else 0

private theorem monomialPoint_successor {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid R] (i : ι) (v : BasisExponents ι) (x : ι → R) :
    monomialPoint x (successorExponent i v) = x i * monomialPoint x (basisExponent v) := by
  unfold monomialPoint successorExponent
  simp only [pow_add, Finset.prod_mul_distrib]
  have h : (∏ j, x j ^ (if j = i then 1 else 0)) = x i := by
    have hd : (fun j => x j ^ (if j = i then 1 else 0)) =
        (fun j => if j = i then x i else 1) := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    rw [hd]
    simp
  rw [h, mul_comm]

private theorem eigen_equation_eval_charpoly {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) (v : J → ℝ) (lambda : ℝ) (a : J) (ha : v a = 1)
    (h : M.mulVec v = lambda • v) : M.charpoly.eval lambda = 0 := by
  rw [Matrix.eval_charpoly]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := a)
    (v := v) _ (by simp [ha])
  rw [Matrix.sub_mulVec, h]
  simp

abbrev ParameterPolynomial := ℤ[X][X]

noncomputable def evaluateParameters (t z : ℝ) : ParameterPolynomial →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) t) z

noncomputable def scaledCharacteristic {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) : ParameterPolynomial :=
  M.charpoly.comp (C X * X)

private theorem scaledCharacteristic_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) : scaledCharacteristic M ≠ 0 := by
  have hdeg : natDegree (C (X : ℤ[X]) * (X : ParameterPolynomial)) = 1 := by
    rw [natDegree_C_mul X_ne_zero, natDegree_X]
  have hdeg' : natDegree (C (X : ℤ[X]) * (X : ParameterPolynomial)) ≠ 0 :=
    hdeg.symm ▸ one_ne_zero
  have hc : (scaledCharacteristic M).coeff M.charpoly.natDegree =
      (X : ℤ[X]) ^ M.charpoly.natDegree := by
    unfold scaledCharacteristic
    simpa only [hdeg, Nat.mul_one, leadingCoeff_C_mul_X, M.charpoly_monic.leadingCoeff, one_mul]
      using coeff_comp_degree_mul_degree (p := M.charpoly)
        (q := C (X : ℤ[X]) * (X : ParameterPolynomial)) hdeg'
  intro h
  rw [h, coeff_zero] at hc
  exact (pow_ne_zero _ X_ne_zero) hc.symm

private theorem evaluate_scaledCharacteristic {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) (t z : ℝ) :
    evaluateParameters t z (scaledCharacteristic M) =
      (M.map (eval₂RingHom (Int.castRingHom ℝ) t)).charpoly.eval (t*z) := by
  rw [Matrix.charpoly_map]
  unfold scaledCharacteristic evaluateParameters
  simp only [coe_eval₂RingHom, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval_map]

private theorem bivariateLength_neg (p : ParameterPolynomial) :
    bivariateLength (-p) = bivariateLength p := by
  simp only [bivariateLength, coefficientLength, Polynomial.sum_def, support_neg, coeff_neg]
  apply Finset.sum_congr rfl
  intro i _
  simp [integerLength, coefficientLength, Polynomial.sum_def]

private theorem bivariateLength_sub (p q : ParameterPolynomial) :
    bivariateLength (p-q) ≤ bivariateLength p + bivariateLength q := by
  rw [sub_eq_add_neg, ← bivariateLength_neg q]
  simpa only [bivariateLength_neg] using bivariateLength_add p (-q)

private theorem bivariateLength_prod {J : Type*} (s : Finset J) (p : J → ParameterPolynomial)
    (B : ℕ) (h : ∀ j ∈ s, bivariateLength (p j) ≤ B) :
    bivariateLength (∏ j ∈ s, p j) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    simpa only [monomial_zero_left, C_1, integerLength_one] using
      (bivariateLength_monomial 0 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (bivariateLength_mul _ _).trans
      (Nat.mul_le_mul (h a (Finset.mem_insert_self ..))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem scaledCharacteristic_length {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℤ[X]) (B : ℕ) (hB : ∀ i j, integerLength (M i j) ≤ B) :
    bivariateLength (scaledCharacteristic M) ≤
      (Fintype.card J).factorial * (B+1) ^ Fintype.card J := by
  classical
  let f : ParameterPolynomial →+* ParameterPolynomial := eval₂RingHom C (C X * X)
  have hmatrix : scaledCharacteristic M = (M.charmatrix.map f).det := by
    unfold scaledCharacteristic Matrix.charpoly
    exact f.map_det M.charmatrix
  have hC (a : ℤ[X]) : bivariateLength (C a) = integerLength a := by
    rw [← monomial_zero_left, bivariateLength_monomial]
  have hX : bivariateLength (C (X : ℤ[X]) * (X : ParameterPolynomial)) = 1 := by
    rw [← pow_one (X : ParameterPolynomial), C_mul_X_pow_eq_monomial,
      bivariateLength_monomial]
    have hh : (X : ℤ[X]) = monomial 1 1 := rfl
    rw [hh, integerLength_monomial]
    decide
  have hentries (i j : J) : bivariateLength ((M.charmatrix.map f) i j) ≤ B+1 := by
    change bivariateLength (f (M.charmatrix i j)) ≤ B+1
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq, map_sub]
      change bivariateLength (eval₂ C (C (X : ℤ[X]) * X) X -
        eval₂ C (C (X : ℤ[X]) * X) (C (M i i))) ≤ _
      rw [eval₂_X, eval₂_C]
      exact (bivariateLength_sub _ _).trans (by rw [hC,hX]; have hi := hB i i; omega)
    · rw [Matrix.charmatrix_apply_ne _ _ _ h, map_neg, bivariateLength_neg]
      change bivariateLength (eval₂ C (C (X : ℤ[X]) * X) (C (M i j))) ≤ _
      rw [eval₂_C, hC]
      exact (hB i j).trans (Nat.le_succ _)
  rw [hmatrix, Matrix.det_apply]
  refine (bivariateLength_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm J, (B+1) ^ Fintype.card J := by
      apply Finset.sum_le_sum
      intro σ _
      have hh := bivariateLength_prod Finset.univ
        (fun i => (M.charmatrix.map f) (σ i) i) (B+1) (fun i _ => hentries _ _)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simpa only [h, one_smul, Finset.card_univ] using hh
      · rw [h]
        have hn : (-1 : ℤˣ) • (∏ j, (M.charmatrix.map f) (σ j) j) =
            -(∏ j, (M.charmatrix.map f) (σ j) j) := by
          rw [Units.smul_def]
          simp
        rwa [hn, bivariateLength_neg, ← Finset.card_univ (α := J)]
    _ = _ := by simp [Fintype.card_perm]

private theorem successorExponent_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v : BasisExponents ι) :
    exponentWeight (successorExponent i v) ≤ 4 * Fintype.card ι + 1 := by
  unfold exponentWeight successorExponent
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : ι, 4 := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (v j).isLt
    _ = _ := by simp [mul_comm]

/-- Each coordinate of a solution of the fifth-power equations satisfies
an integer bivariate polynomial. Its parameter-times-coordinate substitution
is nonzero because the underlying matrix characteristic polynomial is monic. -/
theorem exists_stationary_elimination {ι α : Type*} [Fintype ι] [Fintype α]
    (tail : ι → α → ι → ℕ) (c : ι → α → ℤ[X])
    (hd : ∀ i a, exponentWeight (tail i a) ≤ 3)
    (B : ℕ) (hB : 1 ≤ B) (hc : ∀ i, (∑ a, integerLength (c i a)) ≤ B) (i : ι) :
    let N := 5 ^ Fintype.card ι
    ∃ p : ParameterPolynomial, p ≠ 0 ∧
      bivariateLength p ≤ N.factorial * (B ^ (4 * Fintype.card ι + 1) + 1)^N ∧
      ∀ (t : ℝ) (y : ι → ℝ),
        (∀ j, (y j)^5 = ∑ a, (c j a).eval₂ (Int.castRingHom ℝ) t *
          monomialPoint y (tail j a)) →
        ∀ z, y i = t*z → evaluateParameters t z p = 0 := by
  classical
  choose b hb_length hb using fun v : BasisExponents ι =>
    exists_monomial_reduction tail c hd B hB hc (successorExponent i v)
  let M : Matrix (BasisExponents ι) (BasisExponents ι) ℤ[X] := fun u v => b u v
  dsimp
  refine ⟨scaledCharacteristic M, scaledCharacteristic_ne_zero M, ?_, ?_⟩
  · have h := scaledCharacteristic_length M (B ^ (4 * Fintype.card ι + 1)) (fun u v =>
      (hb_length u v).trans (Nat.pow_le_pow_right (by omega) (successorExponent_weight i u)))
    simpa only [Fintype.card_fun, Fintype.card_fin] using h
  intro t y hy z hz
  rw [evaluate_scaledCharacteristic, ← hz]
  let m : BasisExponents ι → ℝ := fun v => monomialPoint y (basisExponent v)
  let zeroExponent : BasisExponents ι := fun _ => 0
  have hzero : m zeroExponent = 1 := by simp [m, zeroExponent, monomialPoint, basisExponent]
  apply eigen_equation_eval_charpoly _ m _ zeroExponent hzero
  ext v
  change (∑ w, eval₂ (Int.castRingHom ℝ) t (b v w) * m w) = y i * m v
  rw [← monomialPoint_successor]
  exact (hb v ℝ (eval₂RingHom (Int.castRingHom ℝ) t) y hy).symm


end ReflexivityWalk
