import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Tactic

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open Polynomial

/-- The sum of a nonnegative weight over the coefficients of a polynomial. -/
def coefficientLength {R : Type*} [Semiring R] (w : R → ℕ) (p : R[X]) : ℕ :=
  p.sum (fun _ a => w a)

theorem coefficientLength_add {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b) (p q : R[X]) :
    coefficientLength w (p+q) ≤ coefficientLength w p + coefficientLength w q := by
  classical
  let s := p.support ∪ q.support
  unfold coefficientLength
  rw [sum_eq_of_subset _ (fun _ => hzero) (show (p+q).support ⊆ s from support_add),
    sum_eq_of_subset _ (fun _ => hzero) (show p.support ⊆ s from Finset.subset_union_left),
    sum_eq_of_subset _ (fun _ => hzero) (show q.support ⊆ s from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by simpa only [coeff_add] using hadd (p.coeff n) (q.coeff n)

theorem coefficientLength_sum {R J : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b)
    (s : Finset J) (p : J → R[X]) :
    coefficientLength w (∑ j ∈ s, p j) ≤ ∑ j ∈ s, coefficientLength w (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientLength]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (coefficientLength_add hzero hadd _ _).trans (Nat.add_le_add_left ih _)

theorem coefficientLength_coeff {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (p : R[X]) (n : ℕ) : w (p.coeff n) ≤ coefficientLength w p := by
  classical
  by_cases h : n ∈ p.support
  · exact Finset.single_le_sum (f := fun j => w (p.coeff j))
      (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h, hzero]

theorem coefficientLength_mul {R : Type*} [Semiring R] {w : R → ℕ}
    (hzero : w 0 = 0) (hadd : ∀ a b, w (a+b) ≤ w a + w b)
    (hmul : ∀ a b, w (a*b) ≤ w a * w b) (p q : R[X]) :
    coefficientLength w (p*q) ≤ coefficientLength w p * coefficientLength w q := by
  classical
  have hterm (i j : ℕ) :
      coefficientLength w (monomial (i+j) (p.coeff i*q.coeff j)) ≤
        w (p.coeff i) * w (q.coeff j) := by
    unfold coefficientLength
    rw [sum_monomial_index _ _ (show (fun (_ : ℕ) a => w a) (i+j) 0 = 0 from hzero)]
    exact hmul (p.coeff i) (q.coeff j)
  calc
    _ = coefficientLength w (∑ i ∈ p.support, ∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j)) := by
      rw [mul_eq_sum_sum]
      rfl
    _ ≤ ∑ i ∈ p.support, coefficientLength w (∑ j ∈ q.support,
        monomial (i+j) (p.coeff i * q.coeff j)) := coefficientLength_sum hzero hadd _ _
    _ ≤ ∑ i ∈ p.support, w (p.coeff i) * coefficientLength w q := by
      apply Finset.sum_le_sum
      intro i _
      change _ ≤ w (p.coeff i) * (∑ j ∈ q.support, w (q.coeff j))
      rw [Finset.mul_sum]
      exact (coefficientLength_sum hzero hadd _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := (Finset.sum_mul ..).symm

def integerLength (p : ℤ[X]) : ℕ := coefficientLength Int.natAbs p

noncomputable def bivariateLength (p : ℤ[X][X]) : ℕ := coefficientLength integerLength p

@[simp] theorem integerLength_zero : integerLength 0 = 0 := by simp [integerLength, coefficientLength]

theorem integerLength_add (p q : ℤ[X]) :
    integerLength (p+q) ≤ integerLength p + integerLength q :=
  coefficientLength_add rfl Int.natAbs_add_le _ _

theorem integerLength_mul (p q : ℤ[X]) :
    integerLength (p*q) ≤ integerLength p * integerLength q :=
  coefficientLength_mul rfl Int.natAbs_add_le (fun a b => (Int.natAbs_mul a b).le) _ _

theorem integerLength_sum {J : Type*} (s : Finset J) (p : J → ℤ[X]) :
    integerLength (∑ j ∈ s, p j) ≤ ∑ j ∈ s, integerLength (p j) :=
  coefficientLength_sum rfl Int.natAbs_add_le s p

@[simp] theorem integerLength_monomial (n : ℕ) (a : ℤ) :
    integerLength (monomial n a) = a.natAbs := by
  simp [integerLength, coefficientLength]

@[simp] theorem integerLength_one : integerLength 1 = 1 := by
  simpa only [monomial_zero_left, C_1, Int.natAbs_one] using integerLength_monomial 0 1

@[simp] theorem bivariateLength_zero : bivariateLength 0 = 0 := by simp [bivariateLength, coefficientLength]

theorem bivariateLength_add (p q : ℤ[X][X]) :
    bivariateLength (p+q) ≤ bivariateLength p + bivariateLength q :=
  coefficientLength_add integerLength_zero integerLength_add _ _

theorem bivariateLength_mul (p q : ℤ[X][X]) :
    bivariateLength (p*q) ≤ bivariateLength p * bivariateLength q :=
  coefficientLength_mul integerLength_zero integerLength_add integerLength_mul _ _

theorem bivariateLength_sum {J : Type*} (s : Finset J) (p : J → ℤ[X][X]) :
    bivariateLength (∑ j ∈ s, p j) ≤ ∑ j ∈ s, bivariateLength (p j) :=
  coefficientLength_sum integerLength_zero integerLength_add s p

@[simp] theorem bivariateLength_monomial (n : ℕ) (a : ℤ[X]) :
    bivariateLength (monomial n a) = integerLength a := by
  simp [bivariateLength, coefficientLength]

theorem bivariateLength_coeff (p : ℤ[X][X]) (i j : ℕ) :
    ((p.coeff i).coeff j).natAbs ≤ bivariateLength p :=
  (coefficientLength_coeff rfl (p.coeff i) j).trans
    (coefficientLength_coeff integerLength_zero p i)

theorem bivariate_coefficient_swap (P : ℤ[X][X]) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, coeff_add, hP, hQ]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, coeff_add, ha, hb]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [coeff_monomial, hi, hj]


end ReflexivityWalk
