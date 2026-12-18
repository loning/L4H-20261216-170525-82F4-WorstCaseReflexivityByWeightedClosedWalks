import CoefficientLength
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open Finset

def exponentWeight {ι : Type*} [Fintype ι] (u : ι → ℕ) : ℕ := ∑ i, u i

def monomialPoint {ι R : Type*} [Fintype ι] [CommMonoid R] (x : ι → R) (u : ι → ℕ) : R :=
  ∏ i, x i ^ u i

abbrev BasisExponents (ι : Type*) := ι → Fin 5

def basisExponent {ι : Type*} (v : BasisExponents ι) : ι → ℕ := fun i => (v i).val

private theorem monomialPoint_add {ι R : Type*} [Fintype ι] [CommMonoid R]
    (x : ι → R) (u v : ι → ℕ) :
    monomialPoint x (fun j => u j + v j) = monomialPoint x u * monomialPoint x v := by
  simp only [monomialPoint, pow_add]
  exact Finset.prod_mul_distrib

private theorem monomialPoint_update {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    (x : ι → R) (u : ι → ℕ) (i : ι) (h : 5 ≤ u i) :
    monomialPoint x u = monomialPoint x (Function.update u i (u i - 5)) * (x i)^5 := by
  have hfun : (fun j => x j ^ Function.update u i (u i - 5) j) =
      Function.update (fun j => x j ^ u j) i (x i ^ (u i - 5)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  unfold monomialPoint
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ u j) (Finset.mem_univ i)]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h, Finset.sdiff_singleton_eq_erase]

private theorem exponentWeight_replacement_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℕ) (i : ι) (h : 5 ≤ u i) (hv : exponentWeight v ≤ 3) :
    exponentWeight (fun j => Function.update u i (u i - 5) j + v j) < exponentWeight u := by
  unfold exponentWeight at *
  rw [Finset.sum_add_distrib, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ u (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

/-- A monic fifth-power system with cubic tails has a common finite monomial
spanning family at every solution. The coefficients are formed over the given
ring and can therefore be specialized at any real value of a parameter. -/
theorem exists_monomial_reduction {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (tail : ι → α → ι → ℕ) (c : ι → α → ℤ[X])
    (hdegree : ∀ i a, exponentWeight (tail i a) ≤ 3)
    (B : ℕ) (hB : 1 ≤ B) (hc : ∀ i, (∑ a, integerLength (c i a)) ≤ B) (u : ι → ℕ) :
    ∃ b : BasisExponents ι → ℤ[X],
      (∀ v, integerLength (b v) ≤ B ^ exponentWeight u) ∧
      ∀ (R' : Type*) [CommSemiring R'] (f : ℤ[X] →+* R') (x : ι → R'),
        (∀ i, (x i)^5 = ∑ a, f (c i a) * monomialPoint x (tail i a)) →
        monomialPoint x u = ∑ v, f (b v) * monomialPoint x (basisExponent v) := by
  classical
  refine (measure exponentWeight).wf.induction
    (C := fun u => ∃ b : BasisExponents ι → ℤ[X],
      (∀ v, integerLength (b v) ≤ B ^ exponentWeight u) ∧
      ∀ (R' : Type _) [CommSemiring R'] (f : ℤ[X] →+* R') (x : ι → R'),
        (∀ i, (x i)^5 = ∑ a, f (c i a) * monomialPoint x (tail i a)) →
        monomialPoint x u = ∑ v, f (b v) * monomialPoint x (basisExponent v)) u ?_
  intro u ih
  by_cases hu : ∀ i, u i < 5
  · let v : BasisExponents ι := fun i => ⟨u i, hu i⟩
    refine ⟨fun w => if w = v then 1 else 0, ?_, ?_⟩
    · intro w
      change integerLength (if w = v then 1 else 0) ≤ _
      split_ifs
      · simpa only [integerLength_one] using one_le_pow₀ hB
      · simp
    intro R' _ f x _
    simp
    rfl
  · push Not at hu
    obtain ⟨i,hi⟩ := hu
    let w : α → ι → ℕ := fun a j => Function.update u i (u i - 5) j + tail i a j
    have hw (a : α) : exponentWeight (w a) < exponentWeight u :=
      exponentWeight_replacement_lt u (tail i a) i hi (hdegree i a)
    choose b hb_length hb using fun a =>
      ih (w a) (show (measure exponentWeight).rel (w a) u from hw a)
    refine ⟨fun v => ∑ a, c i a * b a v, ?_, ?_⟩
    · intro v
      have hpos : 0 < exponentWeight u := by
        unfold exponentWeight
        have hle := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      calc
        _ ≤ ∑ a, integerLength (c i a * b a v) := integerLength_sum _ _
        _ ≤ ∑ a, integerLength (c i a) * B^(exponentWeight u - 1) := by
          apply Finset.sum_le_sum
          intro a _
          exact (integerLength_mul _ _).trans (Nat.mul_le_mul_left _
            ((hb_length a v).trans (Nat.pow_le_pow_right (by omega) (by have := hw a; omega))))
        _ = (∑ a, integerLength (c i a)) * B^(exponentWeight u - 1) := (Finset.sum_mul ..).symm
        _ ≤ B * B^(exponentWeight u - 1) := Nat.mul_le_mul_right _ (hc i)
        _ = B ^ exponentWeight u := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    intro R' _ f x he
    rw [monomialPoint_update x u i hi, he i, Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext a
      rw [mul_left_comm, ← monomialPoint_add, hb a R' f x he, Finset.mul_sum]
    simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]


end ReflexivityWalk
