import StationaryTail

namespace ReflexivityWalk

open scoped BigOperators Polynomial
open MvPolynomial Finset

private theorem cubic_card {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Fintype.card (CubicExponents ι) ≤ 4 ^ Fintype.card ι := by
  calc
    _ ≤ Fintype.card (ι → Fin 4) := Fintype.card_subtype_le _
    _ = _ := by simp

private theorem natAbs_sum {J : Type*} (s : Finset J) (f : J → ℤ) :
    (∑ j ∈ s, f j).natAbs ≤ ∑ j ∈ s, (f j).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem square_coeff_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℤ) (hc : ∀ u, (p.coeff u).natAbs ≤ 9)
    (m : ι →₀ ℕ) (hm : exponentWeight m ≤ 4) :
    ((p^2).coeff m).natAbs ≤ 81 * 5 ^ Fintype.card ι := by
  classical
  let s := Finset.antidiagonal m
  have hmem (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (hx : x ∈ s) : x.1 + x.2 = m :=
    Finset.mem_antidiagonal.mp hx
  have hbound {x : (ι →₀ ℕ) × (ι →₀ ℕ)} (hx : x ∈ s) (i : ι) : x.1 i < 5 := by
    have h := congrArg (fun b : ι →₀ ℕ => b i) (hmem x hx)
    rw [Finsupp.add_apply] at h
    have hle := Finset.single_le_sum (f := fun j => m j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change m i ≤ exponentWeight m at hle
    omega
  have hcard : s.card ≤ 5 ^ Fintype.card ι := by
    let enc (x : s) : ι → Fin 5 := fun i => ⟨x.val.1 i,hbound x.property i⟩
    have hinj : Function.Injective enc := by
      intro x y hxy
      have hf : x.val.1 = y.val.1 := by
        ext i
        exact congrArg (fun f : ι → Fin 5 => (f i).val) hxy
      apply Subtype.ext
      apply Prod.ext hf
      have h := (hmem x.val x.property).trans (hmem y.val y.property).symm
      rw [hf] at h
      exact add_left_cancel h
    simpa using Fintype.card_le_of_injective enc hinj
  rw [pow_two, coeff_mul]
  calc
    _ ≤ ∑ x ∈ s, (p.coeff x.1 * p.coeff x.2).natAbs := natAbs_sum _ _
    _ ≤ ∑ _ ∈ s, 81 := by
      apply Finset.sum_le_sum
      intro x _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hc x.1) (hc x.2)
    _ = 81 * s.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

theorem stationary_tail_bounded {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → MvPolynomial ι ℤ) (A : Finset α) (hc : ∀ a u, (p a |>.coeff u).natAbs ≤ 9)
    (i : ι) :
    (∑ v : CubicExponents ι, integerLength
      (scaledTailCoefficient (pderiv i (∑ a ∈ A, p a ^ 2)) v)) ≤
      324 * Fintype.card α * 20 ^ Fintype.card ι := by
  classical
  have hpoint (v : CubicExponents ι) :
      integerLength (scaledTailCoefficient (pderiv i (∑ a ∈ A, p a ^ 2)) v) ≤
        324 * Fintype.card α * 5 ^ Fintype.card ι := by
    let m := asFinsupp (cubicExponent v)
    let e := m + Finsupp.single i 1
    have hv : exponentWeight (⇑m) ≤ 3 := v.2
    have hm : m i + 1 ≤ 4 := by
      have hle := Finset.single_le_sum (f := fun j => m j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change m i ≤ exponentWeight (⇑m) at hle
      omega
    have he : exponentWeight (⇑e) ≤ 4 := by
      have heq : exponentWeight (⇑e) = exponentWeight (⇑m) + 1 := by
        unfold exponentWeight e
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
        simp
      omega
    rw [scaledTailCoefficient, Polynomial.C_mul_X_pow_eq_monomial,
      integerLength_monomial, Int.natAbs_neg, coeff_pderiv, Int.natAbs_mul]
    change ((∑ a ∈ A, p a ^ 2).coeff e).natAbs * ((m i : ℤ) + 1).natAbs ≤ _
    have hn : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
    rw [hn, coeff_sum]
    have h₁ := (natAbs_sum A (fun a => (p a ^ 2).coeff e)).trans
      (Finset.sum_le_sum (fun a _ => square_coeff_bound (p a) (hc a) e he))
    have h₂ : (∑ _ ∈ A, 81 * 5^Fintype.card ι) ≤ Fintype.card α * (81 * 5^Fintype.card ι) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ A)
    exact (Nat.mul_le_mul (h₁.trans h₂) hm).trans (by ring_nf; omega)
  calc
    _ ≤ ∑ _ : CubicExponents ι, 324 * Fintype.card α * 5 ^ Fintype.card ι :=
      Finset.sum_le_sum (fun v _ => hpoint v)
    _ ≤ 4 ^ Fintype.card ι * (324 * Fintype.card α * 5 ^ Fintype.card ι) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ cubic_card
    _ = _ := by rw [show (20:ℕ)=4*5 by decide, mul_pow]; ring


end ReflexivityWalk
