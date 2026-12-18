import RealGridTheorem
import Mathlib.Algebra.MvPolynomial.CommRing

namespace ReflexivityWalk

open MvPolynomial

abbrev PointVariables (n : ℕ) := Fin n × Bool
abbrev MarginIndex (n : ℕ) := Fin n × Fin n × Fin n

noncomputable def xVar {n : ℕ} (i : Fin n) : MvPolynomial (PointVariables n) ℤ := X (i,false)
noncomputable def yVar {n : ℕ} (i : Fin n) : MvPolynomial (PointVariables n) ℤ := X (i,true)

noncomputable def turnPolynomial {n : ℕ} (i j k : Fin n) : MvPolynomial (PointVariables n) ℤ :=
  (xVar j - xVar i) * (yVar k - yVar i) - (yVar j - yVar i) * (xVar k - xVar i)

def coordinates {n : ℕ} (p : Fin n → Pt66) (ij : PointVariables n) : ℝ :=
  if ij.2 then (p ij.1).2 else (p ij.1).1

def polynomialValue {n : ℕ} (p : Fin n → Pt66) :
    MvPolynomial (PointVariables n) ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) (coordinates p)

@[simp] theorem polynomialValue_turn {n : ℕ} (p : Fin n → Pt66) (i j k : Fin n) :
    polynomialValue p (turnPolynomial i j k) = turn66 (p i) (p j) (p k) := by
  simp [polynomialValue, turnPolynomial, turn66, xVar, yVar, coordinates]

noncomputable def marginPolynomial {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1)) :
    MvPolynomial (PointVariables (m+1)) ℤ :=
  if a.1 = a.2.1 then
    if a.1 = 0 ∧ a.2.2 ≠ 0 then xVar a.2.2 - xVar 0 - 1 else 0
  else if a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2 then
    if s a.1 a.2.1 a.2.2 then turnPolynomial a.1 a.2.1 a.2.2 - 1
    else -turnPolynomial a.1 a.2.1 a.2.2 - 1
  else 0

theorem marginPolynomial_degree {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1)) :
    (marginPolynomial s a).totalDegree ≤ 2 := by
  have bound {i j : PointVariables (m+1)} :
      (X i - X j : MvPolynomial (PointVariables (m+1)) ℤ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hturn {i j k : Fin (m+1)} : (turnPolynomial i j k).totalDegree ≤ 2 := by
    unfold turnPolynomial
    apply (totalDegree_sub _ _).trans
    apply max_le
    all_goals
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add bound bound
  unfold marginPolynomial
  split_ifs
  · apply (totalDegree_sub _ _).trans
    rw [totalDegree_one, max_zero]
    exact bound.trans (by decide)
  · simp
  · apply (totalDegree_sub _ _).trans
    simpa only [totalDegree_one, max_zero] using (hturn (i := a.1) (j := a.2.1) (k := a.2.2))
  · apply (totalDegree_sub _ _).trans
    simpa only [totalDegree_one, max_zero, totalDegree_neg] using
      (hturn (i := a.1) (j := a.2.1) (k := a.2.2))
  · simp

theorem marginPolynomial_values {m : ℕ} (s : Signs66 (m+1)) (p : Fin (m+1) → Pt66) :
    (∀ a, 0 ≤ polynomialValue p (marginPolynomial s a)) ↔
    (∀ j, j ≠ (0 : Fin (m+1)) → (p 0).1 + 1 ≤ (p j).1) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      if s i j k then 1 ≤ turn66 (p i) (p j) (p k) else turn66 (p i) (p j) (p k) ≤ -1) := by
  classical
  have xVal (i : Fin (m+1)) : polynomialValue p (xVar i) = (p i).1 := by
    simp [polynomialValue, xVar, coordinates]
  constructor
  · intro h
    constructor
    · intro j hj
      have hj' := h (0,0,j)
      simp [marginPolynomial, hj, map_sub, xVal] at hj'
      linarith
    · intro i j k hij hik hjk
      have h' := h (i,j,k)
      cases hsign : s i j k <;>
        simp [marginPolynomial, hij,hik,hjk, hsign] at h' ⊢ <;> linarith
  · rintro ⟨hx,ht⟩ ⟨i,j,k⟩
    unfold marginPolynomial
    dsimp
    split_ifs with h1 h2 h3 h4
    · have hp := hx k h2.2
      simp only [map_sub,map_one,xVal]
      linarith
    · simp
    · have hp := ht i j k h1 h3.1 h3.2
      simp only [h4, ite_true] at hp
      simp only [map_sub,map_one,polynomialValue_turn]
      linarith
    · have hp := ht i j k h1 h3.1 h3.2
      simp [h4] at hp
      simp only [map_sub,map_neg,map_one,polynomialValue_turn]
      linarith
    · simp

#print axioms marginPolynomial_values
#print axioms marginPolynomial_degree

end ReflexivityWalk
