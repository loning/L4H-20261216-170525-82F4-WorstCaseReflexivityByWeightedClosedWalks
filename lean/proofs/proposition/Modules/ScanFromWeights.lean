import OrientationWeights
import GridMargins

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem scan_eq_of_weight_brackets (n w k : ℕ) (score : (Fin n → Grid66 w) → ℕ)
    (hmax : ∀ q, valid66 q = true → score q ≤ k)
    (hattain : ∃ q, valid66 q = true ∧ score q = k)
    (hscore : ∀ q, valid66 q = true → score q ≤ n)
    (hweights : ∀ q, valid66 q = true →
      let b := radix66 n w
      b^(2*(n-score q)) ≤ weight66 b (signs66 q) ∧
      weight66 b (signs66 q) ≤ b^(2*(n-score q)+1)) :
    scan66 n w = k := by
  classical
  let b := radix66 n w
  have hb : 0 < b := by unfold b radix66; omega
  have hcards : Fintype.card (Fin n → Grid66 w) < b := radix_gt_placement_count n w
  let quotient (q : Fin n → Grid66 w) :=
    if valid66 q = true then b^(2*n+1) / weight66 b (signs66 q) else 0
  change Nat.log (b^2) (∑ q, quotient q) = k
  have mulExp (s : ℕ) (hs : s ≤ n) (a c : ℕ) :
      b^(2*s+a) * b^(2*(n-s)+c) = b ^ (2*n+a+c) := by
    rw [← pow_add]
    congr 1
    omega
  have brackets (q : Fin n → Grid66 w) (hq : valid66 q = true) :
      b^(2*score q) ≤ quotient q ∧ quotient q ≤ b^(2*score q+1) := by
    have hs := hscore q hq
    obtain ⟨hl,hu⟩ := hweights q hq
    change b^(2*(n-score q)) ≤ weight66 b (signs66 q) at hl
    change weight66 b (signs66 q) ≤ b^(2*(n-score q)+1) at hu
    have hwp := (pow_pos hb _).trans_le hl
    unfold quotient
    rw [ite_eq_left hq]
    constructor
    · apply (Nat.le_div_iff_mul_le hwp).mpr
      calc
        _ ≤ b^(2*score q) * b^(2*(n-score q)+1) := Nat.mul_le_mul_left _ hu
        _ = _ := by simpa using mulExp (score q) hs 0 1
    · apply Nat.div_le_of_le_mul
      calc
        b^(2*n+1) = b^(2*score q+1) * b^(2*(n-score q)) := by
          simpa using (mulExp (score q) hs 1 0).symm
        _ ≤ _ := (Nat.mul_le_mul_left _ hl).trans (by rw [mul_comm])
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← pow_mul]
    obtain ⟨q,hq,he⟩ := hattain
    have h := (brackets q hq).1
    rw [he] at h
    exact h.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q))
  · rw [← pow_mul]
    have upper (q : Fin n → Grid66 w) : quotient q ≤ b^(2*k+1) := by
      by_cases hq : valid66 q = true
      · exact (brackets q hq).2.trans (Nat.pow_le_pow_right hb (by have := hmax q hq; omega))
      · simp [quotient, hq]
    calc
      _ ≤ ∑ _q : Fin n → Grid66 w, b^(2*k+1) := Finset.sum_le_sum fun q _ => upper q
      _ = Fintype.card (Fin n → Grid66 w) * b^(2*k+1) := by simp
      _ < b * b^(2*k+1) := Nat.mul_lt_mul_of_pos_right hcards (pow_pos hb _)
      _ = b^(2*(k+1)) := by
        rw [← pow_succ']
        congr 1

#print axioms scan_eq_of_weight_brackets

end ReflexivityWalk
