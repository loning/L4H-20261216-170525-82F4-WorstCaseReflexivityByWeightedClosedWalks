import Mathlib.Tactic
import Mathlib.Data.Nat.Log

namespace ReflexivityWalk

private def bits (x : ℕ) := x.log2 + 1

private theorem bits_le (x : ℕ) : bits x ≤ x + 1 :=
  Nat.add_le_add_right (Nat.log2_le_self _) _

/-- A coarse upper bound for the square of the radius in Basu–Roy, Theorem 4.
The input bound is kept separately so that both the statement and the
degree-four sum-of-squares application use the same estimate, with up to four bits per input coefficient. -/
theorem squared_radius_bound (n d s τ : ℕ) (hn : 3 ≤ n)
    (hd : d ≤ 4) (hs : s ≤ n^3) (hτbits : τ ≤ 4) :
    let k := 2 * n
    let d' := max (2*(d+1)) 6
    let D := k*d' - 2*(k-1)
    let N := d' * (d'-1)^(k-1)
    let ρ := D*(k*bits (d+1) + bits d' + 1 + 4*bits (2*D+1) + bits N) -
      2*bits (2*D+1)
    let ρ' := (2*k-2)*bits N + k*bits k + 2*bits (2*D*N+1) + 1
    let τ' := 2*N*D*(2*τ + k*bits (d+1) + bits s) + N*(ρ+ρ')
    (2*D*N*(2*N-1)+1) * 2^((2*N-1)*τ' + N^2*bits (N+1)) ≤
      2 ^ (2 ^ (80*n)) := by
  dsimp
  let U := 2^(10*n)
  let k := 2*n
  let q := max (2*(d+1)) 6
  let D := k*q - 2*(k-1)
  let N := q * (q-1)^(k-1)
  let ρ := D*(k*bits (d+1) + bits q + 1 + 4*bits (2*D+1) + bits N) -
      2*bits (2*D+1)
  let ρ' := (2*k-2)*bits N + k*bits k + 2*bits (2*D*N+1) + 1
  let τ' := 2*N*D*(2*τ + k*bits (d+1) + bits s) + N*(ρ+ρ')
  change (2*D*N*(2*N-1)+1) * 2^((2*N-1)*τ' + N^2*bits (N+1)) ≤
      2 ^ (2 ^ (80*n))
  have hU : 64 ≤ U := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (by omega : 6 ≤ 10*n)
  have hq : 1 ≤ q ∧ q ≤ 10 := by dsimp [q]; omega
  have hpow : n ≤ 2^n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  have hkp : k ≤ U := by
    have hh : 2^(n+1) ≤ U := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (by omega)
    rw [pow_succ'] at hh
    exact (Nat.mul_le_mul_left 2 hpow).trans hh
  have hD : D ≤ U := by
    have hD' : D ≤ 20*n := by dsimp [D,k]; nlinarith [hq.2, Nat.sub_le (2*n*q) (2*(2*n-1))]
    have hh : 2^(n+5) ≤ U := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (by omega)
    rw [pow_add] at hh
    norm_num at hh
    omega
  have hN : N ≤ U := by
    have hh : q * (q-1)^(k-1) ≤ 16 * 16^(k-1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hkk : k - 1 + 1 = k := by dsimp [k]; omega
    rw [← pow_succ', hkk, show (16:ℕ) = 2^4 from rfl, ← pow_mul] at hh
    exact hh.trans (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (by dsimp [k]; omega))
  have hnU : n ≤ U := by dsimp [k] at hkp; omega
  have hbs : bits s ≤ U^3 + 1 :=
    (bits_le s).trans (Nat.add_le_add_right (hs.trans (Nat.pow_le_pow_left hnU _)) _)
  have hbd : bits (d+1) ≤ 6 := (bits_le _).trans (by omega)
  have hbq : bits q ≤ 11 := (bits_le _).trans (by omega)
  have hbn : bits N ≤ U+1 := (bits_le _).trans (by omega)
  have hbn' : bits (N+1) ≤ U+2 := (bits_le _).trans (by omega)
  have hbD : bits (2*D+1) ≤ 2*U+2 := (bits_le _).trans (by omega)
  have hbDN : bits (2*D*N+1) ≤ 2*U^2+2 := by
    apply (bits_le _).trans
    have h := Nat.mul_le_mul hD hN
    nlinarith
  have hpoly {a b : ℕ} (ha : a ≤ U) (hb : b ≤ U) : a*b ≤ U^2 := by
    simpa [pow_two] using Nat.mul_le_mul ha hb
  have hρ : ρ ≤ U * (15*U+22) := by
    apply (Nat.sub_le _ _).trans
    apply Nat.mul_le_mul hD
    have h := Nat.mul_le_mul hkp hbd
    nlinarith
  have hρ' : ρ' ≤ 7*U^2 + 3*U + 5 := by
    have h₁ := Nat.mul_le_mul (show 2*k-2 ≤ 2*U by omega) hbn
    have h₂ := Nat.mul_le_mul hkp ((bits_le k).trans (by omega : k+1 ≤ U+1))
    dsimp [ρ']
    nlinarith
  have hsum : ρ+ρ' ≤ U^3 := by
    nlinarith only [hρ, hρ', show 64 ≤ U from hU,
      Nat.mul_le_mul_left (U^2) hU, Nat.mul_le_mul_left U hU]
  have hτ : τ' ≤ U^6 := by
    have h₁ : 2*τ+k*bits (d+1)+bits s ≤ 2*U^3 := by
      have h := Nat.mul_le_mul hkp hbd
      nlinarith only [h, hbs, hτbits, Nat.mul_le_mul_left (U^2) hU,
        Nat.mul_le_mul_left U hU, hU]
    have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hpoly hN hD)) h₁
    have h₃ := Nat.mul_le_mul hN hsum
    dsimp [τ']
    nlinarith only [h₂, h₃, Nat.mul_le_mul_left (U^5) hU,
      Nat.mul_le_mul_left (U^4) hU]
  have hE : (2*N-1)*τ' + N^2*bits (N+1) ≤ 3*U^7 := by
    have h₁ := Nat.mul_le_mul (show 2*N-1 ≤ 2*U by omega) hτ
    have h₂ := Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hbn'
    nlinarith only [h₁,h₂, Nat.mul_le_mul_left (U^6) hU,
      Nat.mul_le_mul_left (U^5) hU, Nat.mul_le_mul_left (U^4) hU,
      Nat.mul_le_mul_left (U^3) hU, Nat.mul_le_mul_left (U^2) hU]
  let M := 2*D*N*(2*N-1)+1
  have hM : M ≤ U^4 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hpoly hD hN))
      (show 2*N-1 ≤ 2*U by omega)
    dsimp [M]
    nlinarith only [h, Nat.mul_le_mul_left (U^3) hU, hU,
      Nat.mul_le_mul_left U hU, Nat.mul_le_mul_left (U^2) hU]
  change M * _ ≤ _
  have hbig : U^4 + 3*U^7 ≤ 2^(80*n) := by
    have hu8 : U^8 = 2^(80*n) := by dsimp [U]; rw [← pow_mul]; congr 1; omega
    rw [← hu8]
    nlinarith only [Nat.mul_le_mul_left (U^7) hU, Nat.mul_le_mul_left (U^6) hU,
      Nat.mul_le_mul_left (U^5) hU, Nat.mul_le_mul_left (U^4) hU]
  calc
    _ ≤ 2^(U^4) * 2^(3*U^7) := Nat.mul_le_mul
      (hM.trans (Nat.lt_two_pow_self (n := U^4)).le)
      (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hE)
    _ = 2^(U^4 + 3*U^7) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hbig

#print axioms squared_radius_bound

end ReflexivityWalk
