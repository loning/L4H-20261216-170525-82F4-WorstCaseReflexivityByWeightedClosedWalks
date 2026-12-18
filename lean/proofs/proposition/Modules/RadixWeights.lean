import WeightBounds

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem radix_gt_term_count (n w : ℕ) :
    Fintype.card (Finset (Arc66 n)) * Fintype.card (Equiv.Perm (Fin n)) < radix66 n w := by
  rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.factorial_le_pow n))
    (by unfold radix66; omega)

theorem radix_gt_placement_count (n w : ℕ) :
    Fintype.card (Fin n → Grid66 w) < radix66 n w := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two, ← pow_mul]
  unfold radix66
  omega

theorem weight66_bounds (m w : ℕ) (s : Signs66 (m + 1)) (r : ℕ)
    (hupper : ∀ g σ, plane66 s g = true → admitsWalk s g σ → leftTurns s σ ≤ r)
    (hattain : ∃ g σ, plane66 s g = true ∧ admitsWalk s g σ ∧ leftTurns s σ = r) :
    let b := radix66 (m + 1) w
    b ^ (2 * r) ≤ weight66 b s ∧ weight66 b s < b ^ (2 * r + 1) := by
  classical
  dsimp
  let b := radix66 (m + 1) w
  change b ^ (2 * r) ≤ weight66 b s ∧ weight66 b s < b ^ (2 * r + 1)
  have hcount := radix_gt_term_count (m + 1) w
  change _ < b at hcount
  have hb : 1 ≤ b := by omega
  rw [weight66_eq_sum, ← Fintype.sum_prod_type
    (fun x : Finset (Arc66 (m + 1)) × Equiv.Perm (Fin (m + 1)) => walkTerm b s x.1 x.2)]
  constructor
  · obtain ⟨g,σ,hg,hσ,hr⟩ := hattain
    have hw : walkTerm b s g σ = b ^ (2*r) := by simp [walkTerm, hg, hσ, hr]
    rw [← hw]
    exact Finset.single_le_sum (f := fun x : Finset (Arc66 (m+1)) × Equiv.Perm (Fin (m+1)) =>
      walkTerm b s x.1 x.2) (fun _ _ => Nat.zero_le _) (mem_univ (g,σ))
  · have hmax (g σ) : walkTerm b s g σ ≤ b ^ (2*r) := by
      unfold walkTerm
      split_ifs with h
      · exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (hupper g σ h.1 h.2))
      · exact Nat.zero_le _
    calc
      _ ≤ ∑ _ : Finset (Arc66 (m + 1)) × Equiv.Perm (Fin (m + 1)), b ^ (2*r) :=
        Finset.sum_le_sum fun x _ => hmax x.1 x.2
      _ = (Fintype.card (Finset (Arc66 (m + 1))) * Fintype.card (Equiv.Perm (Fin (m + 1)))) *
          b ^ (2*r) := by simp [Fintype.card_prod]
      _ < b ^ (2 * r + 1) := by
        rw [pow_succ, mul_comm (b ^ (2 * r))]
        exact Nat.mul_lt_mul_of_pos_right hcount (pow_pos (by omega) _)

#print axioms weight66_bounds

end ReflexivityWalk
