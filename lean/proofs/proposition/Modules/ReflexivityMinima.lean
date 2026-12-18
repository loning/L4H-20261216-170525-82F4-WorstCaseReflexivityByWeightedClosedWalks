import ScanFromWeights
import CycleReversal

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def isMinimum {n : ℕ} (p : Fin n → Pt66) (k : ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k) ∧
  (∀ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) → k ≤ reflex66 (p ∘ σ))

theorem reflex_le {n : ℕ} (q : Fin n → Pt66) : reflex66 q ≤ n := by
  classical
  unfold reflex66
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem minimum_exists {n : ℕ} (p : Fin n → Pt66)
    (hex : ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ)) : ∃ k, isMinimum p k := by
  classical
  let f (k : ℕ) := ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k
  have h : ∃ k, f k := by
    obtain ⟨σ,hs⟩ := hex
    exact ⟨reflex66 (p ∘ σ),σ,hs,rfl⟩
  refine ⟨Nat.find h, Nat.find_spec h, fun σ hs => ?_⟩
  exact Nat.find_min' h ⟨σ,hs,rfl⟩

theorem minimum_unique {n k l : ℕ} {p : Fin n → Pt66}
    (hk : isMinimum p k) (hl : isMinimum p l) : k = l := by
  obtain ⟨σ,hσ,hk'⟩ := hk.1
  obtain ⟨τ,hτ,hl'⟩ := hl.1
  exact le_antisymm (hl' ▸ hk.2 τ hτ) (hk' ▸ hl.2 σ hσ)

theorem minimum_le {n k : ℕ} {p : Fin n → Pt66} (hk : isMinimum p k) : k ≤ n := by
  obtain ⟨σ,_,h⟩ := hk.1
  rw [← h]
  exact reflex_le _

theorem minimum_reindex {n k : ℕ} (p : Fin n → Pt66) (ρ : Equiv.Perm (Fin n)) :
    isMinimum (p ∘ ρ) k ↔ isMinimum p k := by
  constructor
  · rintro ⟨⟨σ,hs,hk⟩,hmin⟩
    refine ⟨⟨σ.trans ρ,hs,hk⟩, fun τ ht => ?_⟩
    let ν := τ.trans ρ.symm
    have he : (p ∘ ρ) ∘ ν = p ∘ τ := by funext i; simp [ν]
    have h := hmin ν (he.symm ▸ ht)
    rwa [he] at h
  · rintro ⟨⟨σ,hs,hk⟩,hmin⟩
    let ν := σ.trans ρ.symm
    have he : (p ∘ ρ) ∘ ν = p ∘ σ := by funext i; simp [ν]
    refine ⟨⟨ν,he.symm ▸ hs,he.symm ▸ hk⟩, fun τ ht => ?_⟩
    exact hmin (τ.trans ρ) ht

theorem grid_general {n w : ℕ} (hn : 3 ≤ n) (q : Fin n → Grid66 w)
    (hq : valid66 q = true) : general66 (gridInReal ∘ q) := by
  have h := (decide_eq_true_eq.mp hq).2
  have hturn (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      turn66 ((gridInReal ∘ q) i) ((gridInReal ∘ q) j) ((gridInReal ∘ q) k) ≠ 0 := by
    change turn66 (gridInReal (q i)) (gridInReal (q j)) (gridInReal (q k)) ≠ 0
    rw [grid_turn]
    exact_mod_cast h i j k hij hik hjk
  refine ⟨?_, hturn⟩
  intro i j he
  by_contra hnij
  have hncard : Finset.card ({i,j} : Finset (Fin n)) = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hnij), Finset.card_singleton]
  have hnonempty : (Finset.univ \ ({i,j} : Finset (Fin n))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
    intro hsubset
    have hcard := Finset.card_le_card hsubset
    simp only [Finset.card_univ, Fintype.card_fin, hncard] at hcard
    omega
  obtain ⟨k,hk⟩ := hnonempty
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  exact hturn i j k hnij (Ne.symm hk'.1) (Ne.symm hk'.2) (by rw [he]; simp [turn66])

#print axioms minimum_exists
#print axioms minimum_reindex
#print axioms grid_general

end ReflexivityWalk
