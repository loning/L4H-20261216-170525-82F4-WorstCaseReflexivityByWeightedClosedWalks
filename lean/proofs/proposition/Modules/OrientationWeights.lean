import CycleGraph

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def atLeftTurnsPositive {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (σ (next66 i)).val = 0 → turnsLeft s σ i = true

theorem admits_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (s : Signs66 n) (σ : Equiv.Perm (Fin n))
    (h : atLeftTurnsPositive s σ) : admitsWalk s (cycleGraph σ) σ := by
  intro i
  refine ⟨mem_cycleGraph σ i, mem_cycleGraph σ (next66 i),
    fun e => next_next_ne_self hn i (σ.injective e).symm, ?_⟩
  by_cases hz : (σ (next66 i)).val = 0
  · exact Or.inl (h i hz)
  · exact Or.inr hz

theorem leftTurns_add_reflex {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (σ : Equiv.Perm (Fin n)) (ha : 0 < twiceArea66 (p ∘ σ)) :
    leftTurns (realSigns p) σ + reflex66 (p ∘ σ) = n := by
  classical
  unfold leftTurns reflex66
  have h (i : Fin n) : ¬ (turnsLeft (realSigns p) σ i = true) ↔
      turn66 ((p ∘ σ) i) ((p ∘ σ) (next66 i)) ((p ∘ σ) (next66 (next66 i))) *
        twiceArea66 (p ∘ σ) < 0 := by
    have h1 := next_ne_self (by omega : 2 ≤ n) i
    have h2 := next_ne_self (by omega : 2 ≤ n) (next66 i)
    have h3 := next_next_ne_self hn i
    have hd := hp.2 _ _ _ (fun e => h1 (σ.injective e).symm)
      (fun e => h3 (σ.injective e).symm) (fun e => h2 (σ.injective e).symm)
    simp only [turnsLeft, realSigns, decide_eq_true_eq, Function.comp_apply,
      mul_neg_iff, ha, not_lt_of_gt ha, and_true, and_false, false_or]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hd, fun h => not_lt_of_gt h⟩
  simp_rw [← h]
  exact (card_filter_add_card_filter_not (s := univ) (turnsLeft (realSigns p) σ · = true)).trans
    (by simp)

theorem weight_bounds_of_positive_cycles (m w : ℕ) (hn : 3 ≤ m+1)
    (p : Fin (m + 1) → Pt66) (hp : general66 p) (k : ℕ)
    (orientation : ∀ σ : Equiv.Perm (Fin (m + 1)), simple66 (p ∘ σ) →
      (atLeftTurnsPositive (realSigns p) σ ↔ 0 < twiceArea66 (p ∘ σ)))
    (hbest : ∃ σ : Equiv.Perm (Fin (m + 1)),
      simple66 (p ∘ σ) ∧ 0 < twiceArea66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k)
    (hmin : ∀ σ : Equiv.Perm (Fin (m + 1)), simple66 (p ∘ σ) → k ≤ reflex66 (p ∘ σ)) :
    let b := radix66 (m+1) w
    b ^ (2 * (m+1-k)) ≤ weight66 b (realSigns p) ∧
      weight66 b (realSigns p) < b ^ (2 * (m+1-k) + 1) := by
  apply weight66_bounds m w (realSigns p) (m+1-k)
  · intro g σ hg hwalk
    have hs := simple_of_plane_arcs hn p hp g hg σ fun i => (hwalk i).1
    have hpos := (orientation σ hs).mp fun i h =>
      (hwalk i).2.2.2.resolve_right (fun hh => hh h)
    have hturn := leftTurns_add_reflex hn p hp σ hpos
    have hh := hmin σ hs
    omega
  · obtain ⟨σ, hs, hpos, hmin⟩ := hbest
    have hturn := leftTurns_add_reflex hn p hp σ hpos
    exact ⟨cycleGraph σ, σ, plane_cycleGraph hn p hp σ hs,
      admits_cycleGraph hn (realSigns p) σ ((orientation σ hs).mpr hpos), by omega⟩

#print axioms weight_bounds_of_positive_cycles

end ReflexivityWalk
