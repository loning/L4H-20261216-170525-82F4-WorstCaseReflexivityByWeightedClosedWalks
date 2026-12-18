import ReflexivityMinima

namespace ReflexivityWalk

open Finset

theorem simple_under_same_signs {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → Pt66)
    (hp : general66 p) (hq : general66 q) (h : realSigns p = realSigns q)
    (σ : Equiv.Perm (Fin n)) : simple66 (p ∘ σ) ↔ simple66 (q ∘ σ) := by
  constructor
  · intro hs
    have hg := plane_cycleGraph hn p hp σ hs
    rw [h] at hg
    exact simple_of_plane_arcs hn q hq _ hg σ (mem_cycleGraph σ)
  · intro hs
    have hg := plane_cycleGraph hn q hq σ hs
    rw [← h] at hg
    exact simple_of_plane_arcs hn p hp _ hg σ (mem_cycleGraph σ)

theorem minimum_under_same_signs {n k : ℕ} (hn : 3 ≤ n) (p q : Fin n → Pt66)
    (hp : general66 p) (hq : general66 q) (h : realSigns p = realSigns q)
    (orientation : ∀ r : Fin n → Pt66, (r = p ∨ r = q) →
      ∀ σ : Equiv.Perm (Fin n), simple66 (r ∘ σ) →
        twiceArea66 (r ∘ σ) ≠ 0 ∧
          (atLeftTurnsPositive (realSigns r) σ ↔ 0 < twiceArea66 (r ∘ σ)))
    (existsSimple : ∃ σ : Equiv.Perm (Fin n), simple66 (q ∘ σ))
    (hm : isMinimum p k) :
    isMinimum q k := by
  obtain ⟨l,hl⟩ := minimum_exists q existsSimple
  have sEq := simple_under_same_signs hn p q hp hq h
  have commute (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ))
      (hpos : 0 < twiceArea66 (p ∘ σ)) :
      0 < twiceArea66 (q ∘ σ) ∧ reflex66 (p ∘ σ) = reflex66 (q ∘ σ) := by
    have hleft := (orientation p (Or.inl rfl) σ hs).2.mpr hpos
    rw [h] at hleft
    have hqpos := (orientation q (Or.inr rfl) σ ((sEq σ).1 hs)).2.mp hleft
    have h1 := leftTurns_add_reflex hn p hp σ hpos
    have h2 := leftTurns_add_reflex hn q hq σ hqpos
    rw [h] at h1
    exact ⟨hqpos,by omega⟩
  have hnonzero (r) (hr : r = p ∨ r = q) (σ : Equiv.Perm (Fin n))
      (hs : simple66 (r ∘ σ)) := (orientation r hr σ hs).1
  obtain ⟨σ,hs,hσpos,hσ⟩ := exists_positive_minimizer p k (hnonzero p (Or.inl rfl)) hm.1
  obtain ⟨τ,ht,hτpos,hτ⟩ := exists_positive_minimizer q l (hnonzero q (Or.inr rfl)) hl.1
  have hτp := (sEq τ).2 ht
  have hτpPos : 0 < twiceArea66 (p ∘ τ) := by
    apply (orientation p (Or.inl rfl) τ hτp).2.mp
    rw [h]
    exact (orientation q (Or.inr rfl) τ ht).2.mpr hτpos
  have hkl := hm.2 τ hτp
  have hlk := hl.2 σ ((sEq σ).1 hs)
  rw [(commute τ hτp hτpPos).2,hτ] at hkl
  rw [← (commute σ hs hσpos).2,hσ] at hlk
  exact (le_antisymm hkl hlk) ▸ hl

#print axioms minimum_under_same_signs

end ReflexivityWalk
