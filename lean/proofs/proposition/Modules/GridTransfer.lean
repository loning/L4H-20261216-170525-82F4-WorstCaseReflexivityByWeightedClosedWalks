import OrderTypeMinima
import RadiusArithmetic

namespace ReflexivityWalk

theorem scan_achieves_grid_max (m w : ℕ) (hn : 3 ≤ m+1) (k : ℕ)
    (hex : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∃ σ : Equiv.Perm (Fin (m+1)), simple66 ((gridInReal ∘ q) ∘ σ))
    (orientation : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∀ σ : Equiv.Perm (Fin (m+1)), simple66 ((gridInReal ∘ q) ∘ σ) →
        twiceArea66 ((gridInReal ∘ q) ∘ σ) ≠ 0 ∧
          (atLeftTurnsPositive (realSigns (gridInReal ∘ q)) σ ↔
            0 < twiceArea66 ((gridInReal ∘ q) ∘ σ)))
    (hasMax : ∀ q : Fin (m+1) → Grid66 w, valid66 q = true →
      ∀ l, isMinimum (gridInReal ∘ q) l → l ≤ k)
    (attains : ∃ q : Fin (m+1) → Grid66 w, valid66 q = true ∧
      isMinimum (gridInReal ∘ q) k) :
    scan66 (m+1) w = k := by
  classical
  let score (q : Fin (m+1) → Grid66 w) : ℕ :=
    if hq : valid66 q = true then Classical.choose (minimum_exists _ (hex q hq)) else 0
  have hm (q : Fin (m+1) → Grid66 w) (hq : valid66 q = true) :
      isMinimum (gridInReal ∘ q) (score q) := by
    simpa only [score, dite_eq_left hq] using Classical.choose_spec (minimum_exists _ (hex q hq))
  apply scan_eq_of_weight_brackets (m+1) w k score
  · exact fun q hq => hasMax q hq _ (hm q hq)
  · obtain ⟨q,hq,hk⟩ := attains
    exact ⟨q,hq,minimum_unique (hm q hq) hk⟩
  · exact fun q hq => minimum_le (hm q hq)
  · intro q hq
    have ho := orientation q hq
    have hpos := exists_positive_minimizer _ _ (fun σ hs => (ho σ hs).1) (hm q hq).1
    have hw := weight_bounds_of_positive_cycles m w hn (gridInReal ∘ q)
      (grid_general hn q hq) (score q) (fun σ hs => (ho σ hs).2) hpos (hm q hq).2
    rw [gridInReal_signs] at hw
    exact ⟨hw.1,hw.2.le⟩

theorem bounds_of_grid_max {n w k : ℕ}
    (represent : ∀ p : Fin n → Pt66, general66 p → ∃ q : Fin n → Grid66 w,
      valid66 q = true ∧ ∀ l, isMinimum (gridInReal ∘ q) l → isMinimum p l)
    (hasMax : ∀ q : Fin n → Grid66 w, valid66 q = true →
      ∃ l ≤ k, isMinimum (gridInReal ∘ q) l)
    (attains : ∃ q : Fin n → Grid66 w, valid66 q = true ∧
      general66 (gridInReal ∘ q) ∧ isMinimum (gridInReal ∘ q) k) :
    upper66 n k ∧ lower66 n k := by
  constructor
  · intro p hp
    obtain ⟨q,hq,transfer⟩ := represent p hp
    obtain ⟨l,hle,hm⟩ := hasMax q hq
    obtain ⟨σ,hs,hr⟩ := (transfer l hm).1
    exact ⟨σ,hs,hr ▸ hle⟩
  · obtain ⟨q,_,hg,hm⟩ := attains
    obtain ⟨σ,hs,_⟩ := hm.1
    exact ⟨gridInReal ∘ q,hg,σ,hs,hm.2⟩

#print axioms scan_achieves_grid_max
#print axioms bounds_of_grid_max

end ReflexivityWalk
