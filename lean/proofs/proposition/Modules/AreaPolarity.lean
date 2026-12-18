import SlabOrientation

open scoped BigOperators
open Finset

namespace ReflexivityWalk

theorem area_direction_positive {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p) :
    0 < areaDirection p * twiceArea66 p := by
  classical
  let xs := (univ : Finset (Fin (m+1))).image fun j => (p j).1
  have hc : xs.card = m+1 := by simp [xs,card_image_of_injective _ hxy]
  let X : Fin (m+1) → ℝ := xs.orderEmbOfFin hc
  have hX : StrictMono X := (xs.orderEmbOfFin hc).strictMono
  have covers (i : Fin (m+1)) : ∃ j, X j = (p i).1 := by
    have h : (p i).1 ∈ xs := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    change (p i).1 ∈ Set.range (xs.orderEmbOfFin hc)
    rwa [range_orderEmbOfFin]
  have hne (i : Fin (m+1)) : (p i).1 ≠ (p (next66 i)).1 :=
    hxy.ne (next_ne_self (by omega) i).symm
  rw [area_sum_slabs p X hX covers hne, Finset.mul_sum]
  have nonneg (j : Fin m) := (slab_sign hm p hp hxy hs X hX covers j).1
  obtain ⟨k,hk⟩ := covers (0 : Fin (m+1))
  obtain ⟨l,hl⟩ := covers (next66 (0 : Fin (m+1)))
  have hex : ∃ j : Fin m, crossesLine p 0 ((X j.castSucc + X j.succ)/2) := by
    have hkne : k ≠ l := fun h => hne 0 (hk.symm.trans (h ▸ hl))
    rcases lt_or_gt_of_ne hkne with h | h
    · have hklt : k.val < m := by have := l.isLt; omega
      let j : Fin m := ⟨k.val,hklt⟩
      have hcast : j.castSucc = k := Fin.ext rfl
      have hsucc : j.succ ≤ l := by change k.val+1 ≤ l.val; exact h
      have ht := hX j.castSucc_lt_succ
      refine ⟨j, Or.inl ⟨?_,?_⟩⟩
      · rw [← hk, ← hcast]
        linarith
      · rw [← hl]
        linarith [hX.monotone hsucc]
    · have hllt : l.val < m := by have := k.isLt; omega
      let j : Fin m := ⟨l.val,hllt⟩
      have hcast : j.castSucc = l := Fin.ext rfl
      have hsucc : j.succ ≤ k := by change l.val+1 ≤ k.val; exact h
      have ht := hX j.castSucc_lt_succ
      refine ⟨j, Or.inr ⟨?_,?_⟩⟩
      · rw [← hl, ← hcast]
        linarith
      · rw [← hk]
        linarith [hX.monotone hsucc]
  obtain ⟨j,hj⟩ := hex
  have hpos := (slab_sign hm p hp hxy hs X hX covers j).2
    ⟨0,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact hpos.trans_le (single_le_sum (fun i _ => nonneg i) (mem_univ _))

theorem area_sign_parity {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p) :
    twiceArea66 p ≠ 0 ∧ (0 < twiceArea66 p ↔ sideParity p 0 = 0) := by
  have h := area_direction_positive hm p hp hxy hs
  unfold areaDirection at h
  by_cases hp : sideParity p 0 = 0
  · rw [ite_eq_left hp,one_mul] at h
    exact ⟨h.ne',iff_of_true h hp⟩
  · rw [ite_eq_right hp,neg_one_mul] at h
    exact ⟨(neg_pos.mp h).ne,iff_of_false (neg_pos.mp h).not_gt hp⟩

#print axioms area_sign_parity

end ReflexivityWalk
