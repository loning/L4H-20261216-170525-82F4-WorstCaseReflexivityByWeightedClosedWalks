import AreaPolarity

open scoped Topology
open Filter Finset

namespace ReflexivityWalk

theorem leftmost_area_distinct {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (hs : simple66 p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    twiceArea66 p ≠ 0 ∧
      (0 < twiceArea66 p ↔ 0 < turn66 (p (before v)) (p v) (p (next66 v))) := by
  classical
  have hn : 3 ≤ m+1 := by omega
  have hvn : next66 v ≠ v := next_ne_self (by omega) v
  have hvb : before v ≠ v := fun h => hvn (by
    have hh := next_before v
    rwa [h] at hh)
  have hA := hleft (before v) hvb
  have hB := hleft (next66 v) hvn
  have base : unaffectedBelow p v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hnxt : next66 i ≠ v := fun h =>
      hh.1.2 ((before_next i).symm.trans (congrArg before h))
    exact hh.2.1.elim (fun h => (hleft i hh.1.1).not_gt h.1)
      (fun h => (hleft (next66 i) hnxt).not_gt h.1)
  have ev := unaffected_half_stable (by omega) p hp hx v v (Or.inl rfl)
  have avoids : ∀ᶠ x in 𝓝 (p v).1, ∀ j, j ≠ v → x < (p j).1 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = v
    · exact Eventually.of_forall fun _ h => (h hj).elim
    · exact (eventually_lt_nhds (hleft j hj)).mono fun _ h _ => h
  have ev' : ∀ᶠ x in 𝓝[>] (p v).1,
      (p v).1 < x ∧ (∀ j, j ≠ v → x < (p j).1) ∧
      ((halfBelow p v x).erase v).erase (before v) = ∅ := by
    filter_upwards [self_mem_nhdsWithin, avoids.filter_mono nhdsWithin_le_nhds,
      ev.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3
    exact ⟨h1,h2,h3.trans base⟩
  obtain ⟨x,hxv,hothers,hbase⟩ := ev'.exists
  have hreg (j : Fin (m+1)) : (p j).1 ≠ x := by
    by_cases h : j = v
    · rw [h]; exact hxv.ne
    · exact (hothers j h).ne'
  have hsout : crossesLine p v x := Or.inl ⟨hxv,hothers _ hvn⟩
  have hsin : crossesLine p (before v) x := Or.inr ⟨by rwa [next_before],hothers _ hvb⟩
  have hout : v ∉ halfBelow p v x := by simp [halfBelow]
  have hp_in :
      before v ∈ halfBelow p v x ↔ edgeAt p (before v) x < edgeAt p v x := by
    rw [halfBelow_regular p v x hreg]
    exact (mem_filter.trans (by simpa only [mem_univ,true_and] using
      (and_iff_right hsin : (crossesLine p (before v) x ∧ edgeAt p (before v) x <
        edgeAt p v x) ↔ _)))
  have hpar : sideParity p 0 = edgeParity p v x := by
    rw [← sideParity_constant hm p hp hx hs v, sideParity_at_cut hn p hp hx hs v x hsout]
    simp only [ite_eq_left hB,add_zero,edgeParity,Nat.mod_mod]
  have rank : edgeParity p v x = 0 ↔ ¬ edgeAt p (before v) x < edgeAt p v x := by
    unfold edgeParity
    rw [erase_eq_of_notMem hout] at hbase
    by_cases h : before v ∈ halfBelow p v x
    · have hcard := card_erase_of_mem h
      rw [hbase,card_empty] at hcard
      have hpos := card_pos.mpr ⟨before v,h⟩
      have h1 : (halfBelow p v x).card = 1 := by omega
      rw [h1]
      exact iff_of_false (by decide) (not_not.mpr (hp_in.mp h))
    · rw [erase_eq_of_notMem h, ← card_eq_zero] at hbase
      rw [hbase]
      exact iff_of_true (by decide) (fun ht => h (hp_in.mpr ht))
  have ho := incident_order_right p v hA.ne' hxv
  have hsl := slope_delta_ne hn p hp hx v
  have hturn : ¬ edgeAt p (before v) x < edgeAt p v x ↔
      0 < turn66 (p (before v)) (p v) (p (next66 v)) := by
    rw [ho]
    have he : turn66 (p (before v)) (p v) (p (next66 v)) =
        -turn66 (p v) (p (before v)) (p (next66 v)) := by unfold turn66; ring
    rw [he,neg_pos,turn_slope _ _ _ hA hB]
    have hd : 0 < ((p (before v)).1-(p v).1)*((p (next66 v)).1-(p v).1) :=
      mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)
    rw [mul_neg_iff,sub_neg,sub_pos]
    constructor
    · intro hn
      exact Or.inl ⟨hd, lt_of_le_of_ne (le_of_not_gt hn) hsl.symm⟩
    · rintro (h | h)
      · exact h.2.not_gt
      · exact (hd.not_gt h.1).elim
  have h := area_sign_parity hm p hp hx hs
  exact ⟨h.1,h.2.trans (by rw [hpar]; exact rank.trans hturn)⟩

#print axioms leftmost_area_distinct

end ReflexivityWalk
