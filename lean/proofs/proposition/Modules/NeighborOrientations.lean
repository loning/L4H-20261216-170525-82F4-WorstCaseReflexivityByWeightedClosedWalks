import EdgeParity

open scoped Topology
open Filter Finset

namespace ReflexivityWalk

private theorem rank_card_decomp {α : Type*} [DecidableEq α] (s : Finset α)
    (a b : α) (hab : a ≠ b) :
    s.card = ((s.erase a).erase b).card + (if a ∈ s then 1 else 0) +
      (if b ∈ s then 1 else 0) := by
  have hb : b ∈ s.erase a ↔ b ∈ s := by simp [hab.symm]
  by_cases ha : a ∈ s
  · have hsa := card_pos.mpr ⟨a,ha⟩
    by_cases hbs : b ∈ s
    · have hem := hb.mpr hbs
      have hse := card_pos.mpr ⟨b,hem⟩
      rw [card_erase_of_mem hem, card_erase_of_mem ha, ite_eq_left ha, ite_eq_left hbs]
      rw [card_erase_of_mem ha] at hse
      omega
    · have hem := fun h => hbs (hb.mp h)
      rw [erase_eq_of_notMem hem, card_erase_of_mem ha, ite_eq_left ha, ite_eq_right hbs]
      omega
  · rw [erase_eq_of_notMem ha, ite_eq_right ha]
    by_cases hbs : b ∈ s
    · have hsb := card_pos.mpr ⟨b,hbs⟩
      rw [card_erase_of_mem hbs, ite_eq_left hbs]
      omega
    · rw [erase_eq_of_notMem hbs, ite_eq_right hbs, add_zero, add_zero]

private theorem eventually_choose_side {x : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    (∃ z < x, P z) ∧ (∃ z > x, P z) := by
  have hl : ∀ᶠ z in 𝓝[<] x, P z ∧ z < x :=
    (hp.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hr : ∀ᶠ z in 𝓝[>] x, P z ∧ x < z :=
    (hp.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨l,hl,hl'⟩ := hl.exists
  obtain ⟨r,hr,hr'⟩ := hr.exists
  exact ⟨⟨l,hl',hl⟩,⟨r,hr',hr⟩⟩

theorem oriented_parity_at_neighbors {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (v : Fin n) (x y : ℝ) (hi : crossesLine p (before v) x)
    (ho : crossesLine p v y) :
    (edgeParity p (before v) x + (if (p (before v)).1 < (p v).1 then 0 else 1)) % 2 =
      (edgeParity p v y + (if (p v).1 < (p (next66 v)).1 then 0 else 1)) % 2 := by
  classical
  let L := (p v).1
  let a := (p (before v)).1
  let b := (p (next66 v)).1
  have hv : v ≠ next66 v := (next_ne_self (by omega) v).symm
  have hv' : before v ≠ v := fun h => hv (by
    have hh := next_before v
    rw [h] at hh
    exact hh.symm)
  have ha : a ≠ L := hx.ne hv'
  have hb : b ≠ L := hx.ne hv.symm
  have evIn := unaffected_half_stable (by omega) p hp hx v (before v) (Or.inr rfl)
  have evOut := unaffected_half_stable (by omega) p hp hx v v (Or.inl rfl)
  have choose : ∃ l r : ℝ, l < L ∧ L < r ∧
      (∀ j, (p j).1 ≠ l) ∧ (∀ j, (p j).1 ≠ r) ∧
      (∀ u, u = l ∨ u = r →
        (crossesLine p (before v) u ↔ if u < L then a < L else L < a) ∧
        (crossesLine p v u ↔ if u < L then b < L else L < b) ∧
        ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v ∧
        ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v) := by
    have avoids : ∀ᶠ u in 𝓝 L, ∀ j, j ≠ v → (p j).1 ≠ u := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j = v
      · exact Eventually.of_forall fun _ h => (h hj).elim
      rcases lt_or_gt_of_ne (show (p j).1 ≠ L from hx.ne hj) with h | h
      · exact (eventually_gt_nhds h).mono (fun _ hu _ => hu.ne)
      · exact (eventually_lt_nhds h).mono (fun _ hu _ => hu.ne')
    let P (u : ℝ) := (∀ j, j ≠ v → (p j).1 ≠ u) ∧
      (crossesHalfOpen p (before v) u ↔ if u < L then a < L else L < a) ∧
      (crossesHalfOpen p v u ↔ if u < L then b < L else L < b) ∧
      ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v ∧
      ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v
    have evP : ∀ᶠ u in 𝓝 L, P u := by
      filter_upwards [avoids, half_open_incoming p v ha.symm,
        half_open_outgoing p v hb.symm, evIn, evOut] with u h1 h2 h3 h4 h5
      exact ⟨h1,h2,h3,h4,h5⟩
    obtain ⟨⟨l,hl,hPl⟩,⟨r,hr,hPr⟩⟩ := eventually_choose_side evP
    have reg (u : ℝ) (h : L ≠ u) (hP : P u) (j : Fin n) : (p j).1 ≠ u := by
      by_cases hj : j = v
      · simpa only [hj] using h
      · exact hP.1 j hj
    refine ⟨l,r,hl,hr,reg l hl.ne' hPl,reg r hr.ne hPr,?_⟩
    intro u hu
    have hregular : ∀ j, (p j).1 ≠ u := hu.elim
      (fun h => h.symm ▸ reg l hl.ne' hPl) (fun h => h.symm ▸ reg r hr.ne hPr)
    have hP : P u := hu.elim (fun h => h.symm ▸ hPl) (fun h => h.symm ▸ hPr)
    have hconvert (j : Fin n) := half_open_same_if_regular p j u (hregular j) (hregular (next66 j))
    exact ⟨(hconvert _).symm.trans hP.2.1, (hconvert _).symm.trans hP.2.2.1,
      hP.2.2.2.1,hP.2.2.2.2⟩
  obtain ⟨l,r,hl,hr,hlreg,hrreg,hc⟩ := choose
  have hleft := hc l (Or.inl rfl)
  have hright := hc r (Or.inr rfl)
  let k := (unaffectedBelow p v).card
  have incomingRank (u : ℝ) (h : ((halfBelow p (before v) u).erase v).erase (before v) =
      unaffectedBelow p v) :
      edgeParity p (before v) u = (k + (if v ∈ halfBelow p (before v) u then 1 else 0)) % 2 := by
    have he := rank_card_decomp (halfBelow p (before v) u) v (before v) hv'.symm
    rw [h] at he
    have hself : before v ∉ halfBelow p (before v) u := by simp [halfBelow]
    simp only [ite_eq_right hself,add_zero] at he
    exact congrArg (· % 2) he
  have outgoingRank (u : ℝ) (h : ((halfBelow p v u).erase v).erase (before v) =
      unaffectedBelow p v) :
      edgeParity p v u = (k + (if before v ∈ halfBelow p v u then 1 else 0)) % 2 := by
    have he := rank_card_decomp (halfBelow p v u) v (before v) hv'.symm
    rw [h] at he
    have hself : v ∉ halfBelow p v u := by simp [halfBelow]
    simp only [ite_eq_right hself,add_zero] at he
    exact congrArg (· % 2) he
  have cross_mem (i j : Fin n) (u : ℝ) (hu : ∀ t, (p t).1 ≠ u) :
      j ∈ halfBelow p i u ↔ crossesLine p j u ∧ edgeAt p j u < edgeAt p i u := by
    rw [halfBelow_regular p i u hu]
    simp [sectionBelow]
  have sameSide (u : ℝ) (hu : ∀ t, (p t).1 ≠ u)
      (hiu : crossesLine p (before v) u) (hou : crossesLine p v u)
      (hir : ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v)
      (hor : ((halfBelow p v u).erase v).erase (before v) = unaffectedBelow p v) :
      edgeParity p (before v) x ≠ edgeParity p v y := by
    rw [edgeParity_constant hn p hp hx hs _ x u hi hiu,
      edgeParity_constant hn p hp hx hs _ y u ho hou, incomingRank u hir,
      outgoingRank u hor]
    simp only [show (v ∈ halfBelow p (before v) u) ↔ edgeAt p v u < edgeAt p (before v) u by
      exact (cross_mem _ _ u hu).trans (and_iff_right hou)]
    simp only [show (before v ∈ halfBelow p v u) ↔ edgeAt p (before v) u < edgeAt p v u by
      exact (cross_mem _ _ u hu).trans (and_iff_right hiu)]
    rcases lt_or_gt_of_ne (heights_ne_of_simple p hs u hiu hou hv') with h | h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]; omega
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; omega
  have differentSide (u w : ℝ) (hu : ∀ t, (p t).1 ≠ u) (hw : ∀ t, (p t).1 ≠ w)
      (hiu : crossesLine p (before v) u) (how : crossesLine p v w)
      (hou : ¬ crossesLine p v u) (hiw : ¬ crossesLine p (before v) w)
      (hir : ((halfBelow p (before v) u).erase v).erase (before v) = unaffectedBelow p v)
      (hor : ((halfBelow p v w).erase v).erase (before v) = unaffectedBelow p v) :
      edgeParity p (before v) x = edgeParity p v y := by
    rw [edgeParity_constant hn p hp hx hs _ x u hi hiu,
      edgeParity_constant hn p hp hx hs _ y w ho how, incomingRank u hir, outgoingRank w hor]
    have h1 : v ∉ halfBelow p (before v) u := fun hm => hou ((cross_mem _ _ u hu).mp hm).1
    have h2 : before v ∉ halfBelow p v w := fun hm => hiw ((cross_mem _ _ w hw).mp hm).1
    simp only [ite_eq_right h1,ite_eq_right h2]
  have ep0 : edgeParity p (before v) x < 2 := Nat.mod_lt _ (by decide)
  have ep1 : edgeParity p v y < 2 := Nat.mod_lt _ (by decide)
  change (edgeParity p (before v) x + (if a < L then 0 else 1)) % 2 =
    (edgeParity p v y + (if L < b then 0 else 1)) % 2
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · have hn := sameSide l hlreg (by simpa [hl,ha] using hleft.1)
      (by simpa [hl,hb] using hleft.2.1) hleft.2.2.1 hleft.2.2.2
    simp only [ite_eq_left ha,ite_eq_right hb.not_gt]
    omega
  · have he := differentSide l r hlreg hrreg
      (by simpa [hl,ha] using hleft.1) (by simpa [hr.not_gt,hb] using hright.2.1)
      (by simpa [hl,hb.not_gt] using hleft.2.1)
      (by simpa [hr.not_gt,ha.not_gt] using hright.1) hleft.2.2.1 hright.2.2.2
    rw [ite_eq_left ha, ite_eq_left hb, he]
  · have he := differentSide r l hrreg hlreg
      (by simpa [hr.not_gt,ha] using hright.1) (by simpa [hl,hb] using hleft.2.1)
      (by simpa [hr.not_gt,hb.not_gt] using hright.2.1)
      (by simpa [hl,ha.not_gt] using hleft.1) hright.2.2.1 hleft.2.2.2
    rw [ite_eq_right ha.not_gt, ite_eq_right hb.not_gt, he]
  · have hn := sameSide r hrreg (by simpa [hr.not_gt,ha] using hright.1)
      (by simpa [hr.not_gt,hb] using hright.2.1) hright.2.2.1 hright.2.2.2
    simp only [ite_eq_right ha.not_gt,ite_eq_left hb]
    omega

#print axioms oriented_parity_at_neighbors

end ReflexivityWalk
