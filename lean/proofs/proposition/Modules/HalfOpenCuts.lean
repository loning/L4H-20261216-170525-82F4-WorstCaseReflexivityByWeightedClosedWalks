import IncidentPairOrder

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

abbrev crossesHalfOpen {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : Prop :=
  ((p i).1 ≤ x ∧ x < (p (next66 i)).1) ∨
    ((p (next66 i)).1 ≤ x ∧ x < (p i).1)

noncomputable def halfBelow {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) :
    Finset (Fin n) :=
  univ.filter fun j => crossesHalfOpen p j x ∧ edgeAt p j x < edgeAt p i x

theorem half_open_same_if_regular {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (ha : (p i).1 ≠ x) (hb : (p (next66 i)).1 ≠ x) :
    crossesHalfOpen p i x ↔ crossesLine p i x := by
  constructor
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact Or.inl ⟨lt_of_le_of_ne h1 ha,h2⟩
    · exact Or.inr ⟨lt_of_le_of_ne h1 hb,h2⟩
  · exact Or.imp (fun h => ⟨h.1.le,h.2⟩) (fun h => ⟨h.1.le,h.2⟩)

theorem halfBelow_regular {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (h : ∀ j, (p j).1 ≠ x) : halfBelow p i x = sectionBelow p i x := by
  ext j
  simp only [halfBelow,sectionBelow,mem_filter,mem_univ,true_and,
    half_open_same_if_regular p j x (h j) (h (next66 j))]

theorem half_open_stable_regular {n : ℕ} (p : Fin n → Pt66) (j : Fin n) (x : ℝ)
    (h1 : (p j).1 ≠ x) (h2 : (p (next66 j)).1 ≠ x) :
    ∀ᶠ z in 𝓝 x, crossesHalfOpen p j z ↔ crossesHalfOpen p j x := by
  have avoids (a : ℝ) (ha : a ≠ x) : ∀ᶠ z in 𝓝 x, a ≠ z := by
    rcases lt_or_gt_of_ne ha with ha | ha
    · exact (eventually_gt_nhds ha).mono (fun _ hz => hz.ne)
    · exact (eventually_lt_nhds ha).mono (fun _ hz => hz.ne')
  filter_upwards [spans_cut_eventually p j x h1 h2, avoids _ h1, avoids _ h2] with z hz ha hb
  rw [half_open_same_if_regular p j z ha hb, half_open_same_if_regular p j x h1 h2]
  exact hz

theorem half_open_outgoing {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (he : (p v).1 ≠ (p (next66 v)).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      crossesHalfOpen p v z ↔
        if z < (p v).1 then (p (next66 v)).1 < (p v).1 else (p v).1 < (p (next66 v)).1 := by
  rcases lt_or_gt_of_ne he with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    by_cases hz' : z < (p v).1
    · simp [crossesHalfOpen, h.not_gt, hz', hz.not_ge, hz'.not_ge]
    · simp [crossesHalfOpen, h, hz', hz, le_of_not_gt hz']
  · filter_upwards [eventually_gt_nhds h] with z hz
    by_cases hz' : z < (p v).1
    · simp [crossesHalfOpen, h, hz', hz.le, hz'.not_ge]
    · simp [crossesHalfOpen, h.not_gt, hz', hz.not_gt]

theorem half_open_incoming {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (he : (p v).1 ≠ (p (before v)).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      crossesHalfOpen p (before v) z ↔
        if z < (p v).1 then (p (before v)).1 < (p v).1 else (p v).1 < (p (before v)).1 := by
  have hchange (z : ℝ) : crossesHalfOpen p (before v) z ↔
      ((p (before v)).1 ≤ z ∧ z < (p v).1) ∨
      ((p v).1 ≤ z ∧ z < (p (before v)).1) := by
    unfold crossesHalfOpen
    rw [next_before]
  rcases lt_or_gt_of_ne he with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    rw [hchange]
    by_cases hz' : z < (p v).1
    · simp [-finRotate_symm_apply, h.not_gt, hz', hz.not_ge, hz'.not_ge]
    · simp [-finRotate_symm_apply, h, hz', hz, le_of_not_gt hz']
  · filter_upwards [eventually_gt_nhds h] with z hz
    rw [hchange]
    by_cases hz' : z < (p v).1
    · simp [-finRotate_symm_apply, h, hz', hz.le, hz'.not_ge]
    · simp [-finRotate_symm_apply, h.not_gt, hz', hz.not_gt]

#print axioms half_open_outgoing
#print axioms half_open_incoming

end ReflexivityWalk

namespace ReflexivityWalk

open Finset

theorem unaffected_half_stable {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (v i : Fin n) (hi : i = v ∨ i = before v) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((halfBelow p i z).erase v).erase (before v) = unaffectedBelow p v := by
  classical
  have hxy (j : Fin n) : (p j).1 ≠ (p (next66 j)).1 :=
    fun h => next_ne_self hn j (hx h).symm
  have hv : edgeAt p i (p v).1 = (p v).2 := by
    apply edgeAt_at_vertex p i v _ (hxy i)
    exact hi.elim Or.inl (fun h => Or.inr (by rw [h,next_before]))
  have local_mem (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((halfBelow p i z).erase v).erase (before v) ↔ j ∈ unaffectedBelow p v := by
    by_cases h1 : j = v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h1]
    by_cases h2 : j = before v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h2]
    have h3 : next66 j ≠ v := fun h => h2 ((before_next j).symm.trans (congrArg before h))
    have ha := half_open_stable_regular p j (p v).1 (hx.ne h1) (hx.ne h3)
    have hb := height_order_near_cut p j i (p v).1
      (hv.symm ▸ nonincident_height_ne p hp hn v j h1 h3 (hxy j))
    filter_upwards [ha,hb] with z hza hzb
    simp [halfBelow, unaffectedBelow, h1, hza, hzb, hv,
      half_open_same_if_regular p j (p v).1 (hx.ne h1) (hx.ne h3)]
  filter_upwards [Filter.eventually_all.mpr local_mem] with z hz
  exact Finset.ext hz

end ReflexivityWalk
