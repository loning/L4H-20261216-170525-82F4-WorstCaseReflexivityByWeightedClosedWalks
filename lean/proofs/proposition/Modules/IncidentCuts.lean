import SweepRanks

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

abbrev before {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i

@[simp] theorem next_before {n : ℕ} (i : Fin n) : next66 (before i) = i := by
  rw [next_eq_rotate, Equiv.apply_symm_apply]

@[simp] theorem before_next {n : ℕ} (i : Fin n) : before (next66 i) = i := by
  rw [next_eq_rotate]
  exact (finRotate n).symm_apply_apply i

theorem nonincident_height_ne {n : ℕ} (p : Fin n → Pt66) (hp : general66 p)
    (hm : 2 ≤ n) (v i : Fin n) (hi : i ≠ v) (hj : next66 i ≠ v)
    (hx : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i (p v).1 ≠ (p v).2 := by
  intro h
  apply hp.2 i (next66 i) v (next_ne_self hm i).symm hi hj
  unfold edgeAt edgeHeight at h
  unfold turn66
  have hden : (p (next66 i)).1 - (p i).1 ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hden] at h
  nlinarith only [h]

theorem edgeAt_at_vertex {n : ℕ} (p : Fin n → Pt66) (i v : Fin n)
    (h : i = v ∨ next66 i = v) (hxy : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i (p v).1 = (p v).2 := by
  rcases h with rfl | h
  · exact edgeHeight_first _ _
  · rw [← h]
    exact edgeHeight_last _ _ hxy

noncomputable def unaffectedBelow {n : ℕ} (p : Fin n → Pt66) (v : Fin n) :
    Finset (Fin n) :=
  univ.filter fun i => (i ≠ v ∧ i ≠ before v) ∧ crossesLine p i (p v).1 ∧
    edgeAt p i (p v).1 < (p v).2

theorem unaffected_stable_at_vertex {n : ℕ} (hn : 2 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hx : Function.Injective fun i => (p i).1)
    (v i : Fin n) (hi : i = v ∨ i = before v) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((sectionBelow p i z).erase v).erase (before v) = unaffectedBelow p v := by
  classical
  have hxy (j : Fin n) : (p j).1 ≠ (p (next66 j)).1 :=
    fun h => next_ne_self hn j (hx h).symm
  have hv : edgeAt p i (p v).1 = (p v).2 := by
    apply edgeAt_at_vertex p i v _ (hxy i)
    exact hi.elim Or.inl (fun h => Or.inr (by rw [h,next_before]))
  have local_mem (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((sectionBelow p i z).erase v).erase (before v) ↔ j ∈ unaffectedBelow p v := by
    by_cases h1 : j = v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h1]
    by_cases h2 : j = before v
    · exact Eventually.of_forall fun z => by simp [unaffectedBelow, h2]
    have h3 : next66 j ≠ v := fun h => h2 ((before_next j).symm.trans (congrArg before h))
    have ha := spans_cut_eventually p j (p v).1 (hx.ne h1) (hx.ne h3)
    have hne := nonincident_height_ne p hp hn v j h1 h3 (hxy j)
    have hne' : edgeAt p j (p v).1 ≠ edgeAt p i (p v).1 := hv.symm ▸ hne
    have hb := height_order_near_cut p j i (p v).1 hne'
    filter_upwards [ha,hb] with z hza hzb
    simp [sectionBelow, unaffectedBelow, h1, hza, hzb, hv]
  filter_upwards [Filter.eventually_all.mpr local_mem] with z hz
  exact Finset.ext hz

#print axioms unaffected_stable_at_vertex

end ReflexivityWalk
