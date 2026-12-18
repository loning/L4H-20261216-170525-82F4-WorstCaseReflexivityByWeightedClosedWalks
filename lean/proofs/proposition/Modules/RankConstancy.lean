import HalfOpenCuts
import Mathlib.Topology.Connected.TotallyDisconnected

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

theorem half_rank_regular {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p)
    (i : Fin n) (x : ℝ) (hi : crossesLine p i x)
    (hx : ∀ j, (p j).1 ≠ x) :
    ∀ᶠ z in 𝓝 x, halfBelow p i z = halfBelow p i x := by
  classical
  have each (j : Fin n) : ∀ᶠ z in 𝓝 x, j ∈ halfBelow p i z ↔ j ∈ halfBelow p i x := by
    by_cases hji : j = i
    · subst j
      exact Eventually.of_forall fun z => by simp [halfBelow]
    have hs := half_open_stable_regular p j x (hx j) (hx (next66 j))
    by_cases hj : crossesLine p j x
    · have hh := height_order_near_cut p j i x (heights_ne_of_simple p hp x hj hi hji)
      filter_upwards [hs,hh] with z hz ht
      simp only [halfBelow, mem_filter,mem_univ,true_and, hz,ht]
    · have h : ¬ crossesHalfOpen p j x := fun h =>
        hj ((half_open_same_if_regular p j x (hx j) (hx (next66 j))).mp h)
      filter_upwards [hs] with z hz
      simp [halfBelow,hz,h]
  filter_upwards [Filter.eventually_all.mpr each] with z hz
  exact Finset.ext hz

theorem half_rank_stable_nonincident {n : ℕ}
    (p : Fin n → Pt66) (hxy : Function.Injective fun j => (p j).1)
    (hsimple : simple66 p) (i v : Fin n) (hi : crossesLine p i (p v).1) :
    ∀ᶠ z in 𝓝 (p v).1,
      ((halfBelow p i z).erase v).erase (before v) =
        ((halfBelow p i (p v).1).erase v).erase (before v) := by
  classical
  have each (j : Fin n) : ∀ᶠ z in 𝓝 (p v).1,
      j ∈ ((halfBelow p i z).erase v).erase (before v) ↔
        j ∈ ((halfBelow p i (p v).1).erase v).erase (before v) := by
    by_cases h1 : j = v
    · subst j
      exact Eventually.of_forall fun z => by simp
    by_cases h2 : j = before v
    · subst j
      exact Eventually.of_forall fun z => by simp
    have hnnext : next66 j ≠ v := fun h =>
      h2 ((before_next j).symm.trans (congrArg before h))
    have hs := half_open_stable_regular p j (p v).1 (hxy.ne h1) (hxy.ne hnnext)
    by_cases hj : crossesLine p j (p v).1
    · by_cases hji : j = i
      · subst j
        exact Eventually.of_forall fun z => by simp [halfBelow]
      have hh := height_order_near_cut p j i _ (heights_ne_of_simple p hsimple _ hj hi hji)
      filter_upwards [hs,hh] with z hz ht
      simp only [mem_erase,halfBelow,mem_filter,mem_univ,true_and,hz,ht]
    · have h : ¬ crossesHalfOpen p j (p v).1 := fun h =>
        hj ((half_open_same_if_regular p j _ (hxy.ne h1) (hxy.ne hnnext)).mp h)
      filter_upwards [hs] with z hz
      simp [halfBelow,hz,h]
  filter_upwards [Filter.eventually_all.mpr each] with z hz
  exact Finset.ext hz

#print axioms half_rank_stable_nonincident

end ReflexivityWalk

namespace ReflexivityWalk

open Finset

theorem span_left_ne {n : ℕ} {p : Fin n → Pt66} {i : Fin n} {x : ℝ}
    (hi : crossesLine p i x) : (p i).1 ≠ x :=
  hi.elim (fun h => h.1.ne) (fun h => h.2.ne')

theorem span_right_ne {n : ℕ} {p : Fin n → Pt66} {i : Fin n} {x : ℝ}
    (hi : crossesLine p i x) : (p (next66 i)).1 ≠ x :=
  hi.elim (fun h => h.2.ne') (fun h => h.1.ne)

theorem half_rank_parity_near_vertex {n : ℕ} (hn : 3 ≤ n)
    (p : Fin n → Pt66) (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i v : Fin n) (hi : crossesLine p i (p v).1) :
    ∀ᶠ z in 𝓝 (p v).1, (halfBelow p i z).card % 2 = (halfBelow p i (p v).1).card % 2 := by
  classical
  let L := (p v).1
  let a := (p (before v)).1
  let b := (p (next66 v)).1
  let low := (p v).2 < edgeAt p i L
  have hv1 : v ≠ next66 v := (next_ne_self (by omega) v).symm
  have hv2 : before v ≠ v := fun h => hv1 (by
    have he := next_before v
    rw [h] at he
    exact he.symm)
  have hvi : i ≠ v := fun h => span_left_ne hi (congrArg (fun j => (p j).1) h)
  have hvin : next66 i ≠ v := fun h => span_right_ne hi (congrArg (fun j => (p j).1) h)
  have exy : (p i).1 ≠ (p (next66 i)).1 := hxy.ne (next_ne_self (by omega) i).symm
  have hneq := nonincident_height_ne p hp (by omega) v i hvi hvin exy
  have he1 := edgeAt_at_vertex p v v (Or.inl rfl) (hxy.ne hv1)
  have he2 := edgeAt_at_vertex p (before v) v (Or.inr (next_before v))
    (by rw [next_before]; exact hxy.ne hv2)
  have ho := height_order_near_cut p v i L (by rw [he1]; exact hneq.symm)
  have ht := height_order_near_cut p (before v) i L (by rw [he2]; exact hneq.symm)
  have hA : a ≠ L := hxy.ne hv2
  have hB : L ≠ b := hxy.ne hv1
  have hlin : crossesHalfOpen p (before v) L ↔ L < a := by
    unfold crossesHalfOpen
    rw [next_before]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩)
      · exact (lt_irrefl _ h).elim
      · exact h
    · exact fun h => Or.inr ⟨le_rfl,h⟩
  have hlout : crossesHalfOpen p v L ↔ L < b := by
    unfold crossesHalfOpen
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩)
      · exact h
      · exact (lt_irrefl _ h).elim
    · exact fun h => Or.inl ⟨le_rfl,h⟩
  filter_upwards [half_rank_stable_nonincident p hxy hs i v hi,
    half_open_outgoing p v hB, half_open_incoming p v hA.symm, ho, ht] with z hz hzo hzi hvo hvt
  apply rank_parity_of_local_counts _ _ _ v (before v) hv2.symm hz rfl
  have memZ (j : Fin n) : j ∈ halfBelow p i z ↔
      crossesHalfOpen p j z ∧ edgeAt p j z < edgeAt p i z := by simp [halfBelow]
  have memL (j : Fin n) : j ∈ halfBelow p i L ↔
      crossesHalfOpen p j L ∧ edgeAt p j L < edgeAt p i L := by simp [halfBelow]
  change ((if v ∈ halfBelow p i z then 1 else 0) +
      (if before v ∈ halfBelow p i z then 1 else 0)) % 2 =
    ((if v ∈ halfBelow p i L then 1 else 0) +
      (if before v ∈ halfBelow p i L then 1 else 0)) % 2
  have h1 : edgeAt p v L = (p v).2 := he1
  have h2 : edgeAt p (before v) L = (p v).2 := he2
  simp only [memZ,memL,hzo,hzi,hvo,hvt,h1,h2,hlin,hlout]
  change ((if (if z < L then b < L else L < b) ∧ low then 1 else 0) +
      (if (if z < L then a < L else L < a) ∧ low then 1 else 0)) % 2 =
    ((if L < b ∧ low then 1 else 0) + (if L < a ∧ low then 1 else 0)) % 2
  by_cases hlow : low
  · rcases lt_or_gt_of_ne hA with ha | ha <;>
      rcases lt_or_gt_of_ne hB with hb | hb <;>
      by_cases hzl : z < L <;>
      simp [hlow,hzl,ha,hb,ha.not_gt,hb.not_gt]
  · simp [hlow]

#print axioms half_rank_parity_near_vertex

end ReflexivityWalk
