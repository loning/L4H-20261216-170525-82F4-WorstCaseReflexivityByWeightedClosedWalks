import SlopeSorting

namespace ReflexivityWalk

open Finset

def shear (t : ℝ) (x : Pt66) : Pt66 := (x.1 + t*x.2, x.2)

theorem shear_injective (t : ℝ) : Function.Injective (shear t) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change x.2 = y.2 at h2
  change x.1 + t*x.2 = y.1 + t*y.2 at h1
  exact Prod.ext (by rw [h2] at h1; linarith) h2

theorem turn_shear (t : ℝ) (a b c : Pt66) :
    turn66 (shear t a) (shear t b) (shear t c) = turn66 a b c := by
  unfold shear turn66
  ring

theorem general_shear {n : ℕ} (p : Fin n → Pt66) (hp : general66 p) (t : ℝ) :
    general66 (shear t ∘ p) := by
  refine ⟨(shear_injective t).comp hp.1, ?_⟩
  intro i j k hij hik hjk
  change turn66 (shear t (p i)) (shear t (p j)) (shear t (p k)) ≠ 0
  rw [turn_shear]
  exact hp.2 i j k hij hik hjk

theorem exists_distinct_horizontal {n : ℕ} (p : Fin n → Pt66)
    (hp : Function.Injective p) :
    ∃ t : ℝ, Function.Injective fun i => (shear t (p i)).1 := by
  classical
  let bad : Fin n × Fin n → ℝ := fun ij =>
    ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨t, ht⟩ := (univ.image bad).exists_notMem
  refine ⟨t, fun i j h => ?_⟩
  by_cases hy : (p i).2 = (p j).2
  · have hx : (p i).1 = (p j).1 := by
      change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
      rw [hy] at h
      linarith
    exact hp (Prod.ext hx hy)
  · exfalso
    apply ht
    refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
    change ((p j).1 - (p i).1) / ((p i).2 - (p j).2) = t
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
    linarith [show t*((p i).2-(p j).2) = t*(p i).2-t*(p j).2 by ring]

theorem simple_reindex_input {n : ℕ} (p : Fin n → Pt66) (ρ : Equiv.Perm (Fin n)) :
    (∃ σ : Equiv.Perm (Fin n), simple66 ((p ∘ ρ) ∘ σ)) ↔
      ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ.trans ρ,h⟩
  · rintro ⟨σ,h⟩
    refine ⟨σ.trans ρ.symm, ?_⟩
    have he : (p ∘ ρ) ∘ (σ.trans ρ.symm) = p ∘ σ := by funext i; simp
    exact he.symm ▸ h

theorem simple_shear {n : ℕ} (p : Fin n → Pt66) (t : ℝ) :
    simple66 (shear t ∘ p) ↔ simple66 p := by
  have mem_iff (a b z : Pt66) :
      shear t z ∈ openSegment ℝ (shear t a) (shear t b) ↔ z ∈ openSegment ℝ a b := by
    rw [mem_segment_iff_between, mem_segment_iff_between]
    have hform (u : ℝ) : betweenPoint (shear t a) (shear t b) u =
        shear t (betweenPoint a b u) := by
      ext <;> unfold betweenPoint shear <;> ring
    simp only [hform, (shear_injective t).eq_iff]
  constructor
  · intro h i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact Set.disjoint_left.mp (h i j hij)
      ((mem_iff _ _ z).mpr hzi) ((mem_iff _ _ z).mpr hzj)
  · intro h i j hij
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ hzi hzj
    let z : Pt66 := (x-t*y,y)
    have hz : shear t z = (x,y) := Prod.ext (by dsimp [shear,z]; ring) rfl
    rw [← hz] at hzi hzj
    exact Set.disjoint_left.mp (h i j hij)
      ((mem_iff _ _ z).mp hzi) ((mem_iff _ _ z).mp hzj)

theorem reindex_leftmost {m : ℕ} (p : Fin (m+1) → Pt66)
    (hx : Function.Injective fun i => (p i).1) :
    ∃ ρ : Equiv.Perm (Fin (m+1)), ∀ j : Fin (m+1),
      j.val ≠ 0 → (p (ρ 0)).1 < (p (ρ j)).1 := by
  obtain ⟨i,_,hmin⟩ := exists_min_image (univ : Finset (Fin (m+1)))
    (fun i => (p i).1) univ_nonempty
  let ρ := Equiv.swap 0 i
  refine ⟨ρ, fun j hj => ?_⟩
  have h0 : ρ 0 = i := Equiv.swap_apply_left _ _
  rw [h0]
  apply lt_of_le_of_ne (hmin (ρ j) (mem_univ _))
  intro he
  have h : 0 = j := ρ.injective (h0.trans (hx he))
  exact hj (congrArg Fin.val h.symm)

theorem polygonalize_general {m : ℕ} (hm : 2 ≤ m)
    (p : Fin (m+1) → Pt66) (hp : general66 p) :
    ∃ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) := by
  obtain ⟨t,ht⟩ := exists_distinct_horizontal p hp.1
  let p' := shear t ∘ p
  have hp' : general66 p' := general_shear p hp t
  obtain ⟨ρ,hρ⟩ := reindex_leftmost p' ht
  have hq : general66 (p' ∘ ρ) := by
    refine ⟨hp'.1.comp ρ.injective, ?_⟩
    intro i j k hij hik hjk
    exact hp'.2 _ _ _ (ρ.injective.ne hij) (ρ.injective.ne hik) (ρ.injective.ne hjk)
  have hh := polygonalize_leftmost hm (p' ∘ ρ) hq
    (fun j => hρ j.succ (by simp))
  obtain ⟨σ,hσ⟩ := (simple_reindex_input p' ρ).mp hh
  exact ⟨σ, (simple_shear (p ∘ σ) t).mp hσ⟩

#print axioms polygonalize_general

end ReflexivityWalk
