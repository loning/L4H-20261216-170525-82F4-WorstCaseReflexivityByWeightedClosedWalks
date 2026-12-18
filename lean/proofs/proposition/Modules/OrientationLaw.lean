import LeftmostOrientation
import MarginNormalization

open scoped Topology
open Filter

namespace ReflexivityWalk

theorem shear_leftmost_distinct {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : Function.Injective p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    ∃ t : ℝ, (Function.Injective fun i => (shear t (p i)).1) ∧
      ∀ j, j ≠ v → (shear t (p v)).1 < (shear t (p j)).1 := by
  classical
  have eventually_left : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∀ j, j ≠ v → (shear t (p v)).1 < (shear t (p j)).1 := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j = v
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hcont (j : Fin (m+1)) : Continuous fun t => (shear t (p j)).1 := by
      unfold shear
      dsimp
      fun_prop
    have h0 : (shear 0 (p v)).1 < (shear 0 (p j)).1 := by
      simpa [shear] using hleft j hj
    exact ((hcont v).continuousAt.eventually_lt (hcont j).continuousAt h0).mono
      (fun _ h _ => h)
  let bad : Fin (m+1) × Fin (m+1) → ℝ := fun ij =>
    ((p ij.2).1 - (p ij.1).1) / ((p ij.1).2 - (p ij.2).2)
  obtain ⟨l,r,⟨hl,hr⟩,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp eventually_left
  have hi : (Set.Ioo l r : Set ℝ).Infinite := Set.Ioo_infinite (hl.trans hr)
  obtain ⟨t,ht,hnot⟩ := hi.exists_notMem_finite ((Finset.univ.image bad).finite_toSet)
  refine ⟨t,fun i j h => ?_, hI ht⟩
  by_cases hy : (p i).2 = (p j).2
  · have hx : (p i).1 = (p j).1 := by
      change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
      rw [hy] at h
      linarith
    exact hp (Prod.ext hx hy)
  · exfalso
    apply hnot
    change t ∈ Finset.univ.image bad
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    change ((p j).1 - (p i).1) / ((p i).2 - (p j).2) = t
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    change (p i).1 + t*(p i).2 = (p j).1 + t*(p j).2 at h
    linarith [show t*((p i).2-(p j).2) = t*(p i).2-t*(p j).2 by ring]

theorem leftmost_area {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hs : simple66 p) (v : Fin (m+1))
    (hleft : ∀ j, j ≠ v → (p v).1 < (p j).1) :
    twiceArea66 p ≠ 0 ∧
      (0 < twiceArea66 p ↔ 0 < turn66 (p (before v)) (p v) (p (next66 v))) := by
  obtain ⟨t,ht,hl⟩ := shear_leftmost_distinct p hp.1 v hleft
  have h := leftmost_area_distinct hm (shear t ∘ p) (general_shear p hp t) ht
    ((simple_shear p t).mpr hs) v hl
  simpa only [area_shear, Function.comp_apply, turn_shear] using h

theorem orientationLaw_proved (m : ℕ) (hm : 2 ≤ m) :
    orientationLaw m := by
  intro p hp hl σ hs
  let v := σ.symm 0
  have hv : σ v = 0 := σ.apply_symm_apply 0
  have hg : general66 (p ∘ σ) :=
    ⟨hp.1.comp σ.injective, fun i j k hij hik hjk =>
      hp.2 _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)⟩
  have hleft (j : Fin (m+1)) (hj : j ≠ v) : ((p ∘ σ) v).1 < ((p ∘ σ) j).1 := by
    change (p (σ v)).1 < (p (σ j)).1
    rw [hv]
    exact hl _ (fun h => hj (σ.injective ((Fin.ext h).trans hv.symm)))
  have h := leftmost_area hm (p ∘ σ) hg hs v hleft
  refine ⟨h.1,?_⟩
  rw [h.2]
  constructor
  · intro hh
    have hval : (σ (next66 (before v))).val = 0 := by
      rw [next_before,hv]
      rfl
    have ht := hh (before v) hval
    simpa only [turnsLeft,realSigns,decide_eq_true_eq, next_before, Function.comp_apply] using ht
  · intro hh i hi
    have hi' : next66 i = v := σ.injective ((Fin.ext hi).trans hv.symm)
    have he : i = before v := (before_next i).symm.trans (congrArg before hi')
    subst i
    simpa only [turnsLeft,realSigns,decide_eq_true_eq,next_before,Function.comp_apply] using hh

#print axioms orientationLaw_proved

end ReflexivityWalk
