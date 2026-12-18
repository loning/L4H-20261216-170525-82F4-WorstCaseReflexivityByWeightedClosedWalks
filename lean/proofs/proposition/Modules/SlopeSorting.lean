import Slopes
import PlaneCycles

namespace ReflexivityWalk

open Finset

private theorem exists_slope_order {m : ℕ} (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1) :
    ∃ σ : Equiv.Perm (Fin m),
      StrictMono fun j => raySlope (p 0) (p (σ j).succ) := by
  classical
  let f : Fin m → ℝ := fun j => raySlope (p 0) (p j.succ)
  have hf : Function.Injective f := by
    intro i j h
    by_contra hne
    have ht := hp.2 0 i.succ j.succ
      (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm
      (fun e => hne (Fin.succ_injective _ e))
    apply ht
    rw [turn_slope _ _ _ (hleft i) (hleft j)]
    change _ * (f j - f i) = 0
    rw [h, sub_self, mul_zero]
  let slopes := univ.image f
  have hc : slopes.card = m := by
    simp [slopes, card_image_of_injective _ hf]
  have hmem (i : Fin m) : f i ∈ slopes := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let toSlopes : Fin m ≃ slopes := Equiv.ofBijective (fun i => ⟨f i,hmem i⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h),
      fun ⟨x,hx⟩ => by
        obtain ⟨i,_,he⟩ := mem_image.mp hx
        exact ⟨i,Subtype.ext he⟩⟩
  let e := slopes.orderIsoOfFin hc
  refine ⟨e.toEquiv.trans toSlopes.symm, ?_⟩
  intro i j hij
  have he (i : Fin m) : f (toSlopes.symm (e i)) = (e i).val :=
    congrArg Subtype.val (toSlopes.apply_symm_apply (e i))
  change f (toSlopes.symm (e i)) < f (toSlopes.symm (e j))
  rw [he,he]
  exact e.strictMono hij

private def prependZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  (finSuccEquiv m).trans ((Equiv.optionCongr σ).trans (finSuccEquiv m).symm)

@[simp] private theorem prependZero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    prependZero σ 0 = 0 := by simp [prependZero]

@[simp] private theorem prependZero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    prependZero σ i.succ = (σ i).succ := by simp [prependZero]

theorem simple_of_slopes {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1)
    (hslope : StrictMono fun j : Fin m => raySlope (p 0) (p j.succ)) : simple66 p := by
  let o := p 0
  let a (i : Fin m) := p i.succ
  have ha (i : Fin m) : o.1 < (a i).1 := hleft i
  have hs (i j : Fin m) (h : i < j) : raySlope o (a i) < raySlope o (a j) := hslope h
  let : NeZero m := ⟨by omega⟩
  let m0 : Fin m := 0
  let ml : Fin m := ⟨m-1,by omega⟩
  let edge (i : Fin (m+1)) := openSegment ℝ (p i) (p (next66 i))
  have edge0 : edge 0 = openSegment ℝ o (a m0) := by
    have hz : next66 (0 : Fin (m+1)) = m0.succ := by
      apply Fin.ext
      change (0+1)%(m+1) = 0+1
      exact Nat.mod_eq_of_lt (by omega)
    simp only [edge, hz, o, a]
  have edgeLast : edge ml.succ = openSegment ℝ (a ml) o := by
    have he : next66 ml.succ = 0 := by
      apply Fin.ext
      change ((m-1)+1+1)%(m+1) = 0
      rw [show m-1+1+1=m+1 by omega, Nat.mod_self]
    simp only [edge, he, a, o]
  have edgeInner (i : Fin m) (hi : i ≠ ml) :
      edge i.succ = openSegment ℝ (a i) (a (next66 i)) := by
    have hil : i.val + 1 < m := by
      have iv := i.isLt
      by_contra h
      exact hi (Fin.ext (by dsimp [ml]; omega))
    have he : next66 i.succ = (next66 i).succ := by
      apply Fin.ext
      change (i.val+1+1)%(m+1) = (i.val+1)%m+1
      rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt (by omega)]
    simp only [edge, he, a]
  have step (i : Fin m) (hi : i ≠ ml) : (next66 i).val = i.val + 1 := by
    apply Nat.mod_eq_of_lt
    have iv := i.isLt
    by_contra h
    exact hi (Fin.ext (by dsimp [ml]; omega))
  have radial0 (j : Fin m) (hj : j ≠ ml) : Disjoint (edge 0) (edge j.succ) := by
    rw [edge0, edgeInner j hj]
    exact radial_disjoint_segment _ _ _ _ (ha m0) (ha j) (ha (next66 j))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (Or.inl (hslope.monotone (Fin.zero_le j)))
  have radialLast (j : Fin m) (hj : j ≠ ml) : Disjoint (edge ml.succ) (edge j.succ) := by
    rw [edgeLast, openSegment_symm ℝ (a ml), edgeInner j hj]
    exact radial_disjoint_segment _ _ _ _ (ha ml) (ha j) (ha (next66 j))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (Or.inr (hslope.monotone (by
        change (next66 j).val ≤ m-1
        have := (next66 j).isLt
        omega)))
  have radialBoth : Disjoint (edge 0) (edge ml.succ) := by
    rw [edge0, edgeLast, openSegment_symm ℝ (a ml)]
    apply shared_endpoint_disjoint
    rw [turn_slope _ _ _ (ha m0) (ha ml)]
    have h : raySlope o (a m0) < raySlope o (a ml) := hs _ _ (by change 0 < m-1; omega)
    exact mul_ne_zero (mul_ne_zero (sub_pos.mpr (ha m0)).ne' (sub_pos.mpr (ha ml)).ne')
      (sub_pos.mpr h).ne'
  have inner (i j : Fin m) (hi : i ≠ ml) (hj : j ≠ ml) (hij : i < j) :
      Disjoint (edge i.succ) (edge j.succ) := by
    rw [edgeInner i hi, edgeInner j hj]
    exact slope_segments_disjoint _ _ _ _ _ (ha i) (ha (next66 i)) (ha j) (ha (next66 j))
      (hs _ _ (by change i.val < (next66 i).val; rw [step i hi]; omega))
      (hs _ _ (by change j.val < (next66 j).val; rw [step j hj]; omega))
      (hslope.monotone (by
        change (next66 i).val ≤ j.val
        rw [step i hi]
        exact hij))
  intro i j hij
  change Disjoint (edge i) (edge j)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (hij rfl)
    | succ j =>
      by_cases hj : j = ml
      · subst j; exact radialBoth
      · exact radial0 _ hj
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      by_cases hi : i = ml
      · subst i; exact radialBoth.symm
      · exact (radial0 _ hi).symm
    | succ j =>
      by_cases hi : i = ml
      · subst i
        exact radialLast _ (fun h => hij (congrArg Fin.succ h).symm)
      by_cases hj : j = ml
      · subst j
        exact (radialLast _ hi).symm
      rcases lt_or_gt_of_ne (fun h => hij (congrArg Fin.succ h)) with h | h
      · exact inner _ _ hi hj h
      · exact (inner _ _ hj hi h).symm

theorem polygonalize_leftmost {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hleft : ∀ j : Fin m, (p 0).1 < (p j.succ).1) :
    ∃ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) := by
  obtain ⟨σ,hs⟩ := exists_slope_order p hp hleft
  refine ⟨prependZero σ, simple_of_slopes hm _ ?_ ?_⟩
  · intro j
    simpa only [Function.comp_apply, prependZero_zero, prependZero_succ] using hleft (σ j)
  · simpa only [Function.comp_apply, prependZero_zero, prependZero_succ] using hs

#print axioms polygonalize_leftmost

end ReflexivityWalk
