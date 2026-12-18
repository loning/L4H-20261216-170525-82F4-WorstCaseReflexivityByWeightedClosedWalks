import GridTransfer
import MarginNormalization

namespace ReflexivityWalk

open Finset

def leftmostZero {m : ℕ} (p : Fin (m+1) → Pt66) : Prop :=
  ∀ i : Fin (m+1), i.val ≠ 0 → (p 0).1 < (p i).1

def orientationLaw (m : ℕ) : Prop :=
  ∀ p : Fin (m+1) → Pt66, general66 p → leftmostZero p →
    ∀ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) →
      twiceArea66 (p ∘ σ) ≠ 0 ∧
        (atLeftTurnsPositive (realSigns p) σ ↔ 0 < twiceArea66 (p ∘ σ))

def boundedUnitMargins (m R : ℕ) : Prop :=
  ∀ p : Fin (m+1) → Pt66, general66 p → leftmostZero p →
    ∃ q : Fin (m+1) → Pt66,
      realSigns q = realSigns p ∧
      (∀ i, |(q i).1| ≤ (R : ℝ) ∧ |(q i).2| ≤ (R : ℝ)) ∧
      (∀ i j, i.val = 0 → j.val ≠ 0 → (q i).1 + 1 ≤ (q j).1) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |turn66 (q i) (q j) (q k)|)

theorem grid_leftmost {m w : ℕ} (q : Fin (m+1) → Grid66 w)
    (hq : valid66 q = true) : leftmostZero (gridInReal ∘ q) := by
  intro i hi
  have hh := (decide_eq_true_eq.mp hq).1 0 i rfl hi
  change ((q 0).1.val : ℝ) < ((q i).1.val : ℝ)
  exact_mod_cast hh

theorem general_parabola (n : ℕ) :
    general66 (fun i : Fin n => ((i.val : ℝ), (i.val : ℝ)^2)) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have hh : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast hh)
  intro i j k hij hik hjk
  have hreal {a b : Fin n} (h : a ≠ b) : (a.val : ℝ) ≠ (b.val : ℝ) := by
    intro hh
    exact h (Fin.ext (by exact_mod_cast hh))
  have he : turn66 ((i.val : ℝ), (i.val : ℝ)^2)
    ((j.val : ℝ), (j.val : ℝ)^2) ((k.val : ℝ), (k.val : ℝ)^2) =
    ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
    unfold turn66
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hreal (Ne.symm hij)))
    (sub_ne_zero.mpr (hreal (Ne.symm hik)))) (sub_ne_zero.mpr (hreal (Ne.symm hjk)))

theorem grid_represents_minimum (m R : ℕ) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (orient : orientationLaw m) (bounded : boundedUnitMargins m R)
    (p : Fin (m+1) → Pt66) (hp : general66 p) :
    ∃ q : Fin (m+1) → Grid66 (128*R^2), valid66 q = true ∧
      ∀ l, isMinimum (gridInReal ∘ q) l → isMinimum p l := by
  obtain ⟨t,ht⟩ := exists_distinct_horizontal p hp.1
  let p' := shear t ∘ p
  have hp' : general66 p' := general_shear p hp t
  obtain ⟨ρ,hρ⟩ := reindex_leftmost p' ht
  let r := p' ∘ ρ
  have hr : general66 r := by
    refine ⟨hp'.1.comp ρ.injective, ?_⟩
    intro i j k hij hik hjk
    exact hp'.2 _ _ _ (ρ.injective.ne hij) (ρ.injective.ne hik) (ρ.injective.ne hjk)
  have hleft : leftmostZero r := hρ
  obtain ⟨s,hsg,hbound,hgap,hmargin⟩ := bounded r hr hleft
  let q : Fin (m+1) → Grid66 (128*R^2) := fun i => roundGrid R (s i) (hbound i)
  have checked := valid_roundGrid hR s hbound hgap hmargin
  have hq : valid66 q = true := checked.1
  refine ⟨q,hq,fun l hl => ?_⟩
  have hqgen := grid_general (by omega : 3 ≤ m+1) q hq
  have hqleft := grid_leftmost q hq
  have hs : realSigns (gridInReal ∘ q) = realSigns r :=
    (gridInReal_signs q).trans (checked.2.trans hsg)
  apply (minimum_shear p t).mp
  apply (minimum_reindex p' ρ).mp
  exact minimum_under_same_signs (by omega) _ _ hqgen hr hs
    (fun u hu => by rcases hu with rfl | rfl; exacts [orient _ hqgen hqleft, orient _ hr hleft])
    (polygonalize_general hm r hr) hl

theorem grid_case_of_geometry (m R : ℕ) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (orient : orientationLaw m) (bounded : boundedUnitMargins m R) :
    let n := m+1
    let w := 128*R^2
    upper66 n (scan66 n w) ∧ lower66 n (scan66 n w) := by
  classical
  dsimp
  let w := 128*R^2
  have hm' : 3 ≤ m+1 := by omega
  have represent := grid_represents_minimum m R hm hR orient bounded
  obtain ⟨q,hq,_⟩ := represent _ (general_parabola (m+1))
  have hex (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) :=
    polygonalize_general hm _ (grid_general hm' r hr)
  let score (r : Fin (m+1) → Grid66 w) : ℕ :=
    if h : valid66 r = true then Classical.choose (minimum_exists _ (hex r h)) else 0
  have hscore (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) :
      isMinimum (gridInReal ∘ r) (score r) := by
    simpa only [score,dite_eq_left hr] using Classical.choose_spec (minimum_exists _ (hex r hr))
  let candidates := (univ : Finset (Fin (m+1) → Grid66 w)).filter fun q => valid66 q = true
  have hcand : candidates.Nonempty := ⟨q, mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  obtain ⟨best,hbest,hmax⟩ := exists_max_image candidates score hcand
  have hv := (mem_filter.mp hbest).2
  have hlocal (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) (l : ℕ)
      (hl : isMinimum (gridInReal ∘ r) l) : l ≤ score best := by
    rw [minimum_unique hl (hscore r hr)]
    exact hmax r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  have he := scan_achieves_grid_max m w hm' (score best) hex
    (fun r hr => orient _ (grid_general hm' r hr) (grid_leftmost r hr)) hlocal
    ⟨best,hv,hscore best hv⟩
  change upper66 (m+1) (scan66 (m+1) w) ∧ lower66 (m+1) (scan66 (m+1) w)
  rw [he]
  exact bounds_of_grid_max represent
    (fun r hr => ⟨score r,hlocal r hr _ (hscore r hr),hscore r hr⟩)
    ⟨best,hv,grid_general hm' best hv,hscore best hv⟩

theorem frozen_of_geometry
    (orient : ∀ m, 2 ≤ m → orientationLaw m)
    (bounded : ∀ m, 2 ≤ m → boundedUnitMargins m (2 ^ (2 ^ (80*(m+1))))) :
    wishpool_target_prop := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 2 ≤ m := by omega
  exact grid_case_of_geometry m _ hm (Nat.succ_le_of_lt (by positivity))
    (orient m hm) (bounded m hm)

#print axioms frozen_of_geometry

end ReflexivityWalk
