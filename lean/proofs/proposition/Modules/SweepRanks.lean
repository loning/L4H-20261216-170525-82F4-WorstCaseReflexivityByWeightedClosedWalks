import SweepTransition

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

open Finset

noncomputable def edgeAt {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ) : ℝ :=
  edgeHeight (p i) (p (next66 i)) x

noncomputable def sectionBelow {n : ℕ} (p : Fin n → Pt66) (target : Fin n) (x : ℝ) :
    Finset (Fin n) :=
  univ.filter (fun i => crossesLine p i x ∧ edgeAt p i x < edgeAt p target x)

theorem edgeAt_simp_rev {n : ℕ} (p : Fin n → Pt66) (x : ℝ) (i : Fin n)
    (h : (p i).1 ≠ (p (next66 i)).1) :
    edgeAt p i x = edgeHeight (p (next66 i)) (p i) x :=
  edgeHeight_symm _ _ h x

theorem edgeAt_mem {n : ℕ} (p : Fin n → Pt66) (x : ℝ) (i : Fin n)
    (h : crossesLine p i x) :
    (x,edgeAt p i x) ∈ openSegment ℝ (p i) (p (next66 i)) := by
  rcases h with h | h
  · exact section_point _ _ (h.1.trans h.2) _ h.1 h.2
  · have hn : (p i).1 ≠ (p (next66 i)).1 := (h.1.trans h.2).ne'
    rw [edgeAt_simp_rev p x i hn, openSegment_symm ℝ (p i)]
    exact section_point _ _ (h.1.trans h.2) _ h.1 h.2

theorem heights_ne_of_simple {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p)
    (x : ℝ) {i j : Fin n} (hi : crossesLine p i x) (hj : crossesLine p j x)
    (hne : i ≠ j) : edgeAt p i x ≠ edgeAt p j x := by
  intro he
  have ha := edgeAt_mem p x i hi
  have hb := edgeAt_mem p x j hj
  exact Set.disjoint_left.mp (hp i j hne) ha (he.symm ▸ hb)

theorem height_diff_continuous {n : ℕ} (p : Fin n → Pt66) (i j : Fin n) :
    Continuous (fun x : ℝ => edgeAt p i x - edgeAt p j x) := by
  unfold edgeAt edgeHeight
  fun_prop

theorem height_order_near_cut {n : ℕ} (p : Fin n → Pt66) (i j : Fin n) (x : ℝ)
    (h : edgeAt p i x ≠ edgeAt p j x) :
    ∀ᶠ z in 𝓝 x, edgeAt p i z < edgeAt p j z ↔ edgeAt p i x < edgeAt p j x := by
  let f (i : Fin n) := edgeAt p i
  have hf (i : Fin n) : Continuous (f i) := by
    unfold f edgeAt edgeHeight
    fun_prop
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(hf i).continuousAt.eventually_lt (hf j).continuousAt h] with y hy
    exact iff_of_true hy h
  · filter_upwards [(hf j).continuousAt.eventually_lt (hf i).continuousAt h] with y hy
    exact iff_of_false (not_lt_of_gt hy) (not_lt_of_gt h)

theorem spans_cut_eventually {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (x : ℝ)
    (hi : (p i).1 ≠ x) (hj : (p (next66 i)).1 ≠ x) :
    ∀ᶠ y in 𝓝 x, crossesLine p i y ↔ crossesLine p i x := by
  have localSign (a : ℝ) (ha : a ≠ x) :
      ∀ᶠ y : ℝ in 𝓝 x, (a < y ↔ a < x) ∧ (y < a ↔ x < a) := by
    rcases lt_or_gt_of_ne ha with ha | ha
    · filter_upwards [eventually_gt_nhds ha] with y hy
      exact ⟨iff_of_true hy ha, iff_of_false hy.not_gt ha.not_gt⟩
    · filter_upwards [eventually_lt_nhds ha] with y hy
      exact ⟨iff_of_false hy.not_gt ha.not_gt, iff_of_true hy ha⟩
  filter_upwards [localSign _ hi, localSign _ hj] with y h₁ h₂
  simp only [crossesLine, rises, falls, h₁.1, h₁.2, h₂.1, h₂.2]

#print axioms height_order_near_cut
#print axioms spans_cut_eventually

end ReflexivityWalk
