import AlternatingHeights

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def clip (l u x : ℝ) : ℝ := max l (min u x)

theorem clip_of_le_left {l u x : ℝ} (hx : x ≤ l) : clip l u x = l :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem clip_of_le_right {l u x : ℝ} (hlu : l ≤ u) (hx : u ≤ x) : clip l u x = u := by
  unfold clip
  rw [min_eq_left hx, max_eq_right hlu]

theorem clip_of_between {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) : clip l u x = x := by
  unfold clip
  rw [min_eq_right hu, max_eq_right hl]

theorem trap_clip {a b : Pt66} (hab : a.1 < b.1) (x y : ℝ)
    (hxy : x < y)
    (noA : ¬ (x < a.1 ∧ a.1 < y))
    (noB : ¬ (x < b.1 ∧ b.1 < y)) :
    trap (edgeHeight a b) (clip a.1 b.1 x) (clip a.1 b.1 y) =
      if a.1 ≤ x ∧ y ≤ b.1 then trap (edgeHeight a b) x y else 0 := by
  by_cases hx' : x < a.1
  · have hy' : y ≤ a.1 := le_of_not_gt (fun hh => noA ⟨hx',hh⟩)
    simp [clip_of_le_left hx'.le, clip_of_le_left hy', hx'.not_ge, trap]
  by_cases hy' : b.1 < y
  · have hx'' : b.1 ≤ x := le_of_not_gt (fun hh => noB ⟨hh,hy'⟩)
    simp [clip_of_le_right hab.le hx'', clip_of_le_right hab.le hy'.le, hy'.not_ge, trap]
  have hxge := le_of_not_gt hx'
  have hyle := le_of_not_gt hy'
  rw [clip_of_between hxge (hxy.le.trans hyle), clip_of_between (hxge.trans hxy.le) hyle,
    ite_eq_left ⟨hxge,hyle⟩]

theorem no_gridpoint_between {m : ℕ} {X : Fin (m+1) → ℝ} (hX : StrictMono X)
    (i : Fin m) (j : Fin (m+1)) : ¬ (X i.castSucc < X j ∧ X j < X i.succ) := by
  rintro ⟨hx,hy⟩
  have h1 := hX.lt_iff_lt.mp hx
  have h2 := hX.lt_iff_lt.mp hy
  change i.val < j.val at h1
  change j.val < i.val + 1 at h2
  omega

theorem slab_trap_sum {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
    (h : a.1 < b.1) :
    (∑ j : Fin m, if a.1 ≤ X j.castSucc ∧ X j.succ ≤ b.1
      then trap (edgeHeight a b) (X j.castSucc) (X j.succ) else 0) =
      trap (edgeHeight a b) a.1 b.1 := by
  classical
  obtain ⟨ja,ha⟩ := ha
  obtain ⟨jb,hb⟩ := hb
  let x := fun j => clip a.1 b.1 (X j)
  have h0 : x 0 = a.1 := by
    apply clip_of_le_left
    rw [← ha]
    exact hX.monotone (Fin.zero_le _)
  have hl : x (Fin.last m) = b.1 := by
    apply clip_of_le_right h.le
    rw [← hb]
    exact hX.monotone (Fin.le_last _)
  have hsum := trap_telescope _ (edge_trap_add a b) m x
  rw [h0,hl] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro j _
  symm
  apply trap_clip h _ _ (hX j.castSucc_lt_succ)
  · rw [← ha]
    exact no_gridpoint_between hX j ja
  · rw [← hb]
    exact no_gridpoint_between hX j jb

#print axioms slab_trap_sum

end ReflexivityWalk

namespace ReflexivityWalk

open scoped BigOperators

noncomputable def slabTerm (a b : Pt66) (x y : ℝ) : ℝ :=
  if a.1 ≤ x ∧ y ≤ b.1 then -(trap (edgeHeight a b) x y)
  else if b.1 ≤ x ∧ y ≤ a.1 then trap (edgeHeight a b) x y
  else 0

theorem trap_rev {f : ℝ → ℝ} (x y : ℝ) : trap f y x = -(trap f x y) := by
  unfold trap
  ring

theorem slabTerm_symm (a b : Pt66) (h : a.1 ≠ b.1) (x y : ℝ) (hxy : x < y) :
    slabTerm b a x y = -slabTerm a b x y := by
  unfold slabTerm
  by_cases h1 : a.1 ≤ x ∧ y ≤ b.1
  · have h2 : ¬ (b.1 ≤ x ∧ y ≤ a.1) := by rintro ⟨h2,h3⟩; linarith
    rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1, neg_neg]
    unfold trap
    rw [edgeHeight_symm b a h.symm x, edgeHeight_symm b a h.symm y]
  · by_cases h2 : b.1 ≤ x ∧ y ≤ a.1
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      unfold trap
      rw [edgeHeight_symm b a h.symm x, edgeHeight_symm b a h.symm y]
    · simp [h1,h2]

theorem sum_slabTerm_edge {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
    (hne : a.1 ≠ b.1) :
    (∑ j : Fin m, slabTerm a b (X j.castSucc) (X j.succ)) =
      -trap (edgeHeight a b) a.1 b.1 := by
  classical
  have ascending (a b : Pt66) (ha : ∃ j, X j = a.1) (hb : ∃ j, X j = b.1)
      (hlt : a.1 < b.1) :
      (∑ j : Fin m, slabTerm a b (X j.castSucc) (X j.succ)) =
        -trap (edgeHeight a b) a.1 b.1 := by
    rw [← slab_trap_sum X hX a b ha hb hlt, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hno : ¬ (b.1 ≤ X j.castSucc ∧ X j.succ ≤ a.1) := by
      have hh := hX j.castSucc_lt_succ
      rintro ⟨hlo,hhi⟩
      linarith
    unfold slabTerm
    by_cases hyes : a.1 ≤ X j.castSucc ∧ X j.succ ≤ b.1 <;> simp [hyes,hno]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ascending a b ha hb hlt
  · calc
      _ = ∑ j : Fin m, -slabTerm b a (X j.castSucc) (X j.succ) :=
        Finset.sum_congr rfl fun j _ =>
          slabTerm_symm b a hne.symm _ _ (hX j.castSucc_lt_succ)
      _ = -(-trap (edgeHeight b a) b.1 a.1) := by
        rw [Finset.sum_neg_distrib, ascending b a hb ha hgt]
      _ = _ := by rw [neg_neg, trap_rev, show edgeHeight b a = edgeHeight a b by
          funext x; exact edgeHeight_symm b a hne.symm x]

theorem area_sum_slabs {n m : ℕ} (p : Fin n → Pt66) (X : Fin (m+1) → ℝ)
    (hX : StrictMono X) (covers : ∀ i, ∃ j, X j = (p i).1)
    (hne : ∀ i, (p i).1 ≠ (p (next66 i)).1) :
    twiceArea66 p =
      ∑ j : Fin m, ∑ i : Fin n,
        slabTerm (p i) (p (next66 i)) (X j.castSucc) (X j.succ) := by
  rw [area_sum_trap p hne, ← Finset.sum_neg_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact (sum_slabTerm_edge X hX _ _ (covers i) (covers (next66 i)) (hne i)).symm

#print axioms area_sum_slabs

end ReflexivityWalk
