import GridTransfer

open scoped BigOperators

namespace ReflexivityWalk

private theorem next_tri_table : ∀ i : Fin 3, next66 i = i + 1 := by decide

private theorem tri_area (p : Fin 3 → Pt66) :
    twiceArea66 p = turn66 (p 0) (p 1) (p 2) := by
  rw [twiceArea66, Fin.sum_univ_three]
  simp only [next_tri_table]
  norm_num
  unfold turn66
  ring

private theorem tri_turn (p : Fin 3 → Pt66) (i : Fin 3) :
    turn66 (p i) (p (next66 i)) (p (next66 (next66 i))) = twiceArea66 p := by
  rw [tri_area]
  fin_cases i <;> simp only [next_tri_table] <;> norm_num <;> unfold turn66 <;> ring

private theorem general_reindex {n : ℕ} {p : Fin n → Pt66} (hp : general66 p)
    (σ : Equiv.Perm (Fin n)) : general66 (p ∘ σ) :=
  ⟨hp.1.comp σ.injective, fun _i _j _k hij hik hjk =>
    hp.2 _ _ _ (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)⟩

private theorem tri_area_ne_zero {p : Fin 3 → Pt66} (hp : general66 p) :
    twiceArea66 p ≠ 0 := by
  rw [tri_area]
  exact hp.2 _ _ _ (by decide) (by decide) (by decide)

private theorem tri_reflex (p : Fin 3 → Pt66) : reflex66 p = 0 := by
  unfold reflex66
  simp only [tri_turn, not_lt_of_ge (mul_self_nonneg (twiceArea66 p)),
    Finset.filter_false, Finset.card_empty]

private theorem tri_simple {p : Fin 3 → Pt66} (hp : general66 p) : simple66 p := by
  have h0 := shared_endpoint_disjoint (p 0) (p 1) (p 2)
    (hp.2 _ _ _ (by decide) (by decide) (by decide))
  have h1 := shared_endpoint_disjoint (p 1) (p 2) (p 0)
    (hp.2 _ _ _ (by decide) (by decide) (by decide))
  have h2 := shared_endpoint_disjoint (p 2) (p 0) (p 1)
    (hp.2 _ _ _ (by decide) (by decide) (by decide))
  have h01 : Disjoint (openSegment ℝ (p 0) (p 1)) (openSegment ℝ (p 1) (p 2)) :=
    (openSegment_symm ℝ (p 1) (p 0)) ▸ h1.symm
  have h12 : Disjoint (openSegment ℝ (p 1) (p 2)) (openSegment ℝ (p 2) (p 0)) :=
    (openSegment_symm ℝ (p 2) (p 1)) ▸ h2.symm
  have h20 : Disjoint (openSegment ℝ (p 2) (p 0)) (openSegment ℝ (p 0) (p 1)) :=
    (openSegment_symm ℝ (p 0) (p 2)) ▸ h0.symm
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact False.elim (hij rfl)
    | exact h01
    | exact h01.symm
    | exact h12
    | exact h12.symm
    | exact h20
    | exact h20.symm

private theorem tri_orientation (p : Fin 3 → Pt66) (σ : Equiv.Perm (Fin 3)) :
    atLeftTurnsPositive (realSigns p) σ ↔ 0 < twiceArea66 (p ∘ σ) := by
  have turn (i : Fin 3) :
      (turnsLeft (realSigns p) σ i = true) ↔ 0 < twiceArea66 (p ∘ σ) := by
    simp only [turnsLeft, realSigns, decide_eq_true_eq]
    change 0 < turn66 ((p ∘ σ) i) ((p ∘ σ) (next66 i)) ((p ∘ σ) (next66 (next66 i))) ↔ _
    rw [tri_turn]
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (σ.surjective.comp (finRotate 3).surjective) (0 : Fin 3)
    apply (turn i).mp
    apply h i
    rw [next_eq_rotate]
    exact congrArg Fin.val hi
  · exact fun h i _ => (turn i).mpr h

private def triGrid (w : ℕ) (hw : 1 ≤ w) : Fin 3 → Grid66 w :=
  let e : Fin 2 → Fin (w+1) := Fin.castLE (by omega)
  ![(e 0,e 0),(e 1,e 0),(e 1,e 1)]

private theorem triGrid_valid (w : ℕ) (hw : 1 ≤ w) : valid66 (triGrid w hw) = true := by
  have hx : ∀ i j : Fin 3, i.val = 0 → j.val ≠ 0 →
      (triGrid w hw i).1.val < (triGrid w hw j).1.val := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [triGrid, orient66, Fin.castLE]
  have ht : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      orient66 (triGrid w hw i) (triGrid w hw j) (triGrid w hw k) ≠ 0 := by
    intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | norm_num [triGrid, orient66, Fin.castLE]
  exact decide_eq_true ⟨hx,ht⟩

private theorem tri_minimum {p : Fin 3 → Pt66} (hp : general66 p) : isMinimum p 0 := by
  refine ⟨⟨Equiv.refl _, tri_simple hp, tri_reflex _⟩, ?_⟩
  exact fun σ hs => Nat.zero_le _

theorem triangle_scan (w : ℕ) (hw : 1 ≤ w) : scan66 3 w = 0 := by
  have hn : 3 ≤ 2+1 := by decide
  apply scan_achieves_grid_max 2 w hn
  · intro q hq
    exact ⟨Equiv.refl _, tri_simple (grid_general hn q hq)⟩
  · intro q hq σ _
    exact ⟨tri_area_ne_zero (general_reindex (grid_general hn q hq) σ), tri_orientation _ σ⟩
  · intro q hq l hm
    exact (minimum_unique hm (tri_minimum (grid_general hn q hq))).le
  · refine ⟨triGrid w hw, triGrid_valid w hw, ?_⟩
    exact tri_minimum (grid_general hn _ (triGrid_valid w hw))

theorem triangle_case : upper66 3 (value66 3) ∧ lower66 3 (value66 3) := by
  have h : value66 3 = 0 := by
    unfold value66
    apply triangle_scan
    exact Nat.succ_le_of_lt (by positivity)
  rw [h]
  exact ⟨fun p hp => ⟨Equiv.refl _, tri_simple hp, (tri_reflex _).le⟩,
    ⟨gridInReal ∘ triGrid 1 (by decide),
      grid_general (by decide) _ (triGrid_valid 1 (by decide)),
      Equiv.refl _, tri_simple (grid_general (by decide) _ (triGrid_valid 1 (by decide))),
      fun _ _ => Nat.zero_le _⟩⟩

#print axioms triangle_case

end ReflexivityWalk
