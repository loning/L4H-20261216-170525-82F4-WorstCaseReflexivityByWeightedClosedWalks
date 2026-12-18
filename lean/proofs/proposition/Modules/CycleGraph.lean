import PlaneCycles

namespace ReflexivityWalk

open Finset

def reverseArc {n : ℕ} (e : Arc66 n) : Arc66 n := (e.2,e.1)

def cycleGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Arc66 n) :=
  univ.image (cyclicArcs σ) ∪ univ.image (reverseArc ∘ cyclicArcs σ)

theorem mem_cycleGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cyclicArcs σ i ∈ cycleGraph σ := by
  unfold cycleGraph
  exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem mem_cycleGraph_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Arc66 n) :
    e ∈ cycleGraph σ ↔
      (∃ i, cyclicArcs σ i = e) ∨ (∃ i, reverseArc (cyclicArcs σ i) = e) := by
  simp only [cycleGraph, mem_union, mem_image, mem_univ, true_and, Function.comp_apply]

theorem arc_disjoint_of_simple {n : ℕ} (p : Fin n → Pt66)
    (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ))
    {a b : Arc66 n} (ha : a ∈ cycleGraph σ) (hb : b ∈ cycleGraph σ)
    (h : a.1 ≠ b.1) :
    Disjoint (openSegment ℝ (p a.1) (p a.2)) (openSegment ℝ (p b.1) (p b.2)) ∨
      a.2 = b.1 ∨ a.1 = b.2 := by
  rcases (mem_cycleGraph_iff σ a).mp ha with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases (mem_cycleGraph_iff σ b).mp hb with ⟨j,rfl⟩ | ⟨j,rfl⟩
  all_goals
    by_cases hident : i = j
    · subst j
      first | exact False.elim (h rfl) | exact Or.inr (Or.inl rfl)
    · left
      have hj : Disjoint (openSegment ℝ (p (σ i)) (p (σ (next66 i))))
          (openSegment ℝ (p (σ j)) (p (σ (next66 j)))) :=
        hs i j hident
      first
      | exact hj
      | exact (openSegment_symm ℝ (p (σ j)) (p (σ (next66 j)))) ▸ hj
      | exact (openSegment_symm ℝ (p (σ i)) (p (σ (next66 i)))) ▸ hj
      | exact (openSegment_symm ℝ (p (σ i)) (p (σ (next66 i)))) ▸
          (openSegment_symm ℝ (p (σ j)) (p (σ (next66 j)))) ▸ hj

theorem plane_cycleGraph {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (σ : Equiv.Perm (Fin n)) (hs : simple66 (p ∘ σ)) :
    plane66 (realSigns p) (cycleGraph σ) = true := by
  simp only [plane66, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro e he
    rcases (mem_cycleGraph_iff σ e).mp he with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨fun h => next_ne_self (by omega) i (σ.injective h.symm),
        (mem_cycleGraph_iff σ _).mpr (Or.inr ⟨i,rfl⟩)⟩
    · exact ⟨fun h => next_ne_self (by omega) i (σ.injective h),
        mem_cycleGraph σ i⟩
  · intro a b
    by_cases ha : a ∈ cycleGraph σ
    · by_cases hb : b ∈ cycleGraph σ
      · simp only [ha,hb,not_true_eq_false,false_or]
        by_cases h11 : a.1 = b.1
        · exact Or.inl h11
        by_cases h12 : a.1 = b.2
        · exact Or.inr (Or.inl h12)
        by_cases h21 : a.2 = b.1
        · exact Or.inr (Or.inr (Or.inl h21))
        by_cases h22 : a.2 = b.2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h22)))
        simp only [h11,h12,h21,h22,false_or]
        have hna : a.1 ≠ a.2 := by
          rcases (mem_cycleGraph_iff σ a).mp ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
          · exact fun h => next_ne_self (by omega) i (σ.injective h.symm)
          · exact fun h => next_ne_self (by omega) i (σ.injective h)
        have hnb : b.1 ≠ b.2 := by
          rcases (mem_cycleGraph_iff σ b).mp hb with ⟨i,rfl⟩ | ⟨i,rfl⟩
          · exact fun h => next_ne_self (by omega) i (σ.injective h.symm)
          · exact fun h => next_ne_self (by omega) i (σ.injective h)
        have hd := (arc_disjoint_of_simple p σ hs ha hb h11).resolve_right
          (fun hv => hv.elim h21 h12)
        have he : ¬ (openSegment ℝ (p a.1) (p a.2) ∩
            openSegment ℝ (p b.1) (p b.2)).Nonempty :=
          Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hd)
        rw [nonempty_intersection_iff_signs _ _ _ _
          (hp.2 _ _ _ hna h11 h21) (hp.2 _ _ _ hna h12 h22)
          (hp.2 _ _ _ hnb (Ne.symm h11) (Ne.symm h12))
          (hp.2 _ _ _ hnb (Ne.symm h21) (Ne.symm h22))] at he
        simpa only [realSigns, not_and_or, not_not] using he
      · exact Or.inr (Or.inl hb)
    · exact Or.inl ha

#print axioms plane_cycleGraph

end ReflexivityWalk
