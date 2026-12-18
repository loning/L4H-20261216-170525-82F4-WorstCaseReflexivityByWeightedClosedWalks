import SlabArea

open scoped BigOperators

namespace ReflexivityWalk

open Finset

/-- One event can remove or insert a pair, or replace one crossing by one
crossing. The unchanged crossings keep the parity of their ranks. -/
theorem rank_parity_at_event {ι : Type*} [DecidableEq ι] (old new keep : Finset ι)
    (inEdge outEdge : ι) (hie : inEdge ≠ outEdge)
    (hnin : inEdge ∉ keep) (hnout : outEdge ∉ keep)
    (hshape :
      (old = keep ∧ new = insert inEdge (insert outEdge keep)) ∨
      (old = insert inEdge (insert outEdge keep) ∧ new = keep) ∨
      (old = insert inEdge keep ∧ new = insert outEdge keep) ∨
      (old = insert outEdge keep ∧ new = insert inEdge keep) ∨
      (old = keep ∧ new = keep)) :
    old.card % 2 = new.card % 2 := by
  have hpair : (insert inEdge (insert outEdge keep)).card = keep.card + 2 := by
    rw [card_insert_of_notMem (by simp [hie, hnin]), card_insert_of_notMem hnout]
  have hsingle_in := card_insert_of_notMem hnin
  have hsingle_out := card_insert_of_notMem hnout
  rcases hshape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-- This is the count of crossings below a given edge. Local geometric
comparisons decide which incident edges lie in its filter. -/
theorem rank_parity_of_local_counts {ι : Type*} [DecidableEq ι]
    (old new keep : Finset ι) (inEdge outEdge : ι) (hie : inEdge ≠ outEdge)
    (hkeepOld : (old.erase inEdge).erase outEdge = keep)
    (hkeepNew : (new.erase inEdge).erase outEdge = keep)
    (hcount : ((if inEdge ∈ old then 1 else 0) + (if outEdge ∈ old then 1 else 0)) % 2 =
      ((if inEdge ∈ new then 1 else 0) + (if outEdge ∈ new then 1 else 0)) % 2) :
    old.card % 2 = new.card % 2 := by
  have hdecomp (s : Finset ι) (hs : (s.erase inEdge).erase outEdge = keep) :
      s.card = keep.card + (if inEdge ∈ s then 1 else 0) +
        (if outEdge ∈ s then 1 else 0) := by
    have ho : outEdge ∈ s.erase inEdge ↔ outEdge ∈ s := by simp [Ne.symm hie]
    have hkeep := congrArg Finset.card hs
    simp only [Finset.card_erase_eq_ite, ho] at hkeep
    by_cases h1 : inEdge ∈ s
    · have hs1 := card_pos.mpr ⟨inEdge,h1⟩
      by_cases h2 : outEdge ∈ s
      · have hs2 : 0 < (s.erase inEdge).card := card_pos.mpr ⟨outEdge,ho.mpr h2⟩
        rw [card_erase_of_mem h1] at hs2
        simp only [ite_eq_left h1, ite_eq_left h2] at hkeep ⊢
        omega
      · simp only [ite_eq_left h1, ite_eq_right h2] at hkeep ⊢
        omega
    · by_cases h2 : outEdge ∈ s
      · have hs2 := card_pos.mpr ⟨outEdge,h2⟩
        simp only [ite_eq_right h1, ite_eq_left h2] at hkeep ⊢
        omega
      · simp only [ite_eq_right h1, ite_eq_right h2, add_zero] at hkeep ⊢
        exact hkeep
  rw [hdecomp _ hkeepOld, hdecomp _ hkeepNew]
  omega

#print axioms rank_parity_at_event
#print axioms rank_parity_of_local_counts

end ReflexivityWalk
