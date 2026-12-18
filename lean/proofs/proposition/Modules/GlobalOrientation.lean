import NeighborOrientations

open scoped BigOperators Topology
open Filter Finset

namespace ReflexivityWalk

noncomputable def edgeMidpointX {n : ℕ} (p : Fin n → Pt66) (i : Fin n) : ℝ :=
  ((p i).1 + (p (next66 i)).1) / 2

theorem edgeMidpoint_spans {n : ℕ} (p : Fin n → Pt66)
    (hxy : Function.Injective fun j => (p j).1) (hn : 2 ≤ n) (i : Fin n) :
    crossesLine p i (edgeMidpointX p i) := by
  have h := hxy.ne (next_ne_self hn i).symm
  unfold edgeMidpointX
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

noncomputable def sideParity {n : ℕ} (p : Fin n → Pt66) (i : Fin n) : ℕ :=
  (edgeParity p i (edgeMidpointX p i) + if (p i).1 < (p (next66 i)).1 then 0 else 1) % 2

theorem sideParity_next {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) :
    sideParity p i = sideParity p (next66 i) := by
  have hh := oriented_parity_at_neighbors hn p hp hxy hs (next66 i)
    (edgeMidpointX p (before (next66 i))) (edgeMidpointX p (next66 i))
    (edgeMidpoint_spans p hxy (by omega) _) (edgeMidpoint_spans p hxy (by omega) _)
  unfold sideParity
  simpa only [before_next] using hh

theorem sideParity_constant {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin (m+1)) :
    sideParity p i = sideParity p 0 := by
  have each (k : ℕ) (hk : k < m+1) : sideParity p ⟨k,hk⟩ = sideParity p 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hl : k < m+1 := by omega
      have hstep : next66 (⟨k,hl⟩ : Fin (m+1)) = ⟨k+1,hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      simpa only [hstep, ih hl] using (sideParity_next (by omega) p hp hxy hs ⟨k,hl⟩).symm
  exact each i.val i.isLt

theorem sideParity_at_cut {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (x : ℝ) (hx : crossesLine p i x) :
    sideParity p i = (edgeParity p i x + if (p i).1 < (p (next66 i)).1 then 0 else 1) % 2 := by
  unfold sideParity
  rw [edgeParity_constant hn p hp hxy hs i _ x (edgeMidpoint_spans p hxy (by omega) i) hx]

#print axioms sideParity_constant

end ReflexivityWalk
