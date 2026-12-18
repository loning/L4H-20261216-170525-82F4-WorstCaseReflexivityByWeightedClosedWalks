import RankConstancy
import Mathlib.Topology.Order.IntermediateValue

open scoped Topology
open Filter

namespace ReflexivityWalk

noncomputable def edgeParity {n : ℕ} (p : Fin n → Pt66) (i : Fin n) (z : ℝ) : ℕ :=
  (halfBelow p i z).card % 2

theorem edgeParity_locally {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (z : ℝ) (hi : crossesLine p i z) :
    ∀ᶠ x in 𝓝 z, edgeParity p i x = edgeParity p i z := by
  classical
  by_cases h : ∃ v, (p v).1 = z
  · obtain ⟨v,rfl⟩ := h
    exact half_rank_parity_near_vertex hn p hp hxy hs i v hi
  · have hh (j : Fin n) : (p j).1 ≠ z := fun e => h ⟨j,e⟩
    exact (half_rank_regular p hs i z hi hh).mono fun x h => by rw [edgeParity,edgeParity,h]

theorem edgeParity_constant {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1)
    (hs : simple66 p) (i : Fin n) (x y : ℝ) (hx : crossesLine p i x)
    (hy : crossesLine p i y) : edgeParity p i x = edgeParity p i y := by
  let I := Set.Ioo (min (p i).1 (p (next66 i)).1) (max (p i).1 (p (next66 i)).1)
  have hi (z : ℝ) : z ∈ I ↔ crossesLine p i z := by
    dsimp [I]
    rcases le_total (p i).1 (p (next66 i)).1 with h | h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨Or.inl, fun hr => hr.elim id (fun hr => (hr.1.not_ge (hr.2.le.trans h)).elim)⟩
    · rw [min_eq_right h,max_eq_left h]
      exact ⟨Or.inr, fun hr => hr.elim (fun hr => (hr.1.not_ge (hr.2.le.trans h)).elim) id⟩
  have hcont : ContinuousOn (edgeParity p i) I := by
    intro z hz
    have h := edgeParity_locally hn p hp hxy hs i z ((hi z).mp hz)
    have hc : ContinuousAt (fun _ : ℝ => edgeParity p i z) z := continuousAt_const
    have he : (fun _ : ℝ => edgeParity p i z) =ᶠ[𝓝 z] edgeParity p i :=
      h.mono (fun _ hh => hh.symm)
    exact (hc.congr he).continuousWithinAt
  have hsub := (isPreconnected_Ioo.image _ hcont).subsingleton
  exact hsub (Set.mem_image_of_mem _ ((hi x).mpr hx)) (Set.mem_image_of_mem _ ((hi y).mpr hy))



end ReflexivityWalk
