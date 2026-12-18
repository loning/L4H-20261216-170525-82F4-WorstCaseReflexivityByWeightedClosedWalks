import OrientationWeights
import Mathlib.Data.Fin.Rev

open scoped BigOperators

namespace ReflexivityWalk

theorem rev_next {n : ℕ} (i : Fin n) :
    (next66 i).rev = (finRotate n).symm i.rev := by
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, ← next_eq_rotate]
  apply Fin.ext
  have hi := i.isLt
  simp only [next66, Fin.val_rev, Fin.val_mk]
  have hrev (k : ℕ) : n - (k+1) = n - 1 - k := by omega
  rw [hrev ((i.val+1)%n), hrev i.val]
  by_cases h : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : i.val+1 = n := by omega
    rw [he, Nat.mod_self, Nat.sub_zero]
    rw [show n-1+1=n by omega, Nat.mod_self]
    omega

theorem twiceArea_reverse {n : ℕ} (p : Fin n → Pt66) :
    twiceArea66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) = -twiceArea66 p := by
  unfold twiceArea66
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv ((Fin.revPerm : Equiv.Perm (Fin n)).trans (finRotate n).symm)
  intro i
  change turn66 (0,0) (p i.rev) (p (next66 i).rev) =
    -turn66 (0,0) (p ((finRotate n).symm i.rev))
      (p (next66 ((finRotate n).symm i.rev)))
  rw [rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  unfold turn66
  ring

theorem simple_reverse {n : ℕ} (p : Fin n → Pt66) (hp : simple66 p) :
    simple66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) := by
  intro i j hij
  let e := (Fin.revPerm : Equiv.Perm (Fin n)).trans (finRotate n).symm
  have h := hp (e i) (e j) (e.injective.ne hij)
  change Disjoint (openSegment ℝ (p i.rev) (p (next66 i).rev))
    (openSegment ℝ (p j.rev) (p (next66 j).rev))
  change Disjoint (openSegment ℝ (p ((finRotate n).symm i.rev))
      (p (next66 ((finRotate n).symm i.rev))))
    (openSegment ℝ (p ((finRotate n).symm j.rev))
      (p (next66 ((finRotate n).symm j.rev)))) at h
  rw [next_eq_rotate, next_eq_rotate, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  rw [rev_next, rev_next,
    openSegment_symm ℝ (p i.rev), openSegment_symm ℝ (p j.rev)]
  exact h

theorem reflex_reverse {n : ℕ} (p : Fin n → Pt66) :
    reflex66 (p ∘ (Fin.revPerm : Equiv.Perm (Fin n))) = reflex66 p := by
  classical
  let e := (Fin.revPerm : Equiv.Perm (Fin n)).trans
    ((finRotate n).symm.trans (finRotate n).symm)
  unfold reflex66
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv e
  intro i
  have hfirst : next66 (e i) = (next66 i).rev := by
    change next66 ((finRotate n).symm ((finRotate n).symm i.rev)) = (next66 i).rev
    rw [rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  have hsecond : next66 (next66 (e i)) = i.rev := by
    rw [hfirst, rev_next, next_eq_rotate, Equiv.apply_symm_apply]
  have hlast : (next66 (next66 i)).rev = e i := by
    rw [rev_next, rev_next]
    rfl
  have ht : turn66 (p i.rev) (p (next66 i).rev) (p (next66 (next66 i)).rev) =
      -turn66 (p (e i)) (p (next66 (e i))) (p (next66 (next66 (e i)))) := by
    rw [hsecond, hfirst, ← hlast]
    unfold turn66
    ring
  simp only [Function.comp_apply, Fin.revPerm_apply, twiceArea_reverse]
  rw [ht, neg_mul_neg]

#print axioms twiceArea_reverse
#print axioms simple_reverse
#print axioms reflex_reverse

end ReflexivityWalk

namespace ReflexivityWalk

theorem exists_positive_minimizer {n : ℕ} (p : Fin n → Pt66) (k : ℕ)
    (hnonzero : ∀ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) → twiceArea66 (p ∘ σ) ≠ 0)
    (hbest : ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k) :
    ∃ σ : Equiv.Perm (Fin n), simple66 (p ∘ σ) ∧
      0 < twiceArea66 (p ∘ σ) ∧ reflex66 (p ∘ σ) = k := by
  obtain ⟨σ, hs, hr⟩ := hbest
  rcases lt_or_gt_of_ne (hnonzero σ hs) with hn | hp
  · refine ⟨Fin.revPerm.trans σ, simple_reverse (p ∘ σ) hs, ?_, ?_⟩
    · change 0 < twiceArea66 ((p ∘ σ) ∘ Fin.revPerm)
      rw [twiceArea_reverse]
      exact neg_pos.mpr hn
    · change reflex66 ((p ∘ σ) ∘ Fin.revPerm) = k
      rw [reflex_reverse, hr]
  · exact ⟨σ,hs,hp,hr⟩

#print axioms exists_positive_minimizer

end ReflexivityWalk
