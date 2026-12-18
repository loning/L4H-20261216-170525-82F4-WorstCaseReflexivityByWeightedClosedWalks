import CyclicWeights
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

namespace ReflexivityWalk

theorem next_eq_rotate {n : ℕ} (i : Fin n) : next66 i = finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.lastCases with
    | last => rw [finRotate_last]; apply Fin.ext; simp [next66]
    | cast i =>
      rw [show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

def cyclicArcs {n : ℕ} (w : Fin n → Fin n) : Fin n → Arc66 n :=
  fun i => (w i, w (next66 i))

def compatibleWalk {n : ℕ} (w : Fin n → Arc66 n) : Prop :=
  ∀ i, (w i).2 = (w (next66 i)).1

theorem compatible_walk_eq {n : ℕ} (w : Fin n → Arc66 n) (h : compatibleWalk w) :
    w = cyclicArcs (Prod.fst ∘ w) := by
  funext i
  exact Prod.ext rfl (h i)

theorem compatible_last_surj_iff {n : ℕ} (w : Fin n → Arc66 n) (h : compatibleWalk w) :
    Function.Surjective (Prod.snd ∘ w) ↔ Function.Surjective (Prod.fst ∘ w) := by
  have he : (Prod.snd ∘ w) = (Prod.fst ∘ w) ∘ finRotate n := by
    funext i
    exact (h i).trans (congrArg (fun j => (w j).1) (next_eq_rotate i))
  rw [he]
  exact ⟨fun h2 y => let ⟨i, hi⟩ := h2 y; ⟨finRotate n i, hi⟩,
    fun h2 => h2.comp (finRotate n).surjective⟩

noncomputable def compatibleWalkEquiv (n : ℕ) :
    {w : Fin n → Arc66 n // Function.Surjective (Prod.snd ∘ w) ∧ compatibleWalk w} ≃
    Equiv.Perm (Fin n) where
  toFun w := Equiv.ofBijective (Prod.fst ∘ w.val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨(compatible_last_surj_iff w.val w.property.2).mp w.property.1, rfl⟩)
  invFun σ := ⟨cyclicArcs σ, ⟨
    by
      have h : (Prod.snd ∘ cyclicArcs σ) = σ ∘ finRotate n := by
        funext i
        exact congrArg σ (next_eq_rotate i)
      rw [h]
      exact σ.surjective.comp (finRotate n).surjective,
    fun _ => rfl⟩⟩
  left_inv w := Subtype.ext (compatible_walk_eq w.val w.property.2).symm
  right_inv σ := Equiv.ext fun _ => rfl

theorem total66_polygon_weights (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        ∏ i, step66 b s g Finset.univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) := by
  classical
  rw [total66_cyclic]
  let P (w : Fin (m + 1) → Arc66 (m + 1)) :=
    Function.Surjective (Prod.snd ∘ w) ∧ compatibleWalk w
  let weight (w : Fin (m + 1) → Arc66 (m + 1)) :=
    ∏ i, step66 b s g Finset.univ (w i) (w (next66 i))
  have hz (w : Fin (m + 1) → Arc66 (m + 1)) (h : ¬ compatibleWalk w) :
      weight w = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [step66, hi]
  calc
    _ = ∑ w : Fin (m + 1) → Arc66 (m + 1), if P w then weight w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : Function.Surjective (Prod.snd ∘ w)
      · by_cases hc : compatibleWalk w <;> simp [P, h, hc, weight, hz w]
      · simp [P, h]
    _ = ∑ w : {w // P w}, weight w.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter P) (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) weight
    _ = _ := Fintype.sum_equiv (compatibleWalkEquiv (m + 1)) _ _
      fun w => congrArg weight (compatible_walk_eq w.val w.property.2)

#print axioms total66_polygon_weights

end ReflexivityWalk
