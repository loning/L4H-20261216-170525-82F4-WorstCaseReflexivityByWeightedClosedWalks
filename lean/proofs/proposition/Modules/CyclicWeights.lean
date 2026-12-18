import SurvivingWalks

open scoped BigOperators

namespace ReflexivityWalk

private theorem next_castSucc (m : ℕ) (i : Fin m) :
    next66 i.castSucc = i.succ := by
  apply Fin.ext
  change (i.val + 1) % (m + 1) = i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem next_last (m : ℕ) : next66 (Fin.last m) = 0 := by
  apply Fin.ext
  simp [next66]

theorem pathProduct_cyclic {α R : Type*} [CommMonoid R] (M : Matrix α α R)
    (m : ℕ) (w : Fin (m + 1) → α) :
    pathProduct M (w 0) m (w 0) (Fin.tail w) = ∏ i, M (w i) (w (next66 i)) := by
  have linear (k : ℕ) (v : Fin (k+1) → α) (j : α) :
      pathProduct M j k (v 0) (Fin.tail v) =
        (∏ i : Fin k, M (v i.castSucc) (v i.succ)) * M (v (Fin.last k)) j := by
    induction k generalizing j with
    | zero => simp [pathProduct]
    | succ k ih =>
      rw [pathProduct]
      change M (v 0) (v (0 : Fin (k+1)).succ) *
        pathProduct M j k ((Fin.tail v) 0) (Fin.tail (Fin.tail v)) = _
      rw [ih, Fin.prod_univ_succ]
      simp only [Fin.tail, ← Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]
      ac_rfl
  rw [linear]
  rw [Fin.prod_univ_castSucc]
  simp only [next_castSucc, next_last]

theorem middleVertices_image {n : ℕ} (m : ℕ) (w : Fin (m + 1) → Arc66 n) :
    middleVertices m (w 0) (Fin.tail w) = Finset.univ.image (Prod.snd ∘ w) := by
  induction m with
  | zero => ext v; simp [middleVertices]
  | succ m ih =>
    rw [middleVertices]
    change insert (w 0).2 (middleVertices m ((Fin.tail w) 0) (Fin.tail (Fin.tail w))) = _
    rw [ih]
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro (h | ⟨k, hk⟩)
      · exact ⟨0, h.symm⟩
      · exact ⟨k.succ, hk⟩
    · rintro ⟨k, hk⟩
      cases k using Fin.cases with
      | zero => exact Or.inl hk.symm
      | succ j => exact Or.inr ⟨j, hk⟩

theorem total66_cyclic (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ w : Fin (m + 1) → Arc66 (m + 1),
        if Function.Surjective (Prod.snd ∘ w) then
          ∏ i, step66 b s g Finset.univ (w i) (w (next66 i))
        else 0 := by
  classical
  rw [total66_surviving_walks]
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Arc66 (m+1)))
  rintro ⟨i, tail⟩
  let w : Fin (m + 1) → Arc66 (m + 1) := Fin.cons i tail
  change (if middleVertices m i tail = Finset.univ then
        pathProduct (step66 b s g Finset.univ) i m i tail else 0) =
    if Function.Surjective (Prod.snd ∘ w) then
      ∏ j, step66 b s g Finset.univ (w j) (w (next66 j)) else 0
  have h0 : w 0 = i := rfl
  have ht : Fin.tail w = tail := by
    unfold w
    exact @Fin.tail_cons m (fun _ => Arc66 (m + 1)) i tail
  have hu : middleVertices m i tail = Finset.univ ↔ Function.Surjective (Prod.snd ∘ w) := by
    rw [← ht, ← h0, middleVertices_image]
    simp [Finset.eq_univ_iff_forall, Function.Surjective]
  simp only [hu, ← pathProduct_cyclic, h0, ht]

#print axioms total66_cyclic

end ReflexivityWalk
