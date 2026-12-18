import WalkExpansion

open scoped BigOperators

namespace ReflexivityWalk

def middleVertices {n : ℕ} : (m : ℕ) → Arc66 n → (Fin m → Arc66 n) → Finset (Fin n)
  | 0, e, _ => {e.2}
  | m + 1, e, w => insert e.2 (middleVertices m (w 0) (Fin.tail w))

theorem step_guard {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n))
    (A : Finset (Fin n)) (e f : Arc66 n) :
    step66 b s g A e f = if e.2 ∈ A then step66 b s g Finset.univ e f else 0 := by
  unfold step66
  simp only [Matrix.of_apply, Finset.mem_univ, and_true]
  by_cases h : e.2 ∈ A <;> simp [h]

theorem pathProduct_guard {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n))
    (A : Finset (Fin n)) (m : ℕ) (i j : Arc66 n) (w : Fin m → Arc66 n) :
    pathProduct (step66 b s g A) j m i w =
      if middleVertices m i w ⊆ A then pathProduct (step66 b s g Finset.univ) j m i w
      else 0 := by
  induction m generalizing i with
  | zero => simpa [pathProduct, middleVertices] using step_guard b s g A i j
  | succ m ih =>
    rw [pathProduct, pathProduct, middleVertices, step_guard b s g A, ih]
    simp only [Finset.insert_subset_iff]
    by_cases h : i.2 ∈ A <;>
      by_cases hw : middleVertices m (w 0) (Fin.tail w) ⊆ A <;> simp [h, hw]

theorem total66_surviving_walks (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)),
        if middleVertices m w.1 w.2 = Finset.univ then
          pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2
        else 0 := by
  have expand (A : Finset (Fin (m + 1))) :
      Matrix.trace (step66 b s g A ^ (m + 1)) =
        ∑ w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)),
          if middleVertices m w.1 w.2 ⊆ A then
            pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, pow_apply_sum_path]
    rw [Fintype.sum_prod_type (fun w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)) =>
      if middleVertices m w.1 w.2 ⊆ A then
        pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2 else 0)]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun w _ => pathProduct_guard b s g A m i i w)
  unfold total66
  simp only [Finset.powerset_univ, expand]
  simpa only [Fintype.card_fin] using
    (alternating_walk_sum (fun w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)) =>
      middleVertices m w.1 w.2) (fun w => pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2))

#print axioms total66_surviving_walks

end ReflexivityWalk
