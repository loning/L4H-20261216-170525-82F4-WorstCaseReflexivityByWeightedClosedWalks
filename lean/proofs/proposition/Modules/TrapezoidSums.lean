import SweepParity

open scoped BigOperators

namespace ReflexivityWalk

noncomputable def trap (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (y-x)*(f x+f y)

theorem edge_trap_add (a b : Pt66) (x y z : ℝ) :
    trap (edgeHeight a b) x y + trap (edgeHeight a b) y z =
      trap (edgeHeight a b) x z := by
  unfold trap edgeHeight
  ring

theorem trap_telescope {α : Type*} (T : α → α → ℝ)
    (hT : ∀ x y z, T x y + T y z = T x z)
    (m : ℕ) (x : Fin (m+1) → α) :
    (∑ j : Fin m, T (x j.castSucc) (x j.succ)) = T (x 0) (x (Fin.last m)) := by
  induction m with
  | zero =>
    have h := hT (x 0) (x 0) (x 0)
    have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
    simp [h0]
    linarith
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    let xs : Fin (m+1) → α := fun j => x j.castSucc
    have hx := ih xs
    simp only [xs, Fin.castSucc_zero] at hx
    have he (i : Fin m) : i.castSucc.succ = i.succ.castSucc := by
      apply Fin.ext
      rfl
    have hsum : (∑ i : Fin m, T (x i.castSucc.castSucc) (x i.castSucc.succ)) =
        T (x 0) (x (Fin.last m).castSucc) := by
      calc
        _ = ∑ i : Fin m, T (x i.castSucc.castSucc) (x i.succ.castSucc) :=
          Finset.sum_congr rfl fun i _ => congrArg (T (x i.castSucc.castSucc) ∘ x) (he i)
        _ = _ := hx
    rw [hsum]
    exact hT _ _ _

theorem edge_trapezoid_rewrite (a b : Pt66) (h : a.1 ≠ b.1) :
    trap (edgeHeight a b) a.1 b.1 =
      b.1*b.2-a.1*a.2-turn66 (0,0) a b := by
  unfold trap
  rw [edgeHeight_first, edgeHeight_last a b h]
  unfold turn66
  ring

theorem area_sum_trap {n : ℕ} (p : Fin n → Pt66) (h : ∀ i, (p i).1 ≠ (p (next66 i)).1) :
    twiceArea66 p =
      -(∑ i, trap (edgeHeight (p i) (p (next66 i))) (p i).1 (p (next66 i)).1) := by
  have hcancel : (∑ i, (p (next66 i)).1*(p (next66 i)).2) =
      ∑ i, (p i).1*(p i).2 := by
    apply Fintype.sum_equiv (finRotate n)
    intro i
    rw [next_eq_rotate]
  rw [twiceArea66]
  simp_rw [edge_trapezoid_rewrite _ _ (h _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hcancel, sub_self, zero_sub, neg_neg]

#print axioms area_sum_trap

end ReflexivityWalk
