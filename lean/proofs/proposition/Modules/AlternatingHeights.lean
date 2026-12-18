import TrapezoidSums

open scoped BigOperators

namespace ReflexivityWalk

theorem alternating_pairs (m : ℕ) (f : Fin (2*m) → ℝ) :
    (∑ i, if i.val % 2 = 0 then -(f i) else f i) =
       ∑ j : Fin m, (f ⟨2*j.val+1, by omega⟩ - f ⟨2*j.val, by omega⟩) := by
  classical
  let e : (Fin m × Fin 2) ≃ Fin (2*m) := Equiv.ofBijective
    (fun (j,i) => ⟨2*j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩) (by
      constructor
      · rintro ⟨j,i⟩ ⟨k,l⟩ he
        have h := congrArg Fin.val he
        change 2*j.val+i.val = 2*k.val+l.val at h
        have hi := i.isLt
        have hl := l.isLt
        exact Prod.ext (Fin.ext (by change j.val = k.val; omega))
          (Fin.ext (by change i.val = l.val; omega))
      · intro i
        have hi := i.isLt
        exact ⟨(⟨i.val/2,by omega⟩,⟨i.val%2,by omega⟩),Fin.ext (by
          change 2*(i.val/2)+i.val%2=i.val
          omega)⟩)
  symm
  calc
    _ = ∑ p : Fin m × Fin 2,
        if (e p).val % 2 = 0 then -(f (e p)) else f (e p) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      have h0 : (e (j,0)).val % 2 = 0 := by change (2*j.val+0)%2=0; omega
      have h1 : (e (j,1)).val % 2 ≠ 0 := by change (2*j.val+1)%2≠0; omega
      rw [ite_eq_left h0, ite_eq_right h1]
      have h2 : e (j,0) = ⟨2*j.val, by omega⟩ := Fin.ext (by rfl)
      have h3 : e (j,1) = ⟨2*j.val+1, by omega⟩ := Fin.ext (by rfl)
      rw [h2,h3]
      ring
    _ = _ := Fintype.sum_equiv e _ _ fun _ => rfl

theorem alternating_heights_nonneg (m : ℕ) (f : Fin (2*m) → ℝ) (hf : Monotone f) :
    0 ≤ ∑ i, if i.val % 2 = 0 then -(f i) else f i := by
  classical
  rw [alternating_pairs]
  refine Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf ?_)
  change 2*j.val ≤ 2*j.val+1
  omega

theorem alternating_heights_pos (m : ℕ) (hm : 0 < m) (f : Fin (2*m) → ℝ)
    (hf : StrictMono f) :
    0 < ∑ i, if i.val % 2 = 0 then -(f i) else f i := by
  classical
  rw [alternating_pairs]
  let j0 : Fin m := ⟨0,hm⟩
  have hp : 0 < f ⟨2*j0.val+1, by omega⟩ - f ⟨2*j0.val, by omega⟩ :=
    sub_pos.mpr (hf (by change 2*j0.val < 2*j0.val+1; omega))
  refine hp.trans_le (Finset.single_le_sum
    (f := fun j : Fin m => f ⟨2*j.val+1, by omega⟩ - f ⟨2*j.val, by omega⟩)
    ?_ (Finset.mem_univ j0))
  intro j _
  apply sub_nonneg.mpr
  apply hf.monotone
  change 2*j.val ≤ 2*j.val+1
  omega

#print axioms alternating_heights_nonneg
#print axioms alternating_heights_pos

end ReflexivityWalk
