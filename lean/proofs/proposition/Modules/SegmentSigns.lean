import Target
import Mathlib.Tactic

namespace ReflexivityWalk

def betweenPoint (a b : Pt66) (t : ℝ) : Pt66 :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)

theorem mem_segment_iff_between (a b x : Pt66) :
    x ∈ openSegment ℝ a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ betweenPoint a b t = x := by
  constructor
  · rintro ⟨u,t,hu,ht,htotal,hx⟩
    have he : u = 1 - t := by linarith
    subst u
    exact ⟨t, ht, by linarith, hx⟩
  · rintro ⟨t,ht,ht',rfl⟩
    exact ⟨1-t,t, by linarith,ht,by ring,rfl⟩

theorem turn_between (a b c d : Pt66) (t : ℝ) :
    turn66 a b (betweenPoint c d t) =
      (1-t)*turn66 a b c + t*turn66 a b d := by
  unfold turn66 betweenPoint
  ring

theorem turn_between_self (a b : Pt66) (t : ℝ) :
    turn66 a b (betweenPoint a b t) = 0 := by
  unfold turn66 betweenPoint
  ring

theorem opposite_of_weighted_zero {x y t : ℝ} (hx : x ≠ 0) (ht : 0 < t) (ht' : t < 1)
    (h : (1-t)*x + t*y = 0) : x*y < 0 := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · apply mul_neg_of_neg_of_pos hn
    by_contra! hy
    have h1 := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hn
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht.le hy
    linarith
  · apply mul_neg_of_pos_of_neg hp
    by_contra! hy
    have h1 := mul_pos (sub_pos.mpr ht') hp
    have h2 := mul_nonneg ht.le hy
    linarith

theorem ratio_between {x y : ℝ} (h : x*y < 0) :
    0 < x / (x-y) ∧ x / (x-y) < 1 := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hd : 0 < x-y := by linarith
    exact ⟨div_pos hx hd, (div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : x-y < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hx hd, (div_lt_iff_of_neg hd).mpr (by linarith)⟩

theorem intersection_iff_opposite_turns (a b c d : Pt66)
    (hab : turn66 a b c ≠ 0) (hcd : turn66 c d a ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      turn66 a b c * turn66 a b d < 0 ∧ turn66 c d a * turn66 c d b < 0 := by
  constructor
  · rintro ⟨z, hzab, hzcd⟩
    obtain ⟨u,hu,hu',he⟩ := (mem_segment_iff_between a b z).mp hzab
    obtain ⟨v,hv,hv',hf⟩ := (mem_segment_iff_between c d z).mp hzcd
    constructor
    · apply opposite_of_weighted_zero hab hv hv'
      rw [← turn_between, hf, ← he, turn_between_self]
    · apply opposite_of_weighted_zero hcd hu hu'
      rw [← turn_between, he, ← hf, turn_between_self]
  · rintro ⟨h1,h2⟩
    let u := turn66 c d a / (turn66 c d a - turn66 c d b)
    let v := turn66 a b c / (turn66 a b c - turn66 a b d)
    obtain ⟨hu,hu'⟩ := ratio_between h2
    obtain ⟨hv,hv'⟩ := ratio_between h1
    have hneq {x y : ℝ} (h : x*y < 0) : x-y ≠ 0 := by
      intro he
      have heq := sub_eq_zero.mp he
      rw [heq] at h
      exact (not_lt_of_ge (mul_self_nonneg _)) h
    have h := hneq h1
    have h' := hneq h2
    have e : betweenPoint a b u = betweenPoint c d v := by
      apply Prod.ext
      all_goals
        dsimp [betweenPoint, u, v]
        field_simp [h,h']
        unfold turn66
        ring
    refine ⟨betweenPoint a b u, (mem_segment_iff_between _ _ _).mpr ⟨u,hu,hu',rfl⟩,
      (mem_segment_iff_between _ _ _).mpr ⟨v,hv,hv',e.symm⟩⟩

#print axioms intersection_iff_opposite_turns

end ReflexivityWalk

namespace ReflexivityWalk

theorem shared_endpoint_disjoint (a b c : Pt66) (h : turn66 a b c ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a c) := by
  apply Set.disjoint_left.mpr
  intro z hzab hzac
  obtain ⟨u,_,_,hu⟩ := (mem_segment_iff_between a b z).mp hzab
  obtain ⟨v,hv,_,hvz⟩ := (mem_segment_iff_between a c z).mp hzac
  have hzero : turn66 a b a = 0 := by simp [turn66]
  have he : turn66 a b (betweenPoint a c v) = 0 := by
    rw [hvz, ← hu, turn_between_self]
  rw [turn_between, hzero, mul_zero, zero_add] at he
  exact (mul_ne_zero hv.ne' h) he

theorem nonempty_intersection_iff_signs (a b c d : Pt66)
    (h1 : turn66 a b c ≠ 0) (h2 : turn66 a b d ≠ 0)
    (h3 : turn66 c d a ≠ 0) (h4 : turn66 c d b ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      (decide (0 < turn66 a b c) : Bool) ≠ decide (0 < turn66 a b d) ∧
      (decide (0 < turn66 c d a) : Bool) ≠ decide (0 < turn66 c d b) := by
  rw [intersection_iff_opposite_turns a b c d h1 h3]
  have h {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
      x*y < 0 ↔ (decide (0 < x) : Bool) ≠ decide (0 < y) := by
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      rcases lt_or_gt_of_ne hy with hy | hy <;>
      simp [hx,hy,not_lt_of_gt, mul_neg_iff]
  rw [h h1 h2, h h3 h4]

def gridInReal {w : ℕ} (x : Grid66 w) : Pt66 := (x.1.val,x.2.val)

theorem grid_turn {w : ℕ} (a b c : Grid66 w) :
    turn66 (gridInReal a) (gridInReal b) (gridInReal c) = (orient66 a b c : ℝ) := by
  unfold turn66 gridInReal orient66
  push_cast
  rfl

theorem grid_turn_decide {n w : ℕ} (p : Fin n → Grid66 w) (i j k : Fin n) :
    signs66 p i j k = decide (0 < turn66 (gridInReal (p i)) (gridInReal (p j))
      (gridInReal (p k))) := by
  simp [signs66, grid_turn]

end ReflexivityWalk
