import SlabRanks

open scoped BigOperators
open Finset

namespace ReflexivityWalk

private theorem span_slab_iff {m : ℕ} (X : Fin (m+1) → ℝ) (hX : StrictMono X)
    (j : Fin m) (a b : Fin (m+1)) :
    X a < (X j.castSucc + X j.succ)/2 ∧ (X j.castSucc + X j.succ)/2 < X b ↔
      X a ≤ X j.castSucc ∧ X j.succ ≤ X b := by
  have h := hX j.castSucc_lt_succ
  have h1 : X j.castSucc < (X j.castSucc + X j.succ)/2 := by linarith
  have h2 : (X j.castSucc + X j.succ)/2 < X j.succ := by linarith
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨le_of_not_gt (fun ht => no_gridpoint_between hX j a ⟨ht,ha.trans h2⟩),
      le_of_not_gt (fun ht => no_gridpoint_between hX j b ⟨h1.trans hb,ht⟩)⟩
  · exact fun h => ⟨h.1.trans_lt h1,h2.trans_le h.2⟩

private theorem height_average_strict {n : ℕ} (p : Fin n → Pt66) (a b : ℝ) {i j : Fin n}
    (hm : edgeAt p i ((a+b)/2) < edgeAt p j ((a+b)/2)) :
    edgeAt p i a + edgeAt p i b < edgeAt p j a + edgeAt p j b := by
  rw [show (a+b)/2 = (1-(1/2:ℝ))*a+(1/2:ℝ)*b by ring] at hm
  simp only [edgeAt, height_interpolate] at hm ⊢
  linarith

noncomputable def areaDirection {m : ℕ} (p : Fin (m+1) → Pt66) : ℝ :=
  if sideParity p 0 = 0 then 1 else -1

theorem slab_sign {m : ℕ} (hm : 2 ≤ m) (p : Fin (m+1) → Pt66)
    (hp : general66 p) (hxy : Function.Injective fun j => (p j).1) (hs : simple66 p)
    (X : Fin (m+1) → ℝ) (hX : StrictMono X) (covers : ∀ i, ∃ j, X j = (p i).1)
    (j : Fin m) :
    let a := X j.castSucc
    let b := X j.succ
    let mid := (a+b)/2
    (0 ≤ areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) ∧
      ((slabEdges p mid).Nonempty → 0 < areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) := by
  classical
  let a := X j.castSucc
  let b := X j.succ
  let mid := (a+b)/2
  change (0 ≤ areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b) ∧
    ((slabEdges p mid).Nonempty → 0 < areaDirection p * ∑ i, slabTerm (p i) (p (next66 i)) a b)
  have hab : a < b := hX j.castSucc_lt_succ
  have hx (i : Fin (m+1)) : (p i).1 ≠ mid := by
    obtain ⟨k,hk⟩ := covers i
    rw [← hk]
    intro h
    exact no_gridpoint_between hX j k ⟨by change a < X k; rw [h]; dsimp [mid]; linarith,
      by change X k < b; rw [h]; dsimp [mid]; linarith⟩
  have span (u v : Fin (m+1)) :
      ((p u).1 < mid ∧ mid < (p v).1) ↔ ((p u).1 ≤ a ∧ b ≤ (p v).1) := by
    obtain ⟨k,hk⟩ := covers u
    obtain ⟨l,hl⟩ := covers v
    rw [← hk,← hl]
    exact span_slab_iff X hX j k l
  have term_zero (i) (hi : ¬crossesLine p i mid) :
      slabTerm (p i) (p (next66 i)) a b = 0 := by
    unfold slabTerm
    rw [ite_eq_right (fun h => hi (Or.inl ((span _ _).mpr h))),
      ite_eq_right (fun h => hi (Or.inr ((span _ _).mpr h)))]
  obtain ⟨e,he⟩ := slab_sort p hs mid
  let k := (slabEdges p mid).card
  have hEven : Even k := section_intersects_even p mid hx
  obtain ⟨t,ht⟩ := hEven
  have ht' : 2*t = k := by omega
  let ei : Fin (2*t) ≃ slabEdges p mid := (finCongr ht').trans e
  have eiMono : StrictMono fun j => edgeAt p (ei j).val mid := by
    intro i j h
    exact he (by exact h)
  let f (j : Fin (2*t)) : ℝ :=
    edgeAt p (ei j).val a + edgeAt p (ei j).val b
  have fmono : StrictMono f := fun i j h => height_average_strict p a b (eiMono h)
  have hsum :
      (∑ i, slabTerm (p i) (p (next66 i)) a b) =
        areaDirection p * ((b-a) * ∑ j, if j.val % 2 = 0 then -(f j) else f j) := by
    have restrict :
        (∑ i, slabTerm (p i) (p (next66 i)) a b) =
          ∑ v : slabEdges p mid, slabTerm (p v.val) (p (next66 v.val)) a b := by
      have hh := Finset.sum_filter (s := (univ : Finset (Fin (m+1)))) (p := fun i => crossesLine p i mid)
        (f := fun i => slabTerm (p i) (p (next66 i)) a b)
      rw [show (univ.filter fun i => crossesLine p i mid) = slabEdges p mid from rfl] at hh
      have hsub : (∑ i ∈ slabEdges p mid, slabTerm (p i) (p (next66 i)) a b) =
          ∑ i : slabEdges p mid, slabTerm (p i.val) (p (next66 i.val)) a b :=
        Finset.sum_subtype (slabEdges p mid)
        (fun i => Iff.rfl : ∀ i : Fin (m+1), i ∈ slabEdges p mid ↔ i ∈ slabEdges p mid)
        (fun i => slabTerm (p i) (p (next66 i)) a b)
      rw [← hsub]
      refine Eq.trans ?_ hh.symm
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · rfl
      · exact term_zero i h
    rw [restrict, Finset.mul_sum, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv ei
    intro l
    symm
    let i := (ei l).val
    have hi : crossesLine p i mid := (Finset.mem_filter.mp (ei l).property).2
    have hr :
        edgeParity p i mid = l.val % 2 := by
      exact slab_rank p mid hx e he ((finCongr ht') l)
    have hpar := sideParity_constant hm p hp hxy hs i
    have hs2 : sideParity p 0 < 2 := Nat.mod_lt _ (by decide)
    rw [sideParity_at_cut (by omega) p hp hxy hs i mid hi, hr] at hpar
    change slabTerm (p i) (p (next66 i)) a b =
      areaDirection p * ((b-a) * (if l.val%2 = 0 then -(edgeAt p i a + edgeAt p i b)
        else (edgeAt p i a + edgeAt p i b)))
    have hleft : l.val % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases hi with hi | hi
    · have hdir : (p i).1 < (p (next66 i)).1 := hi.1.trans hi.2
      rw [ite_eq_left hdir, add_zero] at hpar
      rw [slabTerm, ite_eq_left ((span _ _).mp hi)]
      by_cases hzero : l.val % 2 = 0
      · rw [ite_eq_left hzero, areaDirection, ite_eq_left (hpar.symm.trans (by omega))]
        unfold trap edgeAt
        ring
      · have hz : sideParity p 0 ≠ 0 := by omega
        rw [ite_eq_right hzero, areaDirection, ite_eq_right hz]
        unfold trap edgeAt
        ring
    · have hdir : ¬ (p i).1 < (p (next66 i)).1 := (hi.1.trans hi.2).not_gt
      rw [ite_eq_right hdir] at hpar
      have hno : ¬ ((p i).1 ≤ a ∧ b ≤ (p (next66 i)).1) :=
        fun h => hdir (h.1.trans_lt (hab.trans_le h.2))
      rw [slabTerm, ite_eq_right hno, ite_eq_left ((span _ _).mp hi)]
      by_cases hzero : l.val % 2 = 0
      · have hz : sideParity p 0 ≠ 0 := by omega
        rw [ite_eq_left hzero, areaDirection, ite_eq_right hz]
        unfold trap edgeAt
        ring
      · have hz : sideParity p 0 = 0 := by omega
        rw [ite_eq_right hzero, areaDirection, ite_eq_left hz]
        unfold trap edgeAt
        ring

  have hdir : areaDirection p * areaDirection p = 1 := by
    unfold areaDirection
    split_ifs <;> norm_num
  rw [hsum, ← mul_assoc, hdir, one_mul]
  refine ⟨mul_nonneg (sub_nonneg.mpr hab.le) (alternating_heights_nonneg t f fmono.monotone),?_⟩
  intro h
  have hk : 0 < k := Finset.card_pos.mpr h
  exact mul_pos (sub_pos.mpr hab) (alternating_heights_pos t (by omega) f fmono)

#print axioms slab_sign

end ReflexivityWalk
