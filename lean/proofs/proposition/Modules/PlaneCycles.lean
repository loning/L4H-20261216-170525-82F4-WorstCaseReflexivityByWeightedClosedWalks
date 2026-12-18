import RadixWeights
import SegmentSigns

open scoped BigOperators

namespace ReflexivityWalk

open Finset

noncomputable def realSigns {n : ℕ} (p : Fin n → Pt66) : Signs66 n :=
  fun i j k => decide (0 < turn66 (p i) (p j) (p k))

theorem gridInReal_signs {n w : ℕ} (p : Fin n → Grid66 w) :
    realSigns (gridInReal ∘ p) = signs66 p := by
  funext i j k
  exact (grid_turn_decide p i j k).symm

theorem arc_disjoint_of_plane {n : ℕ} (p : Fin n → Pt66) (hp : general66 p)
    (g : Finset (Arc66 n)) (hg : plane66 (realSigns p) g = true)
    {a b : Arc66 n} (ha : a ∈ g) (hb : b ∈ g) (hne : a ≠ b)
    (hrev : a ≠ (b.2,b.1)) :
    Disjoint (openSegment ℝ (p a.1) (p a.2)) (openSegment ℝ (p b.1) (p b.2)) := by
  simp only [plane66, Bool.and_eq_true, decide_eq_true_eq] at hg
  have hna := (hg.1 a ha).1
  have hnb := (hg.1 b hb).1
  by_cases h11 : a.1 = b.1
  · have h22 : a.2 ≠ b.2 := fun h => hne (Prod.ext h11 h)
    rw [← h11]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna (h11 ▸ hnb) h22)
  by_cases h12 : a.1 = b.2
  · have h21 : a.2 ≠ b.1 := fun h => hrev (Prod.ext h12 h)
    rw [openSegment_symm ℝ (p b.1), ← h12]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna (h12 ▸ hnb.symm) h21)
  by_cases h21 : a.2 = b.1
  · rw [openSegment_symm ℝ (p a.1), ← h21]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna.symm (h21 ▸ hnb) h12)
  by_cases h22 : a.2 = b.2
  · rw [openSegment_symm ℝ (p a.1), openSegment_symm ℝ (p b.1), ← h22]
    exact shared_endpoint_disjoint _ _ _ (hp.2 _ _ _ hna.symm (h22 ▸ hnb.symm) h11)
  have hsign := hg.2 a b
  simp only [ha, hb, h11, h12, h21, h22, not_true_eq_false, false_or] at hsign
  refine Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp ?_)
  rw [nonempty_intersection_iff_signs _ _ _ _
    (hp.2 _ _ _ hna h11 h21) (hp.2 _ _ _ hna h12 h22)
    (hp.2 _ _ _ hnb (Ne.symm h11) (Ne.symm h12)) (hp.2 _ _ _ hnb (Ne.symm h21) (Ne.symm h22))]
  exact fun h => hsign.elim h.1 h.2

theorem next_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : next66 i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change (i.val + 1) % n = i.val at hv
  have hi := i.isLt
  by_cases hl : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hl] at hv
    omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv
    omega

theorem next_next_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : next66 (next66 i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change ((i.val + 1) % n + 1) % n = i.val at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at hv
      omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
    omega

theorem simple_of_plane_arcs {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66)
    (hp : general66 p) (g : Finset (Arc66 n)) (hg : plane66 (realSigns p) g = true)
    (σ : Equiv.Perm (Fin n)) (hm : ∀ i, cyclicArcs σ i ∈ g) : simple66 (p ∘ σ) := by
  intro i j hij
  have hne : cyclicArcs σ i ≠ cyclicArcs σ j :=
    fun he => hij (σ.injective (congrArg Prod.fst he))
  have hrev : cyclicArcs σ i ≠ ((cyclicArcs σ j).2,(cyclicArcs σ j).1) := by
    intro h
    have h1 : i = next66 j := σ.injective (congrArg Prod.fst h)
    have h2 : next66 i = j := σ.injective (congrArg Prod.snd h)
    exact next_next_ne_self hn j (h1 ▸ h2)
  exact arc_disjoint_of_plane p hp g hg (hm i) (hm j) hne hrev

#print axioms simple_of_plane_arcs

end ReflexivityWalk
