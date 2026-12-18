import IncidentCuts
import Slopes

open scoped BigOperators Topology
open Filter

namespace ReflexivityWalk

theorem edgeAt_sub_at_vertex {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    (x : ℝ) :
    edgeAt p (before v) x - edgeAt p v x =
      (x - (p v).1) * (raySlope (p v) (p (before v)) - raySlope (p v) (p (next66 v))) := by
  unfold edgeAt
  rw [next_before, edgeHeight_symm _ _ hin]
  unfold edgeHeight raySlope
  ring

theorem slope_delta_ne {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Pt66) (hp : general66 p)
    (hx : Function.Injective fun i => (p i).1) (v : Fin n) :
    raySlope (p v) (p (before v)) ≠ raySlope (p v) (p (next66 v)) := by
  have hb : before v ≠ v := fun h => next_ne_self (by omega) v (by
    have hh := next_before v
    rwa [h] at hh)
  have hnext := next_ne_self (by omega : 2 ≤ n) v
  have hdiff : before v ≠ next66 v := fun h => next_next_ne_self hn v (by
    have hh := next_before v
    rwa [h] at hh)
  intro he
  apply hp.2 v (before v) (next66 v) hb.symm hnext.symm hdiff
  unfold turn66
  unfold raySlope at he
  have h1 := sub_ne_zero.mpr (hx.ne hb)
  have h2 := sub_ne_zero.mpr (hx.ne hnext)
  field_simp [h1,h2] at he
  nlinarith only [he]

theorem incident_order_right {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    {x : ℝ} (hx : (p v).1 < x) :
    edgeAt p (before v) x < edgeAt p v x ↔
      raySlope (p v) (p (before v)) < raySlope (p v) (p (next66 v)) := by
  rw [← sub_neg, edgeAt_sub_at_vertex p v hin, mul_neg_iff]
  have he := sub_pos.mpr hx
  simp [he, he.not_gt, sub_neg]

theorem incident_order_left {n : ℕ} (p : Fin n → Pt66) (v : Fin n)
    (hin : (p (before v)).1 ≠ (p v).1)
    {x : ℝ} (hx : x < (p v).1) :
    edgeAt p (before v) x < edgeAt p v x ↔
      raySlope (p v) (p (next66 v)) < raySlope (p v) (p (before v)) := by
  rw [← sub_neg, edgeAt_sub_at_vertex p v hin, mul_neg_iff]
  have he := sub_neg.mpr hx
  simp [he, he.not_gt, sub_pos]

#print axioms incident_order_left
#print axioms incident_order_right

end ReflexivityWalk
