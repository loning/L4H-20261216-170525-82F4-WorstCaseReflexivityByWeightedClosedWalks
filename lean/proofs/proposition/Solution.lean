import Target
import EffectiveRadius

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 2 ≤ m := by omega
  exact ReflexivityWalk.grid_case_of_geometry m _ hm (Nat.succ_le_of_lt (by positivity))
    (ReflexivityWalk.orientationLaw_proved m hm)
    (ReflexivityWalk.bounded_from_weak_effective m _ (ReflexivityWalk.weak_effective_proved m hm))
