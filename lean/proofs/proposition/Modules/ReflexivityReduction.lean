import EffectiveReduction
import OrientationLaw

namespace ReflexivityWalk

theorem frozen_from_effective_bound
    (effective : ∀ m, 2 ≤ m → strictEffectiveBound m (2 ^ (2 ^ (80*(m+1))))) :
    wishpool_target_prop :=
  frozen_from_orientation_and_strict_bound orientationLaw_proved effective

#print axioms frozen_from_effective_bound

end ReflexivityWalk
