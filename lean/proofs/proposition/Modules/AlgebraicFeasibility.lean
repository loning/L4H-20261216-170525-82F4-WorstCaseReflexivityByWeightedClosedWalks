import StationaryTail
import PolynomialLimit

namespace ReflexivityWalk

open scoped BigOperators Polynomial Topology
open MvPolynomial Filter

theorem active_square_degree {α ι : Type*} (p : α → MvPolynomial ι ℤ)
    (active : Finset α) (hd : ∀ a, (p a).totalDegree ≤ 2) :
    (∑ a ∈ active, p a ^ 2).totalDegree ≤ 4 := by
  classical
  induction active using Finset.induction_on with
  | empty => simp
  | insert a active ha ih =>
    rw [Finset.sum_insert ha]
    apply (totalDegree_add _ _).trans
    apply max_le _ ih
    rw [pow_two]
    exact (totalDegree_mul _ _).trans (by linarith [hd a])

end ReflexivityWalk
