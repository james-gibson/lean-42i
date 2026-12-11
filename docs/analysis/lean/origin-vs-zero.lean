import FortyTwoI.Analytic
import FortyTwoI.TrustZone

/-!
Where the 42i origin sits relative to the target's zero predicate.

`NontrivialZero s` has `0 < s.re` as a conjunct, so it excludes `s = 0`
and every real zero by construction — not by a theorem about ζ. The 42i origin
is `nullGround` (`s = 0`), which is outside the predicate that the target
quantifies over.
-/

namespace PrepOrigin

open FortyTwoI.Analytic
open FortyTwoI.TrustZone

/-- The target's zero predicate already excludes the origin: `0 < s.re`. -/
theorem origin_is_not_a_nontrivial_zero : ¬ NontrivialZero 0 := by
  intro h
  exact absurd h.2.2.1 (by norm_num)

/-- Every nontrivial zero is strictly right of the origin. -/
theorem nonzero_zeros_are_right_of_null (s : ℂ) (h : NontrivialZero s) : 0 < s.re :=
  h.2.2.1

/-- The origin is the null ground, a different zone from the assumed corridor. -/
theorem origin_is_null_ground : IsNullGround 0 := by
  unfold IsNullGround
  constructor <;> norm_num

end PrepOrigin
