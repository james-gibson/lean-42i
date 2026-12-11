import FortyTwoI.Ordinal
import FortyTwoI.Rotation
import FortyTwoI.TickRotation

/-!
Two claims in one: that a bottom can be the *source* of the only edge, and that
the charge is the opposite orientation of the cardinal order.

The first is already two theorems in `Ordinal`: `nothing_under_null` (no
predecessor) and `Precedes .null .witnessNull` (the source of the edge); both
depend on **no axioms**.

The second holds exactly on the two-element zero axis, and fails off it.
-/

namespace PrepAxis

open FortyTwoI.Ordinal
open FortyTwoI.Rotation
open FortyTwoI.TickRotation

/-- The zero axis: null at R0, the witness at R2. A definition, not a theorem. -/
def axis : GroundOrdinal → Register
  | .null => .R0
  | .witnessNull => .R2

/-- On the axis the charge flips under the half turn: `+1` and `-1`, summing to
    the additive identity. This is the "initial charge and its opposite". -/
theorem charge_flips_on_the_axis (p : GroundOrdinal) :
    charge (neg (axis p)) = -charge (axis p) := by
  cases p <;> decide

/-- Off the axis it does not flip: the presumed registers are both charged `-1`,
    so the charge is not a global sign representation. -/
theorem charge_does_not_flip_off_the_axis :
    charge (neg .R1) ≠ -charge .R1 := by
  decide

/-- The pair on the axis is admissible in exactly Euler's sense: the charges sum
    to zero and neither is zero. -/
theorem axis_pair_is_euler : AdmissiblePair (charge .R0) (charge .R2) :=
  opposite_admissible

end PrepAxis
