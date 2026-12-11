import FortyTwoI.TickRotation

/-!
Is the two-register machine a restriction of the four-register clock?
`{R0, R2}` is the set of registers that carry a zero-split posture
(`posZero_register`, `negZero_register`). Two facts settle the reachability
question in both directions.
-/

namespace PrepReach

open FortyTwoI.Rotation
open FortyTwoI.TickRotation

/-- The registers that carry a zero-split posture. -/
def Occupied (r : Register) : Prop := r = .R0 ∨ r = .R2

instance (r : Register) : Decidable (Occupied r) := by
  unfold Occupied; infer_instance

/-- A quarter-turn leaves the occupied set immediately: the two intermediate
    registers are not merely rare, they are not occupied at all. -/
theorem rotate_escapes_occupied (r : Register) (h : Occupied r) :
    ¬ Occupied (rotate r) := by
  rcases h with h | h <;> subst h <;> decide

/-- The half-turn stays on the occupied set, and swaps its two members. -/
theorem neg_preserves_occupied (r : Register) (h : Occupied r) :
    Occupied (neg r) := by
  rcases h with h | h <;> subst h <;> decide

/-- The half-turn is exactly two quarter-turns, so a π-tick is the only tick
    this two-state machine admits. -/
theorem neg_is_the_tick (r : Register) : neg r = rotate (rotate r) :=
  neg_eq_rotate_two r

/-- 2π closure stated on the plane, not on the label: two half-turns return
    every register's plane coordinate to where it started. -/
theorem plane_closure_two_half_turns (r : Register) :
    plane (neg (neg r)) = plane r := by
  rw [plane_neg, plane_neg, neg_neg]

end PrepReach
