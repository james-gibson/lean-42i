import FortyTwoI.ParabolicVertex

/-!
Does the arrow of time choose the inflection, or does the inflection survive the
arrow? The corpus already answers: `timeGradient` carries the sign, the vertex
does not.
-/

namespace PrepArrow

open FortyTwoI.ParabolicVertex

/-- The gradient is a signed quantity: the arrow of time is its sign. -/
theorem timeGradient_pos_eq (x : ℝ) :
    timeGradient .positive x = 2 * (x - operationalZero) := by
  unfold timeGradient SignOrdinality.toReal
  ring

theorem timeGradient_neg_eq (x : ℝ) :
    timeGradient .negative x = -(2 * (x - operationalZero)) := by
  unfold timeGradient SignOrdinality.toReal
  ring

/-- The one sign-free point of the forward arrow is the operational zero. -/
theorem stationary_iff_half (x : ℝ) :
    timeGradient .positive x = 0 ↔ x = operationalZero := by
  rw [timeGradient_pos_eq]
  constructor <;> intro h <;> linarith

/-- Reversing the arrow does not move the inflection: the two flows share one
    vertex. `−π` and `+π` are the same point, differently traversed. -/
theorem arrow_flip_keeps_the_vertex (s : ℂ) :
    ParadoxicalStationary .positive s ↔ ParadoxicalStationary .negative s := by
  unfold ParadoxicalStationary
  rw [timeGradient_pos_eq, timeGradient_neg_eq]
  constructor <;> intro h <;> linarith

end PrepArrow
