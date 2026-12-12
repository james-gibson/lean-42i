import FortyTwoI.ParabolicVertex
import FortyTwoI.TickRotation

/-!
"Everything that follows is based on that first choice."

Formally: the whole field is the choice, scalar-multiplied. The potential and the
time gradient both factor through `σ.toReal`, so no downstream quantity is
independent of the initial orientation. And yet the choice vanishes at exactly
one point — the vertex — where every orientation has its zero.
-/

namespace PrepOrder

open FortyTwoI.ParabolicVertex

/-- Every potential is the forward potential, scaled by the first choice. -/
theorem potential_scales_with_the_arrow (σ : SignOrdinality) (x : ℝ) :
    parabolicPotential σ x = σ.toReal * parabolicPotential .positive x := by
  cases σ <;> simp [parabolicPotential, SignOrdinality.toReal]

/-- Every gradient is the forward gradient, scaled by the first choice. -/
theorem gradient_scales_with_the_arrow (σ : SignOrdinality) (x : ℝ) :
    timeGradient σ x = σ.toReal * timeGradient .positive x := by
  cases σ <;> simp [timeGradient, SignOrdinality.toReal]

/-- The choice vanishes at the vertex: the zero of the gradient does not depend
    on the arrow, though every other value does. -/
theorem the_choice_vanishes_at_the_vertex (σ : SignOrdinality) :
    timeGradient σ operationalZero = 0 := by
  cases σ <;> simp [timeGradient, SignOrdinality.toReal, operationalZero]

/-- The pointer is free: the register clock is a four-cycle. -/
theorem next_is_a_pointer (r : FortyTwoI.Rotation.Register) :
    FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate
      (FortyTwoI.TickRotation.rotate (FortyTwoI.TickRotation.rotate r))) = r :=
  FortyTwoI.TickRotation.rotate_four r

end PrepOrder
