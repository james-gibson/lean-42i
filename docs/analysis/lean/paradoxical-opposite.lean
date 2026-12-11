import FortyTwoI.ParabolicVertex

/-!
Is the paradoxical opposite a different position, or the same vertex with the
curvature inverted? The corpus's own vocabulary (`SignOrdinality`, `TimeFlow`,
`parabolicPotential`) settles it without leaving this file.
-/

namespace PrepOpposite

open FortyTwoI.ParabolicVertex

/-- Same vertex, opposite curvature: the two ordinalities are negatives of one
    another, so they cannot sit at different points. -/
theorem potentials_are_negative (x : ℝ) :
    parabolicPotential .positive x = -parabolicPotential .negative x := by
  unfold parabolicPotential SignOrdinality.toReal
  ring

/-- The locked branch: every departure from the vertex raises the potential. -/
theorem positive_locks (ε : ℝ) (hε : ε ≠ 0) :
    0 < parabolicPotential .positive (operationalZero + ε) := by
  unfold parabolicPotential SignOrdinality.toReal
  have h : operationalZero + ε - operationalZero = ε := by ring
  rw [h]
  simpa using sq_pos_of_ne_zero hε

/-- The unlocked branch: every departure from the same vertex lowers it. -/
theorem negative_unlocks (ε : ℝ) (hε : ε ≠ 0) :
    parabolicPotential .negative (operationalZero + ε) < 0 := by
  unfold parabolicPotential SignOrdinality.toReal
  have h : operationalZero + ε - operationalZero = ε := by ring
  rw [h]
  nlinarith [sq_pos_of_ne_zero hε]

/-- Lock and unlock are the same point: the two branches share the vertex and
    differ only in the sign of the stability. -/
theorem opposite_is_the_same_vertex (s : ℂ) :
    ParadoxicalStationary .positive s ↔ ParadoxicalStationary .negative s := by
  unfold ParadoxicalStationary
  unfold timeGradient SignOrdinality.toReal
  constructor <;> intro h <;> linarith

end PrepOpposite
