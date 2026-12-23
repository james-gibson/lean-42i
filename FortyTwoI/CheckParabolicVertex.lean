import FortyTwoI.ParabolicVertex

#check FortyTwoI.ParabolicVertex.SignOrdinality
#check FortyTwoI.ParabolicVertex.TimeFlow
#check FortyTwoI.ParabolicVertex.operationalZero
#check FortyTwoI.ParabolicVertex.parabolicPotential
#check FortyTwoI.ParabolicVertex.timeGradient
#check FortyTwoI.ParabolicVertex.ParadoxicalStationary
#check FortyTwoI.ParabolicVertex.ParabolicCarrier

namespace FortyTwoI.CheckParabolicVertex

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem parabolic_vertex_receipt : True := by
  have _ := @FortyTwoI.ParabolicVertex.operationalZero_in_assumedTrue
  have _ := @FortyTwoI.ParabolicVertex.parabolic_extremum_of_stationary
  have _ := @FortyTwoI.ParabolicVertex.exact_half_of_paradoxical_vertex
  have _ := @FortyTwoI.ParabolicVertex.parabolic_vertex_invariance_conditional
  trivial

end FortyTwoI.CheckParabolicVertex

#print axioms FortyTwoI.CheckParabolicVertex.parabolic_vertex_receipt
