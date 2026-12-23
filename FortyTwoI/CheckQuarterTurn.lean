import FortyTwoI.QuarterTurn

namespace FortyTwoI.CheckQuarterTurn

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem quarter_turn_receipt : True := by
  have _ := @FortyTwoI.QuarterTurn.quarterTurn_linear
  have _ := @FortyTwoI.QuarterTurn.no_quarterTurn_preserves_strip
  have _ := @FortyTwoI.QuarterTurn.antiaffine_not_quarter
  have _ := @FortyTwoI.QuarterTurn.no_quarterTurn_via_inverse_universe
  trivial

end FortyTwoI.CheckQuarterTurn

#print axioms FortyTwoI.CheckQuarterTurn.quarter_turn_receipt
