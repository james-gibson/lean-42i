import FortyTwoI.LimitSelection

#check FortyTwoI.LimitSelection.WindowFunctional
#check FortyTwoI.LimitSelection.centerOf
#check FortyTwoI.LimitSelection.LimitSelectionLayer

namespace FortyTwoI.CheckLimitSelection

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem limit_selection_receipt : True := by
  have _ := @FortyTwoI.LimitSelection.tendsto_ratio
  have _ := @FortyTwoI.LimitSelection.tendsto_midpoint
  have _ := @FortyTwoI.LimitSelection.ratio_center
  have _ := @FortyTwoI.LimitSelection.midpoint_center
  have _ := @FortyTwoI.LimitSelection.centers_differ
  have _ := @FortyTwoI.LimitSelection.limit_pair_distinct
  have _ := @FortyTwoI.LimitSelection.limit_selection_layer
  trivial

end FortyTwoI.CheckLimitSelection

#print axioms FortyTwoI.CheckLimitSelection.limit_selection_receipt
