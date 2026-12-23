import FortyTwoI.TruthValue

#check FortyTwoI.Truth.TruthValue
#check FortyTwoI.Truth.TruthValueLayer

namespace FortyTwoI.CheckTruthValue

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem truth_value_receipt : True := by
  have _ := @FortyTwoI.Truth.three_values
  have _ := @FortyTwoI.Truth.toOptionBool_ofOptionBool
  have _ := @FortyTwoI.Truth.ofOptionBool_toOptionBool
  have _ := @FortyTwoI.Truth.not3_involutive
  have _ := @FortyTwoI.Truth.not3_ofOptionBool
  have _ := @FortyTwoI.Truth.zero_lt_one_true
  have _ := @FortyTwoI.Truth.zero_gt_one_false
  have _ := @FortyTwoI.Truth.lt3_none_left
  have _ := @FortyTwoI.Truth.lt3_none_right
  have _ := @FortyTwoI.Truth.lt3_some_verum_iff
  have _ := @FortyTwoI.Truth.lt3_some_falsum_iff
  have _ := @FortyTwoI.Truth.truth_value_layer
  trivial

end FortyTwoI.CheckTruthValue

#print axioms FortyTwoI.CheckTruthValue.truth_value_receipt
