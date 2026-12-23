import FortyTwoI.ZeroSplitPosture

#check FortyTwoI.ZeroSplitPosture.ZeroSplitLayer

namespace FortyTwoI.CheckZeroSplitPosture

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem zero_split_posture_receipt : True := by
  have _ := @FortyTwoI.ZeroSplitPosture.posZero_status
  have _ := @FortyTwoI.ZeroSplitPosture.negZero_status
  have _ := @FortyTwoI.ZeroSplitPosture.posZero_ne_negZero
  have _ := @FortyTwoI.ZeroSplitPosture.complement3_posZero
  have _ := @FortyTwoI.ZeroSplitPosture.complement4_posZero
  have _ := @FortyTwoI.ZeroSplitPosture.neg3_posZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.neg4_posZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.rotate3_posZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.rotate4_posZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.rotate3_negZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.rotate4_negZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.rotate3_posZero_ne_negZero_register
  have _ := @FortyTwoI.ZeroSplitPosture.mirror3_half
  have _ := @FortyTwoI.ZeroSplitPosture.mirror4_half
  have _ := @FortyTwoI.ZeroSplitPosture.zero_split_posture
  trivial

end FortyTwoI.CheckZeroSplitPosture

#print axioms FortyTwoI.CheckZeroSplitPosture.zero_split_posture_receipt
