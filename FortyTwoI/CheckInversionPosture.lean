import FortyTwoI.InversionPosture

#check FortyTwoI.InversionPosture.mirror
#check FortyTwoI.InversionPosture.invert3
#check FortyTwoI.InversionPosture.invert4
#check FortyTwoI.InversionPosture.Matches
#check FortyTwoI.InversionPosture.Decries
#check FortyTwoI.InversionPosture.PostureLayer

namespace FortyTwoI.CheckInversionPosture

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem inversion_posture_receipt : True := by
  have _ := @FortyTwoI.InversionPosture.mirror_involutive
  have _ := @FortyTwoI.InversionPosture.invert3_re
  have _ := @FortyTwoI.InversionPosture.invert4_re
  have _ := @FortyTwoI.InversionPosture.invert3_decries
  have _ := @FortyTwoI.InversionPosture.invert4_matches
  have _ := @FortyTwoI.InversionPosture.rotate3_R0
  have _ := @FortyTwoI.InversionPosture.rotate4_R0
  have _ := @FortyTwoI.InversionPosture.complement3_verifiedTrue
  have _ := @FortyTwoI.InversionPosture.complement4_verifiedTrue
  have _ := @FortyTwoI.InversionPosture.inversion_posture
  trivial

end FortyTwoI.CheckInversionPosture

#print axioms FortyTwoI.CheckInversionPosture.inversion_posture_receipt
