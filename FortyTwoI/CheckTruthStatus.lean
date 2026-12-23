import FortyTwoI.TruthStatus

#check FortyTwoI.TruthStatus.Status
#check FortyTwoI.TruthStatus.dir
#check FortyTwoI.TruthStatus.mul
#check FortyTwoI.TruthStatus.toRegister
#check FortyTwoI.TruthStatus.statusOfReal
#check FortyTwoI.TruthStatus.isVerified
#check FortyTwoI.TruthStatus.StatusLayer

namespace FortyTwoI.CheckTruthStatus

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem truth_status_receipt : True := by
  have _ := @FortyTwoI.TruthStatus.dir_mul
  have _ := @FortyTwoI.TruthStatus.plane_toRegister
  have _ := @FortyTwoI.TruthStatus.statusOfReal_zero
  have _ := @FortyTwoI.TruthStatus.statusOfReal_neg_half
  have _ := @FortyTwoI.TruthStatus.statusOfReal_neg_ratio
  have _ := @FortyTwoI.TruthStatus.half_product
  have _ := @FortyTwoI.TruthStatus.mul_verifiedFalse_presumedFalse
  have _ := @FortyTwoI.TruthStatus.mul_verifiedFalse_verifiedFalse
  have _ := @FortyTwoI.TruthStatus.mul_presumedFalse_presumedFalse
  have _ := @FortyTwoI.TruthStatus.presumedFalse_not_verified
  have _ := @FortyTwoI.TruthStatus.truth_status_layer
  trivial

end FortyTwoI.CheckTruthStatus

#print axioms FortyTwoI.CheckTruthStatus.truth_status_receipt
