import FortyTwoI.NegativeZero

#check FortyTwoI.NegativeZero.OrientedMagnitude
#check FortyTwoI.NegativeZero.toComplex
#check FortyTwoI.NegativeZero.negZero
#check FortyTwoI.NegativeZero.posZero
#check FortyTwoI.NegativeZero.mul
#check FortyTwoI.NegativeZero.verifiedFalseHalf
#check FortyTwoI.NegativeZero.presumedFalseHalf
#check FortyTwoI.NegativeZero.NegativeZeroLayer

namespace FortyTwoI.CheckNegativeZero

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem negative_zero_receipt : True := by
  have _ := @FortyTwoI.NegativeZero.toComplex_zero
  have _ := @FortyTwoI.NegativeZero.toComplex_negZero
  have _ := @FortyTwoI.NegativeZero.negZero_status
  have _ := @FortyTwoI.NegativeZero.negZero_ne_posZero
  have _ := @FortyTwoI.NegativeZero.toComplex_mul
  have _ := @FortyTwoI.NegativeZero.toComplex_negZero_mul
  have _ := @FortyTwoI.NegativeZero.negZero_mul_status
  have _ := @FortyTwoI.NegativeZero.verifiedFalseHalf_value
  have _ := @FortyTwoI.NegativeZero.presumedFalseHalf_value
  have _ := @FortyTwoI.NegativeZero.negZero_mul_presumedFalse_status
  have _ := @FortyTwoI.NegativeZero.negZero_mul_presumedFalse_value
  have _ := @FortyTwoI.NegativeZero.negative_zero_layer
  trivial

end FortyTwoI.CheckNegativeZero

#print axioms FortyTwoI.CheckNegativeZero.negative_zero_receipt
