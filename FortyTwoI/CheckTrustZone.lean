import FortyTwoI.TrustZone

open FortyTwoI.TrustZone

#check TrustLevel
#check IsFalseZone
#check IsNullGround
#check IsUnverifiedNegIm
#check IsUnverifiedReZeroPosIm
#check IsAssumedTrue
#check IsVerifiedPrivate

-- Boundary checks, checked independently.
example : IsNullGround (0 : ℂ) := by
  norm_num [IsNullGround]

example : IsFalseZone (-1 : ℂ) := by
  norm_num [IsFalseZone]

example : ¬ IsFalseZone (0 : ℂ) := by
  norm_num [IsFalseZone]

example : ¬ IsAssumedTrue (0 : ℂ) := by
  norm_num [IsAssumedTrue]

example : ¬ IsVerifiedPrivate (0 : ℂ) := by
  norm_num [IsVerifiedPrivate]

example : IsAssumedTrue ((1 / 2 : ℝ) + (0 : ℂ)) := by
  simpa using nominal_line_is_assumedTrue 0 (by norm_num)

example : ¬ IsVerifiedPrivate ((1 / 2 : ℝ) + (0 : ℂ)) := by
  simpa using nominal_line_not_verifiedPrivate 0 (by norm_num)

example : IsVerifiedPrivate (42 : ℂ) := by
  norm_num [IsVerifiedPrivate]

example : ¬ IsAssumedTrue (42 : ℂ) := by
  norm_num [IsAssumedTrue]

example : (1 - (42 : ℂ)).re = -41 := by
  norm_num

example : IsUnverifiedNegIm (-Complex.I) := by
  norm_num [IsUnverifiedNegIm]

example : IsUnverifiedReZeroPosIm Complex.I := by
  norm_num [IsUnverifiedReZeroPosIm]

example : IsUnverifiedNegIm ((1 : ℂ) - Complex.I) := by
  norm_num [IsUnverifiedNegIm]

example : ¬ IsAssumedTrue ((1 : ℂ) - Complex.I) := by
  norm_num [IsAssumedTrue]

namespace FortyTwoI.CheckTrustZone

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem trust_zone_receipt : True := by
  have _ := @falseZone_disjoint_valid
  have _ := @positive_quadrant_dichotomy
  have _ := @nominal_line_is_assumedTrue
  have _ := @nominal_line_not_verifiedPrivate
  have _ := @verifiedPrivate_not_assumedTrue
  have _ := @verifiedPrivate_no_reflection_to_falseZone
  have _ := @reflect_verifiedPrivate_lands_falseZone
  trivial

end FortyTwoI.CheckTrustZone

#print axioms FortyTwoI.CheckTrustZone.trust_zone_receipt
