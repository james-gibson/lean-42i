import FortyTwoI.Prepayment

#check FortyTwoI.Prepayment.Zone
#check FortyTwoI.Prepayment.classifyZone
#check FortyTwoI.Prepayment.QuadStep
#check FortyTwoI.Prepayment.QuadStep.rotate
#check FortyTwoI.Prepayment.quadUnit
#check FortyTwoI.Prepayment.PrepaymentSlot
#check FortyTwoI.Prepayment.MirrorProxyGrant
#check FortyTwoI.Prepayment.ReactiveSettlement
#check FortyTwoI.Prepayment.PrepaymentCarrier

namespace FortyTwoI.CheckPrepayment

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem prepayment_receipt : True := by
  have _ := FortyTwoI.Prepayment.rotate_is_mul_I
  have _ := FortyTwoI.Prepayment.reactive_settlement_valid
  have _ := @FortyTwoI.Prepayment.null_flip_revokes_grant
  have _ := @FortyTwoI.Prepayment.prepayment_primes_coprime.{0}
  have _ := @FortyTwoI.Prepayment.prepayment_invariance_conditional.{0}
  trivial

end FortyTwoI.CheckPrepayment

#print axioms FortyTwoI.CheckPrepayment.prepayment_receipt
