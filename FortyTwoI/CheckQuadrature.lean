import FortyTwoI.Quadrature

#check FortyTwoI.Quadrature.QuadratureGroundedCarrier
#check FortyTwoI.CarrierBridge.FoldedCarrier.calibrated
#check FortyTwoI.CarrierBridge.FoldedCarrier.reflect_swaps

namespace FortyTwoI.CheckQuadrature

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem quadrature_receipt : True := by
  have _ := @FortyTwoI.Quadrature.exp_nat_mul_pi_mul_I
  have _ := @FortyTwoI.Quadrature.sixth_clock_three
  have _ := @FortyTwoI.Quadrature.sixth_clock_six
  have _ := @FortyTwoI.Quadrature.reactive_is_pi_offset
  have _ := @FortyTwoI.Quadrature.two_pi_closure
  have _ := @FortyTwoI.Quadrature.two_pi_closure_via_offset
  have _ := @FortyTwoI.Quadrature.oriented_two_pi_closure
  have _ := @FortyTwoI.Quadrature.null_flip_inverts_plane
  have _ := @FortyTwoI.Quadrature.quadrature_primes_orthogonal
  have _ := @FortyTwoI.Quadrature.zone_input_positive
  have _ := @FortyTwoI.Quadrature.zone_input_nonneg_im
  have _ := @FortyTwoI.Quadrature.quadrature_invariance_conditional
  have _ := @FortyTwoI.Quadrature.quadrature_invariance_conditional_of_zone
  trivial

end FortyTwoI.CheckQuadrature

#print axioms FortyTwoI.CheckQuadrature.quadrature_receipt
