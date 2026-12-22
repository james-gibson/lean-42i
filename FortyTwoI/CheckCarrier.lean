import FortyTwoI.Analytic
import FortyTwoI.CarrierBridge

open FortyTwoI.CarrierBridge
open FortyTwoI.Plane

#check FoldedCarrier
#check CarrierZero
#check FoldedCarrier.calibrated
#check FoldedCarrier.reflect_swaps
#check carrierZero_reflect
#check carrierZero_left_barrier
#check carrier_is_balanced
#check carrierZero_on_nominal_plane

#print axioms FortyTwoI.Plane.onNominalPlane_of_balanced
#check @FortyTwoI.Plane.is42iBalanced_congr
#check @FortyTwoI.Plane.Is42iBalanced.of_subset
#check @FortyTwoI.Plane.reflect_centered
#check @FortyTwoI.Plane.odd_at_fixed_eq_zero
#check @FortyTwoI.Plane.neg_fixed_iff
#check @FortyTwoI.Plane.neg_one_ne_one
#check @FortyTwoI.Plane.neg_orbit_singleton_iff
#check @FortyTwoI.Plane.sq_eq_sq_iff_eq_or_eq_neg
#check @FortyTwoI.Plane.im_sq_eq_zero_iff
#print axioms FortyTwoI.CarrierBridge.carrierZero_reflect
#print axioms FortyTwoI.CarrierBridge.carrierZero_left_barrier
#print axioms FortyTwoI.CarrierBridge.carrier_is_balanced
#print axioms FortyTwoI.CarrierBridge.carrierZero_on_nominal_plane

/-- Checked conditional assembly from a concrete calibrated carrier matching zero. -/
theorem riemann_invariance_42i_of_foldedCarrier
    (c : FoldedCarrier)
    (hZC : ∀ s : ℂ, FortyTwoI.Analytic.NontrivialZero s ↔ CarrierZero c s)
    (s : ℂ) (hs : FortyTwoI.Analytic.NontrivialZero s) : s.re = 1 / 2 := by
  have hc : CarrierZero c s := (hZC s).1 hs
  have hp := carrierZero_on_nominal_plane c hc
  exact hp

#print axioms riemann_invariance_42i_of_foldedCarrier
#print axioms FortyTwoI.Analytic.riemann_invariance_42i_grounded
