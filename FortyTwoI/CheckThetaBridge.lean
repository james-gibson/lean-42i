import FortyTwoI.ThetaBridge

namespace FortyTwoI.CheckThetaBridge

/-- One receipt for the theta-bridge layer: every checked theorem is used here,
    so a single axiom inspection covers the file. -/
theorem theta_bridge_receipt : True := by
  have _ := @FortyTwoI.ThetaBridge.zero_wobble_of_split
  have _ := @FortyTwoI.ThetaBridge.h_zero_symmetry_of_theta
  have _ := @FortyTwoI.ThetaBridge.re_eq_half_of_wobble_eq_zero
  have _ := @FortyTwoI.ThetaBridge.h_bridge_of_theta
  have _ := @FortyTwoI.ThetaBridge.h_bridge_of_zeros_on_line
  have _ := @FortyTwoI.ThetaBridge.riemann_invariance_42i_of_theta
  have _ := @FortyTwoI.ThetaBridge.riemann_invariance_42i_via_theta
  have _ := @FortyTwoI.ThetaBridge.ThetaSpectralData
  have _ := @FortyTwoI.ThetaBridge.ThetaChainCarrier.ofSpectral
  have _ := @FortyTwoI.ThetaBridge.riemann_invariance_42i_of_spectral
  have _ := @FortyTwoI.ThetaBridge.h_pos_sign_iff_of_cover
  have _ := @FortyTwoI.ThetaBridge.h_pos_sign_iff_spectral
  have _ := @FortyTwoI.ThetaBridge.h_pos_sign_iff_cuspidal_of_residual
  have _ := @FortyTwoI.ThetaBridge.h_pos_sign_iff_residual_of_cuspidal
  have _ := @FortyTwoI.ThetaBridge.h_bridge_iff_h_pos_sign
  have _ := @FortyTwoI.ThetaBridge.is42iBalanced_iff_spectral
  have _ := @FortyTwoI.ThetaBridge.ThetaChainCarrier.guestZero
  have _ := @FortyTwoI.ThetaBridge.guestZero_iff
  have _ := @FortyTwoI.ThetaBridge.guestZero_congr
  have _ := @FortyTwoI.ThetaBridge.is42iBalanced_guestZero_iff_guestZero
  have _ := @FortyTwoI.ThetaBridge.is42iBalanced_guestZero_iff
  have _ := @FortyTwoI.ThetaBridge.is42iBalanced_guestZero_iff_h_bridge
  trivial

end FortyTwoI.CheckThetaBridge

#print axioms FortyTwoI.CheckThetaBridge.theta_bridge_receipt
