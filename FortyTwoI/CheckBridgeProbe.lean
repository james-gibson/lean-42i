import FortyTwoI.BridgeProbe

#check FortyTwoI.BridgeProbe.carrierZero_iff_nontrivial

namespace FortyTwoI.CheckBridgeProbe

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem bridge_probe_receipt : True := by
  have _ := @FortyTwoI.BridgeProbe.totalCharge_reflect
  have _ := @FortyTwoI.BridgeProbe.totalCharge_zero_of_nontrivial
  have _ := @FortyTwoI.BridgeProbe.carrierZero_imp_nontrivial
  have _ := @FortyTwoI.BridgeProbe.carrierZero_iff_re
  have _ := @FortyTwoI.BridgeProbe.carrierZero_iff_nontrivial
  have _ := @FortyTwoI.BridgeProbe.bridge_iff_rh
  trivial

end FortyTwoI.CheckBridgeProbe

#print axioms FortyTwoI.CheckBridgeProbe.bridge_probe_receipt
