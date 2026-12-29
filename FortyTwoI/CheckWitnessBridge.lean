import FortyTwoI.WitnessBridge

open FortyTwoI

-- Type checks
#check @FortyTwoI.WitnessBridge.upstream_riemannZetaZerosOnLine
#check @FortyTwoI.WitnessBridge.witness_h_bridge
#check @FortyTwoI.WitnessBridge.riemann_invariance_42i

-- Axiom audits (expected: only propext, Classical.choice, Quot.sound)
#print axioms FortyTwoI.WitnessBridge.upstream_riemannZetaZerosOnLine
#print axioms FortyTwoI.WitnessBridge.witness_h_bridge
#print axioms FortyTwoI.WitnessBridge.riemann_invariance_42i

theorem witness_bridge_receipt : True := by
  have _ := @FortyTwoI.WitnessBridge.upstream_riemannZetaZerosOnLine
  have _ := @FortyTwoI.WitnessBridge.witness_h_bridge
  have _ := @FortyTwoI.WitnessBridge.riemann_invariance_42i
  trivial

#print axioms witness_bridge_receipt
