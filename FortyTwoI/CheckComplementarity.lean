import FortyTwoI.Complementarity

#check FortyTwoI.Complementarity.NullComplementarity

namespace FortyTwoI.CheckComplementarity

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem complementarity_receipt : True := by
  have _ := @FortyTwoI.Complementarity.paradoxicalStationary_iff_half
  have _ := @FortyTwoI.Complementarity.stationary_iff_sign
  have _ := @FortyTwoI.Complementarity.bridge_transport
  have _ := @FortyTwoI.Complementarity.ordinalState_null_iff_wobble_zero
  have _ := @FortyTwoI.Complementarity.ordinalState_null_iff_onNominalPlane
  have _ := @FortyTwoI.Complementarity.null_axis_exists
  have _ := @FortyTwoI.Complementarity.null_sign_ne_zero
  have _ := @FortyTwoI.Complementarity.no_zero_sign
  have _ := @FortyTwoI.Complementarity.flip_fixed_point_free
  have _ := @FortyTwoI.Complementarity.flip_breaks_live_grant
  have _ := @FortyTwoI.Complementarity.null_complementarity_invariant
  trivial

end FortyTwoI.CheckComplementarity

#print axioms FortyTwoI.CheckComplementarity.complementarity_receipt
