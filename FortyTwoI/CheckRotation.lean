import FortyTwoI.Rotation

#check FortyTwoI.Rotation.Register
#check FortyTwoI.Rotation.plane
#check FortyTwoI.Rotation.anchor
#check FortyTwoI.Rotation.charge
#check FortyTwoI.Rotation.drift
#check FortyTwoI.Rotation.distance
#check FortyTwoI.Rotation.PlaneState
#check FortyTwoI.Rotation.RealityRelation
#check FortyTwoI.Rotation.AdmissiblePair
#check FortyTwoI.Rotation.RotationLayer

namespace FortyTwoI.CheckRotation

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem rotation_receipt : True := by
  have _ := @FortyTwoI.Rotation.plane_R0
  have _ := @FortyTwoI.Rotation.plane_R1
  have _ := @FortyTwoI.Rotation.plane_R2
  have _ := @FortyTwoI.Rotation.plane_R3
  have _ := @FortyTwoI.Rotation.charge_R0
  have _ := @FortyTwoI.Rotation.distance_R3
  have _ := @FortyTwoI.Rotation.sign_flip_R2
  have _ := @FortyTwoI.Rotation.ladder_noPlane_ne_emptyFact
  have _ := @FortyTwoI.Rotation.charge_order
  have _ := @FortyTwoI.Rotation.opposite_admissible
  have _ := @FortyTwoI.Rotation.zero_not_admissible
  have _ := @FortyTwoI.Rotation.reality_interpretation_ne_fiction
  have _ := @FortyTwoI.Rotation.rotation_layer
  trivial

end FortyTwoI.CheckRotation

#print axioms FortyTwoI.CheckRotation.rotation_receipt
