import FortyTwoI.NominalLine

#check FortyTwoI.NominalLine.affineLine
#check FortyTwoI.NominalLine.affineRay
#check FortyTwoI.NominalLine.nominalLine
#check FortyTwoI.NominalLine.nominalUpperRay
#check FortyTwoI.NominalLine.nominalLowerRay
#check FortyTwoI.NominalLine.RotationalZerosOnNominalLine
#check FortyTwoI.NominalLine.NominalLineLayer

namespace FortyTwoI.CheckNominalLine

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem nominal_line_receipt : True := by
  have _ := @FortyTwoI.NominalLine.mem_nominalLine_iff
  have _ := @FortyTwoI.NominalLine.nominalUpperRay_subset
  have _ := @FortyTwoI.NominalLine.nominalLowerRay_subset
  have _ := @FortyTwoI.NominalLine.nominalLine_eq_rays_union
  have _ := @FortyTwoI.NominalLine.image_nominalLine_rotate
  have _ := @FortyTwoI.NominalLine.rotate_point_four
  have _ := @FortyTwoI.NominalLine.image_nominalLine_rotate_four
  have _ := @FortyTwoI.NominalLine.rotationalZeros_iff
  have _ := @FortyTwoI.NominalLine.nominal_line_layer
  trivial

end FortyTwoI.CheckNominalLine

#print axioms FortyTwoI.CheckNominalLine.nominal_line_receipt
