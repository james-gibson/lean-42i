import FortyTwoI.TickRotation

#check FortyTwoI.TickRotation.rotate
#check FortyTwoI.TickRotation.neg
#check FortyTwoI.TickRotation.complement
#check FortyTwoI.TickRotation.line
#check FortyTwoI.TickRotation.vectorLine
#check FortyTwoI.TickRotation.TickRotationLayer

namespace FortyTwoI.CheckTickRotation

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem tick_rotation_receipt : True := by
  have _ := @FortyTwoI.TickRotation.rotate_four
  have _ := @FortyTwoI.TickRotation.neg_eq_rotate_two
  have _ := @FortyTwoI.TickRotation.neg_involutive
  have _ := @FortyTwoI.TickRotation.rotate_neg_comm
  have _ := @FortyTwoI.TickRotation.plane_rotate
  have _ := @FortyTwoI.TickRotation.plane_neg
  have _ := @FortyTwoI.TickRotation.complement_involutive
  have _ := @FortyTwoI.TickRotation.complement_verifiedTrue
  have _ := @FortyTwoI.TickRotation.dir_complement
  have _ := @FortyTwoI.TickRotation.toRegister_complement
  have _ := @FortyTwoI.TickRotation.image_line_rotate
  have _ := @FortyTwoI.TickRotation.vector_line_rotate
  have _ := @FortyTwoI.TickRotation.direction_rotate_ne_zero
  have _ := @FortyTwoI.TickRotation.tick_rotation_layer
  have _ := @FortyTwoI.TickRotation.plane_closure_two_half_turns
  trivial

end FortyTwoI.CheckTickRotation

#print axioms FortyTwoI.CheckTickRotation.tick_rotation_receipt
