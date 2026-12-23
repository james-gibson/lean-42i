import FortyTwoI.NullOrder

#check FortyTwoI.NullOrder.toWithBotNat
#check FortyTwoI.NullOrder.infoLe
#check FortyTwoI.NullOrder.truthLe
#check FortyTwoI.NullOrder.NullOrderLayer

namespace FortyTwoI.CheckNullOrder

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem null_order_receipt : True := by
  have _ := @FortyTwoI.NullOrder.witnessNull_eq_zero
  have _ := @FortyTwoI.NullOrder.null_lt_zero
  have _ := @FortyTwoI.NullOrder.null_ne_zero
  have _ := @FortyTwoI.NullOrder.nullable_info_bottom
  have _ := @FortyTwoI.NullOrder.falsum_not_info_le_verum
  have _ := @FortyTwoI.NullOrder.verum_not_info_le_falsum
  have _ := @FortyTwoI.NullOrder.infoLe_refl
  have _ := @FortyTwoI.NullOrder.infoLe_antisymm
  have _ := @FortyTwoI.NullOrder.truth_false_below_true
  have _ := @FortyTwoI.NullOrder.truth_true_not_below_false
  have _ := @FortyTwoI.NullOrder.null_order_layer
  trivial

end FortyTwoI.CheckNullOrder

#print axioms FortyTwoI.CheckNullOrder.null_order_receipt
