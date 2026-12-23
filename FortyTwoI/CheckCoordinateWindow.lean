import FortyTwoI.CoordinateWindow

#check FortyTwoI.CoordinateWindow.lineReflect
#check FortyTwoI.CoordinateWindow.normalizeByUpper
#check FortyTwoI.CoordinateWindow.CoordinateWindowLayer
#check FortyTwoI.CoordinateWindow.WindowRegime

namespace FortyTwoI.CheckCoordinateWindow

/-- One receipt for this layer: every axiom print is referenced here, so a
    single axiom inspection covers the file. -/
theorem coordinate_window_receipt : True := by
  have _ := @FortyTwoI.CoordinateWindow.center_eq_half
  have _ := @FortyTwoI.CoordinateWindow.center_mul_upper
  have _ := @FortyTwoI.CoordinateWindow.lower_half_eq_center
  have _ := @FortyTwoI.CoordinateWindow.upper_half_eq_lower
  have _ := @FortyTwoI.CoordinateWindow.lineReflect_re_fixed_iff
  have _ := @FortyTwoI.CoordinateWindow.lower_reflect_center
  have _ := @FortyTwoI.CoordinateWindow.upper_reflect_center
  have _ := @FortyTwoI.CoordinateWindow.normalize_upper_reflect
  have _ := @FortyTwoI.CoordinateWindow.normalize_upper_center
  have _ := @FortyTwoI.CoordinateWindow.classify_zero
  have _ := @FortyTwoI.CoordinateWindow.classify_one
  have _ := @FortyTwoI.CoordinateWindow.classify_ge_two
  have _ := @FortyTwoI.CoordinateWindow.coordinate_window_layer
  trivial

end FortyTwoI.CheckCoordinateWindow

#print axioms FortyTwoI.CheckCoordinateWindow.coordinate_window_receipt
