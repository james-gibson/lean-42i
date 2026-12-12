import FortyTwoI.Analytic

open FortyTwoI.Analytic

/-!
# Verified 42i checks

These checks exercise the checked 42i components and conditional implications.
They do not require `h_pos_sign`, `h_pos`, `riemann_invariance_42i`, `H_bridge`,
`H_cal`, `RiemannHypothesis`, or any Riemann Hypothesis result. Failure to prove
RH does not invalidate these checked 42i components.
-/

namespace Check42i

#check NontrivialZero
#check Wobble
#check H_pos_sign
#check H_zero_symmetry
#check H_pos
#check h_pos_sign
#check h_zero_symmetry
#check h_pos_of_parts
#check wobble_ofReal
#check wobble_ofReal_add_I
#check wobble_on_line
#check wobble_fault
#check wobble_one_sub
#check h_pos_limit

#print axioms h_zero_symmetry
#print axioms h_pos_of_parts
#print axioms wobble_ofReal
#print axioms wobble_ofReal_add_I
#print axioms wobble_on_line
#print axioms wobble_fault
#print axioms wobble_one_sub
#print axioms h_pos_limit

/-- Checked conditional route from `H_pos_sign`, using checked zero symmetry. -/
theorem h_pos_of_h_pos_sign (h_pos_sign : H_pos_sign) : H_pos :=
  h_pos_of_parts h_pos_sign h_zero_symmetry

/-- Checked conditional route from `H_pos_sign` + `H_zero_symmetry`. -/
theorem h_pos_of_h_pos_sign_and_h_zero_symmetry
    (h_pos_sign : H_pos_sign) (h_zero_symmetry : H_zero_symmetry) : H_pos :=
  h_pos_of_parts h_pos_sign h_zero_symmetry

/-- Checked conditional route from `H_pos_sign` to `riemann_invariance_42i`. -/
theorem riemann_invariance_42i_of_h_pos_sign
    (h_pos_sign : H_pos_sign)
    (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 := by
  have hp : H_pos := h_pos_of_parts h_pos_sign h_zero_symmetry
  have hz : NontrivialZero s := ⟨hζ, hne, hpos, hlt⟩
  have hw : Wobble s = 0 := hp s hz
  unfold Wobble at hw
  have h : s.re - 1 / 2 = 0 := abs_eq_zero.mp hw
  linarith

/-- Checked conditional route from `H_pos_sign` + `H_zero_symmetry`. -/
theorem riemann_invariance_42i_of_h_pos_sign_and_h_zero_symmetry
    (h_pos_sign : H_pos_sign) (h_zero_symmetry : H_zero_symmetry)
    (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 := by
  have hp : H_pos := h_pos_of_parts h_pos_sign h_zero_symmetry
  have hz : NontrivialZero s := ⟨hζ, hne, hpos, hlt⟩
  have hw : Wobble s = 0 := hp s hz
  unfold Wobble at hw
  have h : s.re - 1 / 2 = 0 := abs_eq_zero.mp hw
  linarith

#print axioms h_pos_of_h_pos_sign
#print axioms h_pos_of_h_pos_sign_and_h_zero_symmetry
#print axioms riemann_invariance_42i_of_h_pos_sign
#print axioms riemann_invariance_42i_of_h_pos_sign_and_h_zero_symmetry

end Check42i

#print axioms FortyTwoI.Analytic.plane_neg_is_euler
#print axioms FortyTwoI.Analytic.euler_squared
