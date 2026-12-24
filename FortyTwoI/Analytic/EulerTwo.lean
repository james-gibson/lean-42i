/-
# A power of two rotated by Euler's identity

Euler's identity `exp (π · i) = −1` used as the exponent of `2` gives
`2 ^ exp (π · i) = 2⁻¹ = 1 / 2`, the nominal axis `Re = 1 / 2` of 42i.
At that point `Wobble = 0` and `Departure = 0`, so the coordinate at which
`RhStatement` asks every nontrivial zero to sit is `2 ^ exp (π · i)`.

This is a coordinate identity, **not** a proof of `RhStatement`: it does not
show that nontrivial zeros actually have real part `1 / 2`.
-/

import FortyTwoI.Analytic
import FortyTwoI.Plane
import FortyTwoI.WobbleBridge
import FortyTwoI.Analytic.LiConverse

open Real Complex FortyTwoI.Analytic FortyTwoI.Analytic.LiConverse

namespace FortyTwoI.Analytic.EulerTwo

/-- The Euler rotation exponent: `exp (π · i) = −1`. -/
theorem euler_rotation : Complex.exp (Real.pi * Complex.I) = (-1 : ℂ) :=
  Complex.exp_pi_mul_I

/-- A power of two rotated around Euler's identity lands on `1 / 2`. -/
theorem two_pow_euler_id_eq_half : (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) = 1 / 2 := by
  rw [euler_rotation]
  norm_num [Complex.cpow_neg]

/-- Zero wobble at `2 ^ exp (π · i)`. -/
theorem wobble_two_pow_euler_id_zero :
    FortyTwoI.Analytic.Wobble ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) = 0 := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Analytic.Wobble
  norm_num

/-- Zero departure at `2 ^ exp (π · i)`. -/
theorem departure_two_pow_euler_id_zero :
    FortyTwoI.Analytic.Departure ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) = 0 := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Analytic.Departure
  norm_num

/-- The nominal axis is fixed by the half-turn reflection at `2 ^ exp (π · i)`. -/
theorem lineReflect_two_pow_euler_id :
    FortyTwoI.Plane.reflect ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) =
      (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Plane.reflect
  norm_num

/-- The nominal point is fixed by the Klein tumble. -/
theorem kleinTumble_two_pow_euler_id :
    FortyTwoI.ConjugateWaveClosure.kleinTumble
      ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) =
      (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) := by
  rw [two_pow_euler_id_eq_half]
  rw [FortyTwoI.ConjugateWaveClosure.kleinTumble_eq]
  have hstar : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal ((1 / 2 : ℝ))
  rw [hstar]
  norm_num


/-- Half of Euler's rotation is the quarter turn: `exp (π·i/2) = i`, where
    `cos (π/2) = 0`. -/
theorem half_euler_rotation : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

theorem cos_half_euler_zero : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two

/-- At a `cos = 0` quarter turn on the unit circle, the Li pair contribution is
    `2` — its maximal positive value, the opposite of the negative-dominance
    condition `cos (n·arg z) ≥ 1/2`. -/
theorem liPair_re_eq_two_of_cos_zero {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ}
    (hcos : Real.cos ((n : ℝ) * Complex.arg z) = 0) : (liPair z n).re = 2 := by
  rw [liPair_def, inv_pow, liPair_re_eq, re_pow_eq_norm_pow_mul_cos, hz]
  norm_num [hcos]

end FortyTwoI.Analytic.EulerTwo

