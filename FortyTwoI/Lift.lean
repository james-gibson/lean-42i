import FortyTwoI.Plane
import Mathlib.Tactic.NormNum


/-!
# The 42i lift and its sign hazard (`0.26.0`)

`lift a z = a + z` is the coordinate lift of the local 42i origin.

- `lift (1/2) 0 = 1/2`, and `2 * lift (1/2) 0 = 1`;
- `lift (1/2) i = 1/2 + i`, whose real part is `1/2`;
- the preimage of `Re = 1/2` under the positive lift is `Re = 0`;
- the negative lift sends `0` to `-1/2`, and its preimage of `Re = 1/2` is `Re = 1`.

So a fact can invert under a negative lift unless the fact is lifted with the
same translation. The positive lift is the 42i nominal chart; the negative lift
is the dual chart. This is a coordinate statement, not a ζ/RH claim. The
repo-wide `h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.Lift

open FortyTwoI.Plane

/-- The 42i lift: translate the local origin by `a`. -/
noncomputable def lift (a z : ℂ) : ℂ := a + z

theorem lift_zero (a : ℂ) : lift a 0 = a := by
  simp [lift]

theorem lift_half_zero : lift (1 / 2 : ℂ) 0 = 1 / 2 := by
  simp [lift]

theorem two_lift_half_zero : 2 * lift (1 / 2 : ℂ) 0 = 1 := by
  norm_num [lift]

theorem lift_half_i : lift (1 / 2 : ℂ) Complex.I = (1 / 2 : ℂ) + Complex.I := by
  simp [lift]

theorem lift_half_i_re : (lift (1 / 2 : ℂ) Complex.I).re = 1 / 2 := by
  simp [lift]

theorem lift_re (a z : ℂ) : (lift a z).re = a.re + z.re := by
  simp [lift]

theorem lift_nominal (a : ℂ) (t : ℝ) :
    lift a ((t : ℂ) * Complex.I) = a + (t : ℂ) * Complex.I := by
  simp [lift]

theorem lift_half_preimage (z : ℂ) :
    (lift (1 / 2 : ℂ) z).re = 1 / 2 ↔ z.re = 0 := by
  rw [lift_re]
  have h1 : ((1 / 2 : ℂ).re = 1 / 2) := by norm_num
  rw [h1]
  constructor <;> intro h <;> linarith

theorem lift_neg_half_zero : lift (-1 / 2 : ℂ) 0 = -1 / 2 := by
  simp [lift]

theorem lift_neg_half_inverts :
    (lift (-1 / 2 : ℂ) 0).re = -1 / 2 := by
  simp [lift]

theorem lift_neg_half_preimage (z : ℂ) :
    (lift (-1 / 2 : ℂ) z).re = 1 / 2 ↔ z.re = 1 := by
  rw [lift_re]
  have h1 : ((-1 / 2 : ℂ).re = -1 / 2) := by norm_num
  rw [h1]
  constructor <;> intro h <;> linarith

structure LiftLayer : Prop where
  lift_zero : ∀ a : ℂ, lift a 0 = a
  lift_half_zero : lift (1 / 2 : ℂ) 0 = 1 / 2
  two_lift_half_zero : 2 * lift (1 / 2 : ℂ) 0 = 1
  lift_half_i : lift (1 / 2 : ℂ) Complex.I = (1 / 2 : ℂ) + Complex.I
  lift_half_i_re : (lift (1 / 2 : ℂ) Complex.I).re = 1 / 2
  lift_re : ∀ a z : ℂ, (lift a z).re = a.re + z.re
  lift_nominal : ∀ (a : ℂ) (t : ℝ),
    lift a ((t : ℂ) * Complex.I) = a + (t : ℂ) * Complex.I
  lift_half_preimage : ∀ z : ℂ,
    (lift (1 / 2 : ℂ) z).re = 1 / 2 ↔ z.re = 0
  lift_neg_half_zero : lift (-1 / 2 : ℂ) 0 = -1 / 2
  lift_neg_half_inverts : (lift (-1 / 2 : ℂ) 0).re = -1 / 2
  lift_neg_half_preimage : ∀ z : ℂ,
    (lift (-1 / 2 : ℂ) z).re = 1 / 2 ↔ z.re = 1

theorem lift_layer : LiftLayer where
  lift_zero := lift_zero
  lift_half_zero := lift_half_zero
  two_lift_half_zero := two_lift_half_zero
  lift_half_i := lift_half_i
  lift_half_i_re := lift_half_i_re
  lift_re := lift_re
  lift_nominal := lift_nominal
  lift_half_preimage := lift_half_preimage
  lift_neg_half_zero := lift_neg_half_zero
  lift_neg_half_inverts := lift_neg_half_inverts
  lift_neg_half_preimage := lift_neg_half_preimage

end FortyTwoI.Lift
