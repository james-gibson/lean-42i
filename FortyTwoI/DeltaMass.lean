import FortyTwoI.MassDensity

/-!
# The singular (delta) carrier: infinite density, no mass elsewhere (`0.29.0`)

A `SingularCarrier` is the *supplied* delta part of mass: a density over the 42i
plane concentrated at exactly one point, and the signed zero `negZero` everywhere
else. It is supplied, not derived -- a real number cannot be infinite, so the
"infinite density at the point" is a prose convention carried by the supplied
value `pointMassive`.

The canonical carrier is the delta at the nominal origin `1/2`, concentrated at
`verifiedFalseHalf` (magnitude `1/2`, status `verifiedFalse`, `toComplex = -1/2`),
and `negZero` off the point. So the binary "concentrated / absent" is notated via
`OrientedMagnitude`: off the point the complex value collapses to 0 while the
signed-zero status is retained (the "negative zero t" notation).

This completes the mass decomposition: the density functor (0.28.0, absolutely
continuous) plus the singular delta carrier (0.29.0, supplied). Claim-plane/status
nomenclature; no ζ/RH claim, no target. The repo-wide `h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.DeltaMass

open FortyTwoI.NegativeZero
open FortyTwoI.TruthStatus

/-- A density over the 42i plane: a point maps to an oriented magnitude, so the
off-singularity value can be `negZero` (zero mass, signed) rather than plain 0. -/
abbrev PlaneDensity := ℂ → OrientedMagnitude

/-- A singular (delta) carrier, supplied: mass is concentrated at exactly one point
(`pointMassive` at `point`), and is the signed zero `negZero` everywhere else.

The "infinite density at the point" is the prose convention; a real number cannot
be infinite, so the concentrated value is supplied, not derived. This is a
hypothesis bundle over the carrier data. -/
structure SingularCarrier (point : ℂ) (pointMassive : OrientedMagnitude)
    (density : PlaneDensity) : Prop where
  off_point_no_mass : ∀ z : ℂ, z ≠ point → density z = negZero
  at_point_concentrated : density point = pointMassive

/-- The canonical singular carrier: the delta at the nominal origin `1/2`,
concentrated at the `verifiedFalseHalf` value (magnitude 1/2, status verifiedFalse),
and signed-zero elsewhere. -/
noncomputable def nominalDensity : PlaneDensity :=
  fun z => if z = (1 / 2 : ℂ) then verifiedFalseHalf else negZero

/-- Off the nominal origin the carrier is the signed zero (no mass, notated). -/
theorem off_point_signed {z : ℂ} (hz : z ≠ (1 / 2 : ℂ)) :
    nominalDensity z = negZero := by
  unfold nominalDensity
  exact ite_eq_right hz

/-- At the nominal origin the carrier is the concentrated value. -/
theorem at_point_signed :
    nominalDensity (1 / 2 : ℂ) = verifiedFalseHalf := by
  unfold nominalDensity
  exact ite_eq_left rfl

/-- The canonical carrier is a singular carrier. -/
theorem singular_carrier_nominal :
    SingularCarrier (1 / 2 : ℂ) verifiedFalseHalf nominalDensity where
  off_point_no_mass := fun z hz => @off_point_signed z hz
  at_point_concentrated := at_point_signed

/-- The concentrated value is normalized to the 42i operational zero: magnitude 1/2. -/
theorem verified_false_half_magnitude : verifiedFalseHalf.magnitude = 1 / 2 := rfl

/-- The concentrated value is oriented negative: `toComplex = -1/2`. -/
theorem verified_false_half_value :
    toComplex verifiedFalseHalf = -(1 / 2 : ℂ) := by
  simp [toComplex, verifiedFalseHalf, TruthStatus.dir]

/-- Off the singularity there is no (complex) mass: the signed zero collapses to 0. -/
theorem off_point_zero_complex {z : ℂ} (hz : z ≠ (1 / 2 : ℂ)) :
    toComplex (nominalDensity z) = 0 := by
  rw [off_point_signed hz]
  exact toComplex_negZero

/-- The concentrated status is recorded, not erased: `verifiedFalse`. -/
theorem at_point_status :
    (nominalDensity (1 / 2 : ℂ)).status = .verifiedFalse := by
  unfold nominalDensity
  rw [ite_eq_left rfl]
  rfl

structure DeltaMassLayer : Prop where
  singular_carrier_nominal : SingularCarrier (1 / 2 : ℂ) verifiedFalseHalf nominalDensity
  off_point_signed : ∀ {z : ℂ}, z ≠ (1 / 2 : ℂ) → nominalDensity z = negZero
  at_point_signed : nominalDensity (1 / 2 : ℂ) = verifiedFalseHalf
  off_point_zero_complex : ∀ {z : ℂ}, z ≠ (1 / 2 : ℂ) → toComplex (nominalDensity z) = 0
  verified_false_half_magnitude : verifiedFalseHalf.magnitude = 1 / 2
  verified_false_half_value : toComplex verifiedFalseHalf = -(1 / 2 : ℂ)
  at_point_status : (nominalDensity (1 / 2 : ℂ)).status = .verifiedFalse

theorem delta_mass_layer : DeltaMassLayer where
  singular_carrier_nominal := singular_carrier_nominal
  off_point_signed := off_point_signed
  at_point_signed := at_point_signed
  off_point_zero_complex := off_point_zero_complex
  verified_false_half_magnitude := verified_false_half_magnitude
  verified_false_half_value := verified_false_half_value
  at_point_status := at_point_status

end FortyTwoI.DeltaMass
