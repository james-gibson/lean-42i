import FortyTwoI.Plane

namespace FortyTwoI.CarrierBridge

open FortyTwoI.Plane

/-- A discrete carrier associating each complex point with a folded charge
    and its dual across the 1/2 involution. -/
structure FoldedCarrier where
  charge : ℂ → ℝ
  dualCharge : ℂ → ℝ
  /-- Calibration (H_cal): signed departure from 1/2 matches the charge discrepancy. -/
  calibrated : ∀ s : ℂ, signedDeparture s = charge s - dualCharge s
  /-- Involution consistency: reflecting across 1/2 swaps charge and dualCharge. -/
  reflect_swaps : ∀ s : ℂ, charge (reflect s) = dualCharge s ∧ dualCharge (reflect s) = charge s

/-- A point is a carrier zero when both folded charges vanish. -/
def CarrierZero (c : FoldedCarrier) (s : ℂ) : Prop :=
  c.charge s = 0 ∧ c.dualCharge s = 0

/-- 1. Reflection closure: reflecting a carrier zero yields a carrier zero. -/
theorem carrierZero_reflect (c : FoldedCarrier) (s : ℂ)
    (hz : CarrierZero c s) : CarrierZero c (reflect s) := by
  rcases hz with ⟨hc, hdc⟩
  rcases c.reflect_swaps s with ⟨h1, h2⟩
  exact ⟨by rw [h1, hdc], by rw [h2, hc]⟩

/-- 2. Left barrier: calibration forces zero departure (hence 1/2 ≤ s.re) at every carrier zero. -/
theorem carrierZero_left_barrier (c : FoldedCarrier) (s : ℂ)
    (hz : CarrierZero c s) : 1 / 2 ≤ s.re := by
  have hcal := c.calibrated s
  rcases hz with ⟨hc, hdc⟩
  rw [hc, hdc, sub_zero] at hcal
  unfold signedDeparture at hcal
  linarith

/-- Assembly: any calibrated, involution-consistent FoldedCarrier is 42i-balanced. -/
theorem carrier_is_balanced (c : FoldedCarrier) : Is42iBalanced (CarrierZero c) where
  reflect_closed := carrierZero_reflect c
  left_barrier := carrierZero_left_barrier c

/-- Corollary: every zero of a FoldedCarrier lies on the nominal plane Re(s) = 1/2. -/
theorem carrierZero_on_nominal_plane (c : FoldedCarrier) {s : ℂ}
    (hz : CarrierZero c s) : OnNominalPlane s :=
  onNominalPlane_of_balanced (carrier_is_balanced c) hz

/-- `FoldedCarrier` + non-negative charges + `null` ground + `ordinalState` floor. -/
structure GroundedCarrier extends FoldedCarrier where
  charge_nonneg : ∀ s : ℂ, 0 ≤ charge s
  dualCharge_nonneg : ∀ s : ℂ, 0 ≤ dualCharge s
  null_ground : ∀ s : ℂ, charge s + dualCharge s = 0 → CarrierZero toFoldedCarrier s
  ordinal_floor : ∀ s : ℂ, CarrierZero toFoldedCarrier s → ordinalState s = .null

/-- `GroundedCarrier` retains `Is42iBalanced`. -/
theorem grounded_carrier_is_balanced (c : GroundedCarrier) :
    Is42iBalanced (CarrierZero c.toFoldedCarrier) :=
  carrier_is_balanced c.toFoldedCarrier

/-- Every `GroundedCarrier` zero lies on nominal plane Re(s) = 1/2. -/
theorem groundedCarrierZero_on_nominal_plane (c : GroundedCarrier) {s : ℂ}
    (hz : CarrierZero c.toFoldedCarrier s) : OnNominalPlane s :=
  carrierZero_on_nominal_plane c.toFoldedCarrier hz

/-- Sum-zero + non-negativity imply `CarrierZero`. -/
theorem carrierZero_of_sum_zero (c : GroundedCarrier) (s : ℂ)
    (hsum : c.charge s + c.dualCharge s = 0) : CarrierZero c.toFoldedCarrier s :=
  c.null_ground s hsum

/-- `CarrierZero` reads `ordinalState` as `null`. -/
theorem ordinalState_null_of_carrierZero (c : GroundedCarrier) (s : ℂ)
    (hz : CarrierZero c.toFoldedCarrier s) : ordinalState s = .null :=
  c.ordinal_floor s hz

end FortyTwoI.CarrierBridge
