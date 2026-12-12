import FortyTwoI.Analytic
import FortyTwoI.CarrierBridge
import Mathlib.Tactic.NormNum


/-!
# Conditional bridge input (`0.23.0`)

The native 42i-through-itself composition:

- a `GroundedCarrier` proves `CarrierZero c s → OnNominalPlane s`;
- `BridgeInput` supplies the bridge
  `h_bridge : NontrivialZero s ↔ CarrierZero c.toFoldedCarrier s`;
- `bridge_input_conditional` composes them to `s.re = 1/2`.

The default charge is forward time: `qa = +1`, `qb = -1`, `qa + qb = 0`. This
is a conditional version: `h_bridge` is supplied, not proved. No upstream proof
is used, and the Riemann target remains unproved. The repo-wide `h_pos_sign`
`sorry` in `Analytic` remains.
-/

namespace FortyTwoI.Bridge

open FortyTwoI
open FortyTwoI.Analytic
open FortyTwoI.CarrierBridge
open FortyTwoI.Plane

/-- The default charge of forward time: `+1` proactive, `-1` reactive. -/
def forwardTimeCharge : PlaneChargeInvolution where
  qa := 1
  qb := -1
  folded := by norm_num

theorem forwardTimeCharge_qa : forwardTimeCharge.qa = 1 := rfl
theorem forwardTimeCharge_qb : forwardTimeCharge.qb = -1 := rfl
theorem forwardTimeCharge_folded : forwardTimeCharge.qa + forwardTimeCharge.qb = 0 :=
  forwardTimeCharge.folded

/-- A 42i carrier plus the supplied bridge from nontrivial zeta zeros to carrier zeros. -/
structure BridgeInput where
  carrier : GroundedCarrier
  bridge : ∀ s : ℂ, NontrivialZero s ↔ CarrierZero carrier.toFoldedCarrier s
  charge : PlaneChargeInvolution := forwardTimeCharge

theorem bridge_input_charge_folded (input : BridgeInput) :
    input.charge.qa + input.charge.qb = 0 :=
  input.charge.folded

/-- 42i through itself: the carrier supplies the 42i half, the bridge input supplies
    the zero-to-carrier half, and the composition lands on `Re(s) = 1/2`. -/
theorem bridge_input_conditional
    (input : BridgeInput) (s : ℂ) (hs : NontrivialZero s) :
    s.re = 1 / 2 := by
  have h := riemann_invariance_42i_grounded input.carrier input.bridge s hs
  simpa [OnNominalPlane] using h

end FortyTwoI.Bridge
