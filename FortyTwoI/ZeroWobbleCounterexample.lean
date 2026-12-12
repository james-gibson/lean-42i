import FortyTwoI.CarrierBridge
import Mathlib.Tactic.Linarith

/-!
# Zero-wobble exclusion is not universal (`0.25.0`)

The proposed `zero_wobble_exclusion` says, for every `GroundedCarrier c` and every
point in the critical strip,

```text
CarrierZero c s ↔ s.re = 1/2
```

The forward direction is a theorem of the carrier structure. The reverse is not.
This module gives a valid `GroundedCarrier` whose charges are
`max (±signedDeparture, 0) + 1`; it has no carrier zeros, yet at `s = 1/2` the
right-hand side is true. Therefore the universal exclusion is false and cannot
be an axiom of the ledger. It remains an assumption about a *specific* carrier,
not a universal fact. No ζ/RH bridge is claimed.
-/


namespace FortyTwoI.Counterexample
open FortyTwoI.CarrierBridge
open FortyTwoI.Plane

noncomputable def charge (s : ℂ) : ℝ := max (signedDeparture s) 0 + 1
noncomputable def dualCharge (s : ℂ) : ℝ := max (-signedDeparture s) 0 + 1

theorem charge_sub_dual (s : ℂ) :
    charge s - dualCharge s = signedDeparture s := by
  unfold charge dualCharge
  rcases le_total 0 (signedDeparture s) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

noncomputable def carrier : GroundedCarrier where
  charge := charge
  dualCharge := dualCharge
  calibrated := by
    intro s
    exact (charge_sub_dual s).symm
  reflect_swaps := by
    intro s
    constructor <;> simp [charge, dualCharge, signedDeparture_reflect]
  charge_nonneg := by intro s; unfold charge; positivity
  dualCharge_nonneg := by intro s; unfold dualCharge; positivity
  null_ground := by
    intro s h
    have h1 : 0 ≤ max (signedDeparture s) 0 := le_max_right _ _
    have h2 : 0 ≤ max (-signedDeparture s) 0 := le_max_right _ _
    unfold charge dualCharge at h
    linarith
  ordinal_floor := by
    intro s hz
    rcases hz with ⟨hc, hdc⟩
    change charge s = 0 at hc
    have h1 : 0 ≤ max (signedDeparture s) 0 := le_max_right _ _
    unfold charge at hc
    linarith

/-- The proposed universal exclusion. -/
def ZeroWobbleExclusion (c : GroundedCarrier) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    (CarrierZero c.toFoldedCarrier s ↔ s.re = 1 / 2)

theorem carrier_notZero_half :
    ¬ CarrierZero carrier.toFoldedCarrier ((1 / 2 : ℝ) : ℂ) := by
  intro hz
  rcases hz with ⟨hc, hdc⟩
  change charge ((1 / 2 : ℝ) : ℂ) = 0 at hc
  unfold charge at hc
  have hsd : signedDeparture ((1 / 2 : ℝ) : ℂ) = 0 := by simp [signedDeparture]
  rw [hsd] at hc
  norm_num at hc

theorem carrier_not_exclusion : ¬ ZeroWobbleExclusion carrier := by
  intro h
  have hz : CarrierZero carrier.toFoldedCarrier ((1 / 2 : ℝ) : ℂ) :=
    (h ((1 / 2 : ℝ) : ℂ) (by norm_num) (by norm_num)).mpr rfl
  exact carrier_notZero_half hz

theorem zero_wobble_exclusion_not_universal :
    ¬ ∀ c : GroundedCarrier, ZeroWobbleExclusion c := by
  intro h
  exact carrier_not_exclusion (h carrier)

structure CounterexampleLayer : Prop where
  carrier_exists : ∃ c : GroundedCarrier, ¬ ZeroWobbleExclusion c
  not_universal : ¬ ∀ c : GroundedCarrier, ZeroWobbleExclusion c

theorem counterexample_layer : CounterexampleLayer where
  carrier_exists := ⟨carrier, carrier_not_exclusion⟩
  not_universal := zero_wobble_exclusion_not_universal

end FortyTwoI.Counterexample
