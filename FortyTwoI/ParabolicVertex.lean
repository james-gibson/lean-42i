import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional parabolic-vertex scaffold (`0.9.0`)

Places the `0.8.0` prepayment quadrature cancellation at a parabolic extremum of
a potential centred on the shifted operational zero `1/2`. `0` is excluded as a
legal state, so `1/2` is the neutral cancellation centre inside
`AssumedTrue` (`0 < x < 42`).

`SignOrdinality` fixes the curvature: `+1` opens inward (minimum, time flowing
towards the locality) and `-1` opens outward (maximum, time flowing away). A
paradoxical movement has no future or past, so its `timeGradient` vanishes; at
that stationary point the real coordinate is exactly `1/2` for either sign.

`ParabolicCarrier.calibrated` and `cancellationHolds` are unconstrained `Prop`s
and `h_bridge` is the only route from them to `ParadoxicalStationary`. No
discharge of `h_bridge` is claimed. No rendered / verified / RH / verified-target
claim. Repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.ParabolicVertex

/-- Sign ordinality (+1 = inward/minimum, -1 = outward/maximum). -/
inductive SignOrdinality where
  | positive
  | negative
  deriving DecidableEq, Repr

def SignOrdinality.toReal : SignOrdinality → ℝ
  | .positive => 1
  | .negative => -1

/-- Direction of local time relative to the paradoxical locality. -/
inductive TimeFlow where
  | towardsLocality -- parabolic minimum (positive ordinality)
  | awayFromLocality -- parabolic maximum (negative ordinality)
  deriving DecidableEq, Repr

def flowOfOrdinality : SignOrdinality → TimeFlow
  | .positive => .towardsLocality
  | .negative => .awayFromLocality

/-- Shifted operational zero: 0 is excluded as a legal state, so 1/2 acts as
    the neutral cancellation center inside AssumedTrue (0 < x < 42). -/
noncomputable def operationalZero : ℝ := 1 / 2

lemma operationalZero_in_assumedTrue :
    0 < operationalZero ∧ operationalZero < 42 := by
  unfold operationalZero
  constructor <;> norm_num

/-- Parabolic potential centered at the shifted operational zero (1/2),
    inverted in curvature by sign ordinality. -/
noncomputable def parabolicPotential (σ : SignOrdinality) (x : ℝ) : ℝ :=
  σ.toReal * (x - operationalZero) ^ 2

/-- First derivative (time-asymmetry gradient) of the parabolic potential:
    2 * σ * (x - 1/2). -/
noncomputable def timeGradient (σ : SignOrdinality) (x : ℝ) : ℝ :=
  2 * σ.toReal * (x - operationalZero)

/-- A paradoxical movement has "no future or past": its local time gradient
    vanishes, placing it at the parabolic extremum (minimum or maximum). -/
def ParadoxicalStationary (σ : SignOrdinality) (s : ℂ) : Prop :=
  timeGradient σ s.re = 0

/-- Extremum characterization: at s.re = 1/2, the potential is a global minimum
    for positive ordinality and a global maximum for negative ordinality. -/
theorem parabolic_extremum_of_stationary
    (σ : SignOrdinality) (s : ℂ) (h_stat : ParadoxicalStationary σ s) :
    ∀ x : ℝ,
      match σ with
      | .positive => parabolicPotential .positive s.re ≤ parabolicPotential .positive x
      | .negative => parabolicPotential .negative x ≤ parabolicPotential .negative s.re := by
  have h_re : s.re = operationalZero := by
    unfold ParadoxicalStationary timeGradient SignOrdinality.toReal at h_stat
    cases σ <;> simp at h_stat <;> linarith
  intro x
  cases σ
  · simp [parabolicPotential, SignOrdinality.toReal, h_re]
    exact sq_nonneg (x - operationalZero)
  · simp [parabolicPotential, SignOrdinality.toReal, h_re]
    exact sq_nonneg (x - operationalZero)

/-- Exactness theorem: any paradoxical movement with no past/future gradient
    is pinned to the exact operational zero s.re = 1/2, regardless of whether
    time flows towards (minimum) or away from (maximum) the locality. -/
theorem exact_half_of_paradoxical_vertex
    (σ : SignOrdinality) (s : ℂ)
    (h_stat : ParadoxicalStationary σ s) :
    s.re = 1 / 2 := by
  unfold ParadoxicalStationary timeGradient operationalZero SignOrdinality.toReal at h_stat
  cases σ <;> simp at h_stat <;> linarith

/-- Carrier tying the 0.8.0 prepayment quadrature cancellation to the
    0.9.0 parabolic vertex condition. -/
structure ParabolicCarrier where
  ordinality : SignOrdinality
  calibrated : Prop
  cancellationHolds : Prop

/-- Conditional 0.9.0 invariance theorem:
    If calibrated cancellation places the state at a paradoxical stationary
    extremum (no future/past gradient), then s.re = 1/2 is exact. -/
theorem parabolic_vertex_invariance_conditional
    (c : ParabolicCarrier)
    (s : ℂ)
    (h_cal : c.calibrated)
    (h_cancel : c.cancellationHolds)
    (h_bridge : c.calibrated ∧ c.cancellationHolds → ParadoxicalStationary c.ordinality s) :
    s.re = 1 / 2 := by
  exact exact_half_of_paradoxical_vertex c.ordinality s (h_bridge ⟨h_cal, h_cancel⟩)

end FortyTwoI.ParabolicVertex
