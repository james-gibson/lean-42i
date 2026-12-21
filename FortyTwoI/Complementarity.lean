import FortyTwoI.ParabolicVertex
import FortyTwoI.Prepayment
import FortyTwoI.Plane
import FortyTwoI.Ordinal

/-!
# Null complementarity invariants (`0.10.0`)

Makes explicit the distinction that `0.9.0` left as prose: the null **axis** and a
zero **sign** are complementary invariants of different structures.

- The null axis exists: `ordinalState s = .null` exactly when `Wobble s = 0`.
- No zero sign exists: every `NullOrdinality.sign` is `±1`, and `flip` has no
  fixed point.
- The parabolic vertex is sign-invariant: `ParadoxicalStationary` is equivalent
  for every pair of `SignOrdinality`s, so `h_bridge` transports across a sign
  flip without changing its content.
- A live `0.8.0` `MirrorProxyGrant` does not survive a flip of its active null
  orientation.

This is a checked component, not the `riemann-invariance-42i` target. No
analytic bridge is discharged here; the repo-wide `H_bridge` hypothesis in
`Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.Complementarity

open FortyTwoI.Ordinal
open FortyTwoI.ParabolicVertex
open FortyTwoI.Plane
open FortyTwoI.Prepayment

/-- Stationarity is exactly the vertex: for either sign, `timeGradient = 0` iff
    the real coordinate is the operational zero `1/2`. -/
theorem paradoxicalStationary_iff_half (σ : SignOrdinality) (s : ℂ) :
    ParadoxicalStationary σ s ↔ s.re = 1 / 2 := by
  cases σ <;>
    unfold ParadoxicalStationary timeGradient SignOrdinality.toReal operationalZero <;>
    constructor <;> intro h <;> linarith

/-- Every pair of sign ordinalities gives the same stationarity condition. -/
theorem stationary_iff_sign (σ τ : SignOrdinality) (s : ℂ) :
    ParadoxicalStationary σ s ↔ ParadoxicalStationary τ s :=
  (paradoxicalStationary_iff_half σ s).trans (paradoxicalStationary_iff_half τ s).symm

/-- A bridge stated for one sign transports to any other sign, so `h_bridge` is
    not sensitive to a flip between the two existing ordinalities. -/
theorem bridge_transport (c : ParabolicCarrier) (s : ℂ) (σ τ : SignOrdinality)
    (h : c.calibrated ∧ c.cancellationHolds → ParadoxicalStationary σ s) :
    c.calibrated ∧ c.cancellationHolds → ParadoxicalStationary τ s :=
  fun hc => (stationary_iff_sign σ τ s).mp (h hc)

/-- `ordinalState` reads `null` exactly when the wobble vanishes. -/
theorem ordinalState_null_iff_wobble_zero (s : ℂ) :
    ordinalState s = .null ↔ Wobble s = 0 := by
  unfold ordinalState
  by_cases h : Wobble s = 0 <;> simp [h]

/-- The null state is the nominal plane `Re(s) = 1/2`. -/
theorem ordinalState_null_iff_onNominalPlane (s : ℂ) :
    ordinalState s = .null ↔ OnNominalPlane s :=
  (ordinalState_null_iff_wobble_zero s).trans (onNominalPlane_iff_wobble_zero s).symm

/-- The null axis is inhabited. -/
theorem null_axis_exists : ∃ s : ℂ, ordinalState s = .null := by
  refine ⟨(1 / 2 : ℂ), ?_⟩
  rw [ordinalState_null_iff_onNominalPlane]
  unfold OnNominalPlane
  norm_num

/-- No `NullOrdinality` has a zero sign. -/
theorem null_sign_ne_zero (o : NullOrdinality) : o.sign ≠ 0 := by
  rcases o.valid with h | h <;> simp [h]

/-- There is no zero sign: the orientation involution is fixed-point-free. -/
theorem no_zero_sign : ¬ ∃ o : NullOrdinality, o.sign = 0 := by
  rintro ⟨o, ho⟩
  exact null_sign_ne_zero o ho

/-- Flipping a null orientation never returns the same orientation. -/
theorem flip_fixed_point_free (o : NullOrdinality) : o.flip ≠ o := by
  intro h
  have hs : o.sign = -o.sign := by
    have := congrArg NullOrdinality.sign h
    simpa [NullOrdinality.flip] using this.symm
  have hzero : o.sign = 0 := by linarith
  exact null_sign_ne_zero o hzero

/-- A live `0.8.0` grant matches its active sign; flipping the active null
    orientation therefore breaks the match. -/
theorem flip_breaks_live_grant (g : MirrorProxyGrant) :
    g.slot.ordinality.sign ≠ g.activeOrd.flip.sign := by
  intro h
  have hlive : g.slot.ordinality.sign = g.activeOrd.sign := g.signMatches
  have hflip : g.activeOrd.flip.sign = -g.activeOrd.sign := rfl
  rw [hflip] at h
  have hzero : g.activeOrd.sign = 0 := by linarith
  exact null_sign_ne_zero g.activeOrd hzero

/-- The invariants that make the null axis and a zero sign complementary. -/
structure NullComplementarity where
  axis_exists : ∃ s : ℂ, ordinalState s = .null
  no_zero_sign : ¬ ∃ o : NullOrdinality, o.sign = 0
  flip_fixed_point_free : ∀ o : NullOrdinality, o.flip ≠ o
  bridge_sign_invariant :
    ∀ (c : ParabolicCarrier) (s : ℂ) (σ τ : SignOrdinality),
      (c.calibrated ∧ c.cancellationHolds → ParadoxicalStationary σ s) →
      (c.calibrated ∧ c.cancellationHolds → ParadoxicalStationary τ s)
  live_grant_flip_revoked :
    ∀ g : MirrorProxyGrant, g.slot.ordinality.sign ≠ g.activeOrd.flip.sign

/-- Checked `0.10.0` complementarity record. -/
theorem null_complementarity_invariant : NullComplementarity where
  axis_exists := null_axis_exists
  no_zero_sign := no_zero_sign
  flip_fixed_point_free := flip_fixed_point_free
  bridge_sign_invariant := bridge_transport
  live_grant_flip_revoked := flip_breaks_live_grant

end FortyTwoI.Complementarity
