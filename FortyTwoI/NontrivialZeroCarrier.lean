import FortyTwoI.ThurstonGeometries

/-!
# Nontrivial zeros as carriers on the critical line (`0.32.0`)

The referent behind the wobble/heat/surgery thread: a *nontrivial* zero of ζ is a
point on the critical line `Re = 1/2` with a signed imaginary part (the
conjugate-pair sign `±γ`); a *trivial* zero is one of the negative even integers
`-2, -4, ...` that the Γ-factor poles cancel inside ξ.

This is a **notation** layer, not an RH result:

- `point_on_line` / `point_wobble_zero`: a carrier sits on the line at wobble 0.
  This is a tautology of the carrier — RH is the claim that every *actual* ζ zero
  is of this form, which is **assumed, not proved**.
- `reflect_point_on_line` / `reflect_flips_gamma`: the functional-equation
  reflection `s ↦ 1 - s` keeps a line-point on the line and flips `γ ↦ -γ` — the
  nontrivial zeros pair among themselves (with `1 - ρ` and the conjugate `ρ̄`).
- `trivial_wobble_nonzero` / `trivial_reflect_off_line`: a trivial-zero point is
  off the line, and reflecting it (`-2n ↦ 1 + 2n`) does **not** land on the line —
  so the trivial zeros do *not* invert with the nontrivial ones. The trivial zeros
  are the Γ-seam (a pole cancels the ζ zero), so ξ's only zeros are the nontrivial
  ones and only those carry the reflection symmetry.

No ζ is imported and nothing here discharges the Riemann Hypothesis. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.NontrivialZeroCarrier

open FortyTwoI.Plane
open FortyTwoI.TruthStatus

/-- A (declared) nontrivial-zero carrier: a point on the critical line `Re = 1/2` with
signed imaginary part `gamma` (the conjugate-pair sign). This is *notation only*: it does
not assert that any actual zeta zero is of this form — that assertion is the Riemann
Hypothesis itself. -/
structure Carrier where
  gamma : ℝ

/-- The point `1/2 + i·gamma` of a carrier. -/
noncomputable def point (c : Carrier) : ℂ :=
  (1 / 2 : ℂ) + (c.gamma : ℂ) * Complex.I

/-- A (declared) trivial-zero carrier: the negative even integers `-2, -4, ...`, the
zeros of ζ cancelled by the Γ-poles (there is no ζ here; the point is named, not derived). -/
noncomputable def trivialZero (n : ℕ) : ℂ :=
  -((2 * (n + 1) : ℝ) : ℂ)

/-- A carrier sits on the critical line (a tautology of the carrier, not RH). -/
theorem point_on_line (c : Carrier) : OnNominalPlane (point c) := by
  unfold OnNominalPlane point
  simp

/-- A carrier has zero wobble. -/
theorem point_wobble_zero (c : Carrier) : Wobble (point c) = 0 := by
  unfold Wobble signedDeparture point
  simp

/-- The functional-equation reflection keeps a line-point on the line. -/
theorem reflect_point_on_line (c : Carrier) :
    OnNominalPlane (reflect (point c)) := by
  unfold OnNominalPlane reflect point
  simp
  norm_num

/-- Reflection flips the imaginary part: the conjugate partner `1/2 - i·gamma`. -/
theorem reflect_flips_gamma (c : Carrier) :
    (reflect (point c)).im = -c.gamma := by
  unfold reflect point
  simp

/-- A trivial-zero point is off the line: nonzero wobble. -/
theorem trivial_wobble_nonzero (n : ℕ) : Wobble (trivialZero n) ≠ 0 := by
  intro h
  have hz : signedDeparture (trivialZero n) = 0 := abs_eq_zero.mp h
  unfold signedDeparture trivialZero at hz
  simp only [Complex.ofReal_re, Complex.neg_re] at hz
  have hpos : (0 : ℝ) < 2 * (n + 1) := by positivity
  linarith

/-- Reflecting a trivial-zero point does NOT land on the line: trivial zeros do not
invert with the nontrivial ones. -/
theorem trivial_reflect_off_line (n : ℕ) :
    ¬ OnNominalPlane (reflect (trivialZero n)) := by
  intro h
  unfold OnNominalPlane reflect trivialZero at h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h
  have hpos : (0 : ℝ) < 2 * (n + 1) := by positivity
  linarith

structure NontrivialZeroCarrierLayer : Prop where
  point_on_line : ∀ c : Carrier, OnNominalPlane (point c)
  point_wobble_zero : ∀ c : Carrier, Wobble (point c) = 0
  reflect_point_on_line : ∀ c : Carrier, OnNominalPlane (reflect (point c))
  reflect_flips_gamma : ∀ c : Carrier, (reflect (point c)).im = -c.gamma
  trivial_wobble_nonzero : ∀ n : ℕ, Wobble (trivialZero n) ≠ 0
  trivial_reflect_off_line : ∀ n : ℕ, ¬ OnNominalPlane (reflect (trivialZero n))

theorem nontrivial_zero_carrier_layer : NontrivialZeroCarrierLayer where
  point_on_line := point_on_line
  point_wobble_zero := point_wobble_zero
  reflect_point_on_line := reflect_point_on_line
  reflect_flips_gamma := reflect_flips_gamma
  trivial_wobble_nonzero := trivial_wobble_nonzero
  trivial_reflect_off_line := trivial_reflect_off_line

end FortyTwoI.NontrivialZeroCarrier
