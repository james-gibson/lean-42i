import FortyTwoI.WobbleBridge

/-!
# Ledger bridge: concrete zero predicate and the discharge shape

This binds the wobble-wave vocabulary to Mathlib's `riemannZeta` and records
what the ledger target needs: `H_cal` and the margin positivity are discharged
here; `H_bridge` (zero wobble at every non-trivial zero) is the open core, and
supplying it closes `riemann_invariance_42i`.

No `sorry`, no custom `axiom`.
-/

namespace FortyTwoI.LedgerBridge

open FortyTwoI.ConjugateWaveClosure

/-- Concrete nontrivial zero predicate bound directly to Mathlib's `riemannZeta`. -/
def NontrivialZetaZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

/-- The concrete predicate is the analytic one: the strip already excludes `s = 1`. -/
theorem nontrivialZetaZero_iff (s : ℂ) :
    NontrivialZetaZero s ↔ FortyTwoI.Analytic.NontrivialZero s := by
  unfold NontrivialZetaZero FortyTwoI.Analytic.NontrivialZero
  constructor
  · rintro ⟨hζ, hpos, hlt⟩
    exact ⟨hζ, fun h1 => by rw [h1] at hlt; simp at hlt, hpos, hlt⟩
  · rintro ⟨hζ, _, hpos, hlt⟩
    exact ⟨hζ, hpos, hlt⟩

/-- 1. `H_cal`: Every nontrivial zeta zero sits strictly inside the [2, π, 7²e] margin. -/
theorem H_cal_closed (s : ℂ) (hs : NontrivialZetaZero s) :
    normalizedWobble defaultMarginVector s < 1 :=
  strip_zero_within_margin s hs.2.1 hs.2.2

/-- 2. `h_pos_sign`: Strict positivity of the [2, π, 7²e] calibration scale. -/
theorem h_pos_sign_closed : 0 < wobbleMargin defaultMarginVector :=
  defaultMargin_pos

/-- 3. `H_zero_symmetry` (Analytic symmetry obligation):
    Nontrivial zeros are closed under horizontal functional-equation reflection s ↦ 1 - conj s. -/
def H_zero_symmetry : Prop :=
  ∀ s : ℂ, NontrivialZetaZero s → NontrivialZetaZero (1 - starRingEnd ℂ s)

/-- The symmetry obligation holds, combining the functional-equation symmetry
    `s ↦ 1 - s` with the conjugation symmetry of `ζ`. -/
theorem h_zero_symmetry : H_zero_symmetry := by
  intro s hs
  have hs' : FortyTwoI.Analytic.NontrivialZero s := (nontrivialZetaZero_iff s).mp hs
  have h1 : FortyTwoI.Analytic.NontrivialZero (1 - s) :=
    FortyTwoI.Analytic.h_zero_symmetry s hs'
  have h2 : NontrivialZetaZero (1 - s) := (nontrivialZetaZero_iff _).mpr h1
  have h3 : NontrivialZetaZero (starRingEnd ℂ (1 - s)) := by
    rcases h2 with ⟨hζ, hpos, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [riemannZeta_conj, hζ]
      simp
    · simpa using hpos
    · simpa using hlt
  simpa using h3

/-- 4. `H_bridge` (Open RH core):
    Every nontrivial zero of `riemannZeta` has zero wobble (Re(s) = 1/2). -/
def H_bridge : Prop :=
  ∀ s : ℂ, NontrivialZetaZero s → Wobble s = 0

/-- Ledger discharge theorem:
    `H_cal` and `h_pos_sign` are already discharged internally; supplying `H_bridge`
    (optionally alongside `H_zero_symmetry`) closes `riemann_invariance_42i NontrivialZetaZero`. -/
theorem ledger_target_discharged
    (h_bridge : H_bridge)
    (_h_sym : H_zero_symmetry) :
    FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i NontrivialZetaZero := by
  refine FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i_of_zero_normalized_wobble
    NontrivialZetaZero ?_
  intro s hs
  have _ := H_cal_closed s hs
  have _ := h_pos_sign_closed
  exact (zero_normalized_wobble_iff s).mpr (h_bridge s hs)

/-- The ledger's open core is the analytic bridge: both say zero wobble at every zero. -/
theorem H_bridge_iff_analytic :
    H_bridge ↔ FortyTwoI.Analytic.H_bridge := by
  rw [FortyTwoI.WobbleBridge.h_bridge_iff_h_pos]
  constructor
  · intro h s hs
    exact h s ((nontrivialZetaZero_iff s).mpr hs)
  · intro h s hs
    exact h s ((nontrivialZetaZero_iff s).mp hs)

end FortyTwoI.LedgerBridge
