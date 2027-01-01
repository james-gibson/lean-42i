import FortyTwoI.Partition
import FortyTwoI.LanglandsCarrier

/-!
# Statement cross-check against `constantterm/gln`'s challenge

`Results.riemann_hypothesis_standard_and_pairs` (`Challenge.lean:37637`) has
`_root_.RiemannHypothesis` as its final conjunct. That constant comes from Mathlib
at tag `v4.34.1`, while `lean-42i` main pins Mathlib `fc4f59e5` (Lean v4.36.0).

The definition body is byte-identical at both pins; statement hash (42i ledger
convention: sha256 of trimmed statement + final newline) is
`707790253c47bbe7f9b18686f45707904e48b684e7364330b97a84c446e99e71`.

This module checks that identity by `rfl` — definitional equality, not an
inference from names — and connects the challenge's classical RH conjunct to
42i's `H_bridge` and zero-wobble coordinate. It does not prove RH or import the
external proof.
-/

namespace FortyTwoI.ChallengeStatement

/-- The verbatim body of Mathlib's `RiemannHypothesis` at `v4.34.1`, as imported
    by `constantterm/gln@2e2c0bf`. -/
def ChallengeRiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2

/-- Definitional equality across pins: the challenge's conjunct *is* the
    42i Mathlib statement, not merely an equivalent spelling. -/
theorem challengeRH_eq_mathlib : ChallengeRiemannHypothesis = RiemannHypothesis := rfl

/-- The challenge's classical RH conjunct is 42i's `H_bridge` statement. -/
theorem challengeRH_iff_h_bridge : ChallengeRiemannHypothesis ↔ FortyTwoI.Analytic.H_bridge := by
  rw [challengeRH_eq_mathlib]
  exact FortyTwoI.Partition.rhStatement_iff_mathlib.symm.trans
    FortyTwoI.Partition.h_bridge_iff_rhStatement.symm

/-- The same conjunct in 42i's zero-wobble coordinate, for the zeta zero set
    excluding trivial zeros and the pole. -/
def ChallengeZeroSet (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

theorem challengeRH_iff_wobble_zero :
    ChallengeRiemannHypothesis ↔ (∀ s : ℂ, ChallengeZeroSet s → FortyTwoI.Plane.Wobble s = 0) := by
  unfold ChallengeRiemannHypothesis ChallengeZeroSet
  constructor
  · intro h s hs
    rcases hs with ⟨hz, htriv, hne⟩
    exact (FortyTwoI.Plane.onNominalPlane_iff_wobble_zero s).mp (h s hz htriv hne)
  · intro h s hz htriv hne
    exact (FortyTwoI.Plane.onNominalPlane_iff_wobble_zero s).mpr (h s ⟨hz, htriv, hne⟩)

end FortyTwoI.ChallengeStatement
