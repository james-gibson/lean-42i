import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import FortyTwoI.Analytic

/-!
# Mathlib's chart-free RH, through the strip (portable interface)

The chart-free statement is Mathlib's `RiemannHypothesis`: it quantifies over zeros without
assuming `0 < re s < 1`. The 42i lab's `NontrivialZero` makes the strip explicit. This file
ports the interface — `strip_from_mathlib` and its reverse — into the lab's own toolchain (Lean v4.36.0,
/ mathlib fc4f59e5) so it can be composed with the tumble/perspective theorems in one build.

It does **not** cite or import the upstream proof term `riemannHypothesis`. The upstream
receipt for that citation is the separate 0.40.0 witness (different tree/toolchain). This file
is only the interface: the chart-free statement supplies the strip perspective for free.

The reverse closes with Mathlib's two anchors, so the interface is an equivalence
(`strip_iff_mathlib`): `riemannZeta_ne_zero_of_one_le_re` for `re ≥ 1` (the Euler product - the
primes) and `riemannZeta_eq_zero_iff_of_re_nonpos` for `re ≤ 0` (the functional equation, which
already classifies the trivial zeros). The chart is chosen inside Mathlib, not by us.

The one place neither anchor reaches is a real zero inside `0 < re < 1` - which is exactly the
datum `ModifiedGrandRiemann NontrivialZero` still needs.
-/

namespace FortyTwoI.StripFromMathlib

open FortyTwoI.Analytic

/-- The strip-restricted form the 42i ledger uses. -/
def StripRH : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Mathlib's chart-free RH implies the strip form. -/
theorem strip_from_mathlib (h : RiemannHypothesis) : StripRH := by
  intro s hζ hne _hpos _hlt
  refine h s hζ ?_ hne
  rintro ⟨n, hn⟩
  have hre : s.re = -2 * ((n : ℝ) + 1) := by
    rw [hn]
    simp
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The anchors close the reverse: no zeros with `re ≥ 1`, and zeros with `re ≤ 0` are the
trivial ones, so anything left over is in the strip and the strip form decides it. -/
theorem mathlib_from_strip (h : StripRH) : RiemannHypothesis := by
  intro s hζ htriv hne
  by_cases hle : s.re ≤ 0
  · exact absurd ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hζ) htriv
  · have hpos : 0 < s.re := not_le.mp hle
    by_cases hge : 1 ≤ s.re
    · exact absurd hζ (riemannZeta_ne_zero_of_one_le_re hge)
    · exact h s hζ hne hpos (not_le.mp hge)

/-- The interface is an equivalence, not a one-way reduction. -/
theorem strip_iff_mathlib : RiemannHypothesis ↔ StripRH :=
  ⟨strip_from_mathlib, mathlib_from_strip⟩

end FortyTwoI.StripFromMathlib
