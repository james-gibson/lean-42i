import Mathlib.NumberTheory.LSeries.RiemannZeta
import FortyTwoI.Analytic

/-!
# Mathlib's chart-free RH, through the strip (portable interface)

The chart-free statement is Mathlib's `RiemannHypothesis`: it quantifies over zeros without
assuming `0 < re s < 1`. The 42i lab's `NontrivialZero` makes the strip explicit. This file
ports the one-way interface — `strip_from_mathlib` — into the lab's own toolchain (Lean v4.36.0,
/ mathlib fc4f59e5) so it can be composed with the tumble/perspective theorems in one build.

It does **not** cite or import the upstream proof term `riemannHypothesis`. The upstream
receipt for that citation is the separate 0.40.0 witness (different tree/toolchain). This file
is only the interface: the chart-free statement supplies the strip perspective for free.

The reverse (`StripRH → RiemannHypothesis`) is not proved here: it needs Euler-product
nonvanishing for `re > 1` and the functional equation for `re < 0` — a chart choice.
-/

namespace FortyTwoI.StripFromMathlib

open FortyTwoI.Analytic

/-- The strip-restricted form the 42i ledger uses. -/
def StripRH : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Mathlib's chart-free RH implies the strip form. One way; the reverse is a chart choice. -/
theorem strip_from_mathlib (h : RiemannHypothesis) : StripRH := by
  intro s hζ hne _hpos _hlt
  refine h s hζ ?_ hne
  rintro ⟨n, hn⟩
  have hre : s.re = -2 * ((n : ℝ) + 1) := by
    rw [hn]
    simp
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end FortyTwoI.StripFromMathlib
