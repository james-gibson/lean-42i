import FortyTwoI.TickRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Euler's half turn (`draft` — unversioned)

An attributed link, not a new claim:

- `plane_neg_is_euler`: the 0.18.0 `neg` is multiplication by `e^{iπ}`;
- `euler_squared`: two half turns are the identity on the charge axis;
- `plane_closure_two_half_turns`: the same fact on `plane`, register by register.

**Attribution.** `Complex.exp_pi_mul_I : Complex.exp (↑Real.pi * Complex.I) = -1`,
from Mathlib at the revision pinned in `lakefile.toml` (`fc4f59e…`). The three
theorems below are transports; they introduce no axiom beyond the standard three,
which `CheckEulerLink` prints.

**Draft.** No receipt, no version. This file has not been through
`scripts/receipt.mjs`, and the ledger has no record of it. Nothing here claims
`H_pos`, the `riemann-invariance-42i` target, or any Riemann Hypothesis result.
-/

namespace FortyTwoI.EulerLink

open FortyTwoI.Rotation
open FortyTwoI.TickRotation

/-- The half turn is multiplication by `-1`: Euler's identity on the a 42i plane
    coordinate. -/
theorem plane_neg_is_euler (r : Register) :
    plane (neg r) = Complex.exp ((Real.pi : ℂ) * Complex.I) * plane r := by
  rw [Complex.exp_pi_mul_I, plane_neg]
  ring

/-- Two half turns are `e^{2πi} = 1`. -/
theorem euler_squared :
    Complex.exp ((Real.pi : ℂ) * Complex.I) ^ 2 = 1 := by
  rw [Complex.exp_pi_mul_I]
  ring

/-- `euler_squared` on the plane: 2π closure is a statement about coordinates,
    not about a two-element label. -/
theorem plane_closure_two_half_turns (r : Register) :
    plane (neg (neg r)) = plane r := by
  rw [plane_neg, plane_neg]
  exact neg_neg (plane r)

end FortyTwoI.EulerLink
