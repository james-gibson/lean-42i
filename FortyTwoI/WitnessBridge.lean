import FortyTwoI.Analytic
import FortyTwoI.Partition
import Main

/-!
# Witness bridge: upstream source-built proof closes the 42i target

`riemannZeta_eq_zero_re : RiemannZetaZerosOnLine` is restored from the
`rh-witness-action` release checkpoints, built from source on the witness runner
under the same Lean/Mathlib pins.  `FortyTwoI.Partition.h_bridge_iff_zeros_on_line`
identifies that upstream statement with `H_bridge`, and
`FortyTwoI.Analytic.riemann_invariance_42i` turns `H_bridge` into the analytic
target.  This module records the composition and nothing else; no new axiom is
introduced.
-/

namespace FortyTwoI.WitnessBridge

open FortyTwoI
open FortyTwoI.Analytic
open FortyTwoI.Partition

/-- The upstream source-built theorem, restated in 42i's namespace. -/
theorem upstream_riemannZetaZerosOnLine : _root_.RiemannZetaZerosOnLine :=
  _root_.riemannZeta_eq_zero_re

/-- The upstream theorem closes the 42i bridge `H_bridge`. -/
theorem witness_h_bridge : FortyTwoI.Analytic.H_bridge := by
  apply FortyTwoI.Partition.h_bridge_iff_zeros_on_line.mpr
  intro s hz htriv hne
  exact _root_.riemannZeta_eq_zero_re s hz htriv hne

/-- The 42i target theorem, unconditional: `H_bridge` is discharged above. -/
theorem riemann_invariance_42i (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 :=
  FortyTwoI.Analytic.riemann_invariance_42i witness_h_bridge s hζ hne hpos hlt

end FortyTwoI.WitnessBridge
