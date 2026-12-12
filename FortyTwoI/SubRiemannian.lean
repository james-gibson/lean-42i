import FortyTwoI.HodgeCycle
import Mathlib.Data.Fintype.BigOperators

/-!
# Sub-Riemannian / Carnot grading notation (`0.35.0`)

The sub-Riemannian reading: you may only move along *horizontal* tangents, and the
higher directions are reached by Lie brackets — the Carnot-group ladder. The
Heisenberg group (rank 2, step 2 → dimension 3) is `Nil`, one of Thurston's eight
(0.31.0).

42i's form of it:

- **Dimension-agnostic** (`Grade := ℕ`): 42i does not fix an ambient dimension; a
  traversed line is a wobble-free chain (`OnNominalPlane s ↔ Wobble s = 0`).
- **The prismatic inverse** of a tangent is its opposite charge: `AdmissiblePair q
  (-q)` — verifying a horizontal direction is monitoring its ± inverse.
- **Exposure → bitmask**: the register is a `Fin d → Bool` bit vector, and
  `Fintype.card (Fin d → Bool) = 2^d` masks regardless of `d`.
- **The bracket = the fold's ±**: the triangle boundary nets zero (0.34.0), i.e. the
  commutator's antisymmetry closes.

Supplied, not proved: Chow–Rashevskii (bracket-generating ⇒ horizontal connectivity)
and the sub-Riemannian distance metric are geometric analysis, not arithmetic. This
layer notates the grading, the ± tangent test, and the bitmask space; it does not
prove any connectivity or Hodge statement. No ζ/RH claim, no target. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.SubRiemannian

open FortyTwoI.Rotation
open FortyTwoI.Plane

/-- The horizontal grade is dimension-agnostic: just a level index. 42i does not
fix how many dimensions are in use. -/
abbrev Grade := ℕ

/-- A horizontal tangent direction's prismatic inverse is its opposite charge:
`q` and `-q` are an admissible pair (sum zero, neither zero). Monitoring for the
inverse of a tangent is the doubled ± test. -/
theorem prismatic_inverse_pair {q : ℤ} (hq : q ≠ 0) : AdmissiblePair q (-q) := by
  unfold AdmissiblePair
  constructor
  · ring
  · exact hq

/-- Traversing the nominal line is wobble-free: on the line iff wobble is zero. -/
theorem on_line_iff_wobble_free (s : ℂ) : OnNominalPlane s ↔ Wobble s = 0 := by
  apply onNominalPlane_iff_wobble_zero

/-- The exposure read as a bitmask: a `Fin d → Bool` register has `2^d` distinct
masks, regardless of `d`. -/
theorem bitmask_card (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

/-- The bracket (the fold's ±) nets zero over the triangle cluster — reuse of 0.34. -/
theorem bracket_fold_zero (v : FortyTwoI.HodgeCycle.Node) :
    (FortyTwoI.HodgeCycle.edgeSign v 0 + FortyTwoI.HodgeCycle.edgeSign v 1
      + FortyTwoI.HodgeCycle.edgeSign v 2) = 0 := by
  exact FortyTwoI.HodgeCycle.triangle_boundary_zero v

structure SubRiemannianLayer : Prop where
  prismatic_inverse_pair : ∀ {q : ℤ}, q ≠ 0 → AdmissiblePair q (-q)
  on_line_iff_wobble_free : ∀ s : ℂ, OnNominalPlane s ↔ Wobble s = 0
  bitmask_card : ∀ d : ℕ, Fintype.card (Fin d → Bool) = 2 ^ d
  bracket_fold_zero : ∀ v : FortyTwoI.HodgeCycle.Node,
    (FortyTwoI.HodgeCycle.edgeSign v 0 + FortyTwoI.HodgeCycle.edgeSign v 1
      + FortyTwoI.HodgeCycle.edgeSign v 2) = 0

theorem sub_riemannian_layer : SubRiemannianLayer where
  prismatic_inverse_pair := prismatic_inverse_pair
  on_line_iff_wobble_free := on_line_iff_wobble_free
  bitmask_card := bitmask_card
  bracket_fold_zero := bracket_fold_zero

end FortyTwoI.SubRiemannian
