import FortyTwoI.AlarmLatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Cycles from triangle node clusters; folding through the zeroth (`0.34.0`)

The shortcut: build the cycle notation out of *triangle node clusters* (simplices),
not out of algebraic-geometry Chow groups. A triangle cluster is three nodes; the
oriented circulation `0→1→2→0` gives each node a ± orientation sign per edge.

- `triangle_boundary_zero`: every node nets zero sign — the boundary of the boundary
  is zero (∂∂ = 0), so the triangle *is* a closed cycle.
- `triangle_total_zero`: folding the triangle cluster through the zeroth gives total
  signed measure zero — the cycle is balanced about the zero.
- `triangle_parity_pair`: the ± signs are the admissible opposite pair `1` and `-1`;
  a lone zero carries no orientation.

This is the *combinatorial/homological* shadow of an algebraic cycle, not the Hodge
conjecture. Hodge requires the complex structure (harmonic forms, the `(p,p)`
filtration, algebraic subvarieties) that sits *on top of* the triangle cycles; it is
**declared, not discharged**: "every (p,p) Hodge class is algebraic" remains open
(known only at codimension 1, Lefschetz (1,1)). This layer notates the cycle's
grading, orientation parity, and closure; nothing here produces the missing cycle.

The fold is through the *zeroth*, not self-reference: the cycle is balanced about
the origin (the operational zero, 0.26), and the higher ticks derive from folding
the zero. Claim-plane/status nomenclature; no ζ/RH claim, no target. The repo-wide
`h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.HodgeCycle

open FortyTwoI.Rotation
open FortyTwoI.TruthStatus

/-- A triangle cluster: three nodes. -/
abbrev Node := Fin 3

/-- The oriented circulation around the triangle cluster: edges `0→1`, `1→2`, `2→0`.
`edgeSign v e` is `+1` when node `v` is the head of edge `e`, `-1` when it is the tail,
`0` otherwise (the ± orientation parity). -/
def edgeSign (v : Node) (e : Fin 3) : ℤ :=
  match e.val, v.val with
  | 0, 0 => -1
  | 0, 1 => 1
  | 1, 1 => -1
  | 1, 2 => 1
  | 2, 2 => -1
  | 2, 0 => 1
  | _, _ => 0

/-- The triangle is a cycle: every node nets zero orientation sign (∂ of the
boundary is zero). -/
theorem triangle_boundary_zero (v : Node) :
    (edgeSign v 0 + edgeSign v 1 + edgeSign v 2) = 0 := by
  fin_cases v <;> norm_num [edgeSign]

/-- Folding the triangle cluster through the zeroth: the total signed measure is zero. -/
theorem triangle_total_zero :
    (∑ v : Node, (edgeSign v 0 + edgeSign v 1 + edgeSign v 2)) = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  exact triangle_boundary_zero v

/-- The triangle's ± orientation signs form an opposite (admissible) pair. -/
theorem triangle_parity_pair : AdmissiblePair 1 (-1) := opposite_admissible

/-- The orientation parity of an edge is a signed (nonzero) charge; a lone zero
carries no orientation. -/
theorem lone_zero_no_orientation : ¬ AdmissiblePair 1 0 := lone_plus_not_admissible

structure HodgeCycleLayer : Prop where
  triangle_boundary_zero : ∀ v : Node,
    (edgeSign v 0 + edgeSign v 1 + edgeSign v 2) = 0
  triangle_total_zero : (∑ v : Node, (edgeSign v 0 + edgeSign v 1 + edgeSign v 2)) = 0
  triangle_parity_pair : AdmissiblePair 1 (-1)
  lone_zero_no_orientation : ¬ AdmissiblePair 1 0

theorem hodge_cycle_layer : HodgeCycleLayer where
  triangle_boundary_zero := triangle_boundary_zero
  triangle_total_zero := triangle_total_zero
  triangle_parity_pair := triangle_parity_pair
  lone_zero_no_orientation := lone_zero_no_orientation

end FortyTwoI.HodgeCycle
