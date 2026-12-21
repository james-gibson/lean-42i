import FortyTwoI.Analytic

/-!
# The zero-locus partition and Mathlib's RH statement (`0.40.0` prep)

Two facts, both proved **without importing any external proof**:

- `zero_locus_partition`: a zero of ζ is either trivial (`s = -2(n+1)`, the closed
  left half-plane by `riemannZeta_eq_zero_iff_of_re_nonpos`) or lies in the open
  critical strip (`0 < re s < 1`, using `riemannZeta_ne_zero_of_one_le_re`).
- `rhStatement_iff_mathlib`: the ledger's `RhStatement` (over `NontrivialZero`) is
  exactly Mathlib's `RiemannHypothesis` (over the trivial-zero exclusion).
- `zerosOnLine_iff_mathlib` / `h_bridge_iff_zeros_on_line`: the upstream
  submission statement `RiemannZetaZerosOnLine`
  (`riemann-hypothesis@40e56bab`, `src/Statements.lean`, reproduced verbatim) is
  Mathlib's statement, and the 42i `H_bridge` is that statement.

The external Alpöge–Claude proof is **referenced** as assurance that the statement
is true; it is not imported and contributes no axiom. This module proves only that
the ledger's packaging is Mathlib's statement — it does not prove RH. The bridge
map (`NontrivialZero ↔ CarrierZero`) stays open.

No target, no `sorry`.
-/

namespace FortyTwoI.Partition

open FortyTwoI.Analytic

/-- The ledger's RH statement: every non-trivial zero has real part `1/2`. -/
def RhStatement : Prop := ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2

/-- A zero of ζ is either trivial (left half-plane) or in the open critical strip. -/
theorem zero_locus_partition (s : ℂ) (hz : riemannZeta s = 0) :
    (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1) := by
  by_cases h : s.re ≤ 0
  · exact Or.inl ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz)
  · have hpos : 0 < s.re := not_le.mp h
    have hlt : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz
    exact Or.inr ⟨hpos, hlt⟩

/-- The ledger's `RhStatement` is exactly Mathlib's `RiemannHypothesis`. -/
theorem rhStatement_iff_mathlib : RhStatement ↔ RiemannHypothesis := by
  constructor
  · intro h s hz htriv hne
    rcases zero_locus_partition s hz with htr | ⟨hpos, hlt⟩
    · exact absurd htr htriv
    · exact h s ⟨hz, hne, hpos, hlt⟩
  · intro h s hs
    rcases hs with ⟨hz, hne, hpos, hlt⟩
    refine h s hz ?_ hne
    rintro ⟨n, hn⟩
    have hre : (-2 * (n + 1) : ℂ).re = -2 * (n + 1) := by simp
    rw [hn, hre] at hpos
    have hnn : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
    linarith

/-- The upstream submission statement, verbatim from
    `leanprover-community/riemann-hypothesis@40e56bab` `src/Statements.lean`. -/
def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

/-- The upstream statement is Mathlib's `RiemannHypothesis`: only the cast in
    the trivial-zero exclusion differs. -/
theorem zerosOnLine_iff_mathlib : RiemannZetaZerosOnLine ↔ RiemannHypothesis := by
  unfold RiemannZetaZerosOnLine RiemannHypothesis
  constructor <;> intro h s hz htriv hne
  · refine h s hz ?_ hne
    rintro ⟨n, hn⟩
    exact htriv ⟨n, by rw [hn]⟩
  · refine h s hz ?_ hne
    rintro ⟨n, hn⟩
    exact htriv ⟨n, by rw [hn]⟩

/-- The bridge is the ledger's RH statement: the one-sided bridge plus the
    functional-equation symmetry forces both sides of the line. -/
theorem h_bridge_iff_rhStatement :
    FortyTwoI.Analytic.H_bridge ↔ RhStatement := by
  constructor
  · intro hb s hs
    have h1 : 0 ≤ FortyTwoI.Analytic.Departure s := hb s hs
    have hs' : NontrivialZero (1 - s) := FortyTwoI.Analytic.h_zero_symmetry s hs
    have h2 : 0 ≤ FortyTwoI.Analytic.Departure (1 - s) := hb (1 - s) hs'
    unfold FortyTwoI.Analytic.Departure at h1 h2
    simp at h2
    linarith
  · intro h s hs
    unfold FortyTwoI.Analytic.Departure
    have := h s hs
    rw [this]
    norm_num

/-- Same-statement comparator: the 42i bridge is exactly the upstream
    `RiemannZetaZerosOnLine` submission statement. -/
theorem h_bridge_iff_zeros_on_line :
    FortyTwoI.Analytic.H_bridge ↔ RiemannZetaZerosOnLine :=
  h_bridge_iff_rhStatement.trans (rhStatement_iff_mathlib.trans zerosOnLine_iff_mathlib.symm)

structure PartitionLayer : Prop where
  zero_locus_partition : ∀ s : ℂ, riemannZeta s = 0 →
    (∃ n : ℕ, s = -2 * (n + 1)) ∨ (0 < s.re ∧ s.re < 1)
  rhStatement_iff_mathlib : RhStatement ↔ RiemannHypothesis
  zerosOnLine_iff_mathlib : RiemannZetaZerosOnLine ↔ RiemannHypothesis
  h_bridge_iff_rhStatement : FortyTwoI.Analytic.H_bridge ↔ RhStatement
  h_bridge_iff_zeros_on_line : FortyTwoI.Analytic.H_bridge ↔ RiemannZetaZerosOnLine

theorem partition_layer : PartitionLayer where
  zero_locus_partition := zero_locus_partition
  rhStatement_iff_mathlib := rhStatement_iff_mathlib
  zerosOnLine_iff_mathlib := zerosOnLine_iff_mathlib
  h_bridge_iff_rhStatement := h_bridge_iff_rhStatement
  h_bridge_iff_zeros_on_line := h_bridge_iff_zeros_on_line

end FortyTwoI.Partition
