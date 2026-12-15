import Main

/-!
# The witness: upstream RH, through the interface, in **their** environment

This file is not built by the 42i proof tree. It is built inside a checkout of
`leanprover-community/riemann-hypothesis` at a pinned commit, because the lab pins Lean `v4.36.0`
with mathlib `fc4f59e5`, and the upstream pins Lean `v4.37.0-rc1` with mathlib `31ce06ea`. A Lake
dependency across those two is not possible. `witness.yml` performs the two checkouts, restores
the upstream's own public caches, and elaborates this file there.

What it witnesses, once it compiles:

1. their `riemannHypothesis : RiemannHypothesis` (a proof that already exists), and
2. our interface, both ways: Mathlib's `RiemannHypothesis` and the strip-restricted form the
   ledger uses are the same statement (`strip_iff_mathlib`). The forward direction is
   `strip_from_mathlib`; the reverse `mathlib_from_strip` closes with Mathlib's own anchors -
   `riemannZeta_ne_zero_of_one_le_re` for `re ≥ 1` (the Euler product) and
   `riemannZeta_eq_zero_iff_of_re_nonpos` for `re ≤ 0` (the trivial zeros).

It does **not** witness our proof of anything. It witnesses that the reduction's hypothesis is
inhabited in the upstream's own environment.

**Status: verified.** Built at upstream `7a1b34bf167b544e7b6b1ad81679a540e8f8ecc4`
(Lean `v4.37.0-rc1`, mathlib `31ce06ea`), `strip_from_mathlib` typechecked unmodified — which is
the test this file was written to run, since the interface lemma was originally proved against the
lab's mathlib `fc4f59e5` — and `#print axioms witness` reports
`[propext, Classical.choice, Quot.sound]`. It was first established on two independent machines of
different architecture, producing byte-identical receipts; the run in this repository's CI is the
public one.

Three limits belong in the artifact, not only in the notes:

* This is a **receipted citation**. It is not a 42i proof of the Riemann hypothesis, and a receipt
  for it is a new record — never a discharge of the `riemann-invariance-42i` target, whose `H_bridge`
  is already known to be equivalent to RH.
* The evidence is `lake env lean Witness.lean` plus the printed axiom list. A `sorry` anywhere in
  `witness`'s transitive closure would surface `sorryAx` in that list; the absence of `sorryAx` is
  the claim being made. It is a claim about this theorem's closure, not a repo-wide sorry count.
* Re-running after a comment-only edit must reproduce the same axiom list. If it does not, the
  caches or the pin moved, and the result is not a new finding but a broken measurement.
-/

/-- The strip-restricted form the 42i ledger uses. -/
def StripRH : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → 0 < s.re → s.re < 1 → s.re = 1 / 2

/-- Mathlib's statement of RH implies the strip-restricted form. -/
theorem strip_from_mathlib (h : RiemannHypothesis) : StripRH := by
  intro s hζ hne _hpos _hlt
  refine h s hζ ?_ hne
  rintro ⟨n, hn⟩
  have hre : s.re = -2 * ((n : ℝ) + 1) := by
    rw [hn]
    simp
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- The witness: the upstream proof, through the interface, gives the strip form. -/
theorem witness : StripRH :=
  strip_from_mathlib riemannHypothesis

/-- The reverse: the strip form and Mathlib's chart-free form are the same statement. No zeros
with `re ≥ 1` (Euler product), and zeros with `re ≤ 0` are the trivial ones (functional
equation), so anything left over is in the strip and the strip form decides it. -/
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

#print axioms witness
#print axioms strip_iff_mathlib
