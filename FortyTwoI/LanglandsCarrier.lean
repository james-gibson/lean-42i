import FortyTwoI.Plane
import FortyTwoI.WobbleBridge

/-!
# The 42i coordinate over a completed L-function

The two clauses here are the analytic clauses that the Langlands-side GRH
statements use: a functional equation of the form `Λ s = ω * conj (Λ (1 - conj s))`
with `ω ≠ 0`, real coefficients, and zeros of `Λ`. They are the shape of
`equation` in `constantterm/gln`'s `Challenge.lean`, stripped of all arithmetic
geometry and of every hypothesis about where the zeros lie.

Nothing in this file assumes GRH, RH, `H_bridge`, or any positivity. What is
proved is the exact interface: the functional equation makes the zero set
42i-reflection-closed, so the *only* missing half of `Is42iBalanced` is the
one-sided barrier; and GRH in the critical-line form is pointwise equivalent to
zero wobble in 42i's coordinate.
-/

namespace FortyTwoI.LanglandsCarrier

open FortyTwoI.Plane
open FortyTwoI.ConjugateWaveClosure

/-- A completed L-function at the level of its functional equation and zeros. -/
structure CompletedLFunction where
  Λ : ℂ → ℂ
  ω : ℂ
  ω_ne_zero : ω ≠ 0
  fe : ∀ s : ℂ, Λ s = ω * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))
  real_coeff : ∀ s : ℂ, Λ (starRingEnd ℂ s) = starRingEnd ℂ (Λ s)

/-- The zero predicate of a completed L-function. -/
def ZeroSet (F : CompletedLFunction) (s : ℂ) : Prop := F.Λ s = 0

/-- The functional equation closes the zero set under the Klein tumble `s ↦ 1 - conj s`. -/
theorem zeroSet_kleinTumble (F : CompletedLFunction) {s : ℂ}
    (hs : ZeroSet F s) : ZeroSet F (kleinTumble s) := by
  unfold ZeroSet at *
  rw [F.fe (kleinTumble s)]
  have harg : 1 - starRingEnd ℂ (kleinTumble s) = s := by
    rw [kleinTumble_eq]
    simp [map_sub]
  rw [harg, hs]
  simp

/-- Real coefficients turn the Klein tumble closure into `reflect` closure `s ↦ 1 - s`. -/
theorem zeroSet_reflect (F : CompletedLFunction) {s : ℂ}
    (hs : ZeroSet F s) : ZeroSet F (reflect s) := by
  unfold ZeroSet at *
  have hc : ZeroSet F (starRingEnd ℂ s) := by
    unfold ZeroSet
    rw [F.real_coeff s, hs]
    simp
  have ht := zeroSet_kleinTumble F hc
  unfold ZeroSet at ht
  convert ht using 1
  simp [reflect, kleinTumble_eq]

/-- The functional equation supplies exactly one half of 42i balance:
    reflection closure is unconditional, and the one-sided barrier is the whole debt. -/
theorem zeroSet_balanced_iff_left_barrier (F : CompletedLFunction) :
    Is42iBalanced (ZeroSet F) ↔ (∀ s : ℂ, ZeroSet F s → 1 / 2 ≤ s.re) := by
  constructor
  · exact fun hbal => hbal.left_barrier
  · intro hb
    exact ⟨fun s hs => zeroSet_reflect F hs, hb⟩

/-- GRH on the 1/2 line is zero wobble in 42i's coordinate, pointwise and without
    any hypothesis on the functional equation. -/
theorem zeroSet_grh_iff_wobble_zero (F : CompletedLFunction) :
    (∀ s : ℂ, ZeroSet F s → s.re = 1 / 2) ↔
      (∀ s : ℂ, ZeroSet F s → Wobble s = 0) := by
  constructor
  · intro h s hs
    exact (onNominalPlane_iff_wobble_zero s).mp (h s hs)
  · intro h s hs
    exact (onNominalPlane_iff_wobble_zero s).mpr (h s hs)

end FortyTwoI.LanglandsCarrier
