import FortyTwoI.Plane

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

/-- A completed L-function at the level of its functional equation and zeros. -/
structure CompletedLFunction where
  Λ : ℂ → ℂ
  ω : ℂ
  ω_ne_zero : ω ≠ 0
  fe : ∀ s : ℂ, Λ s = ω * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))
  real_coeff : ∀ s : ℂ, Λ (starRingEnd ℂ s) = starRingEnd ℂ (Λ s)

/-- The zero predicate of a completed L-function. -/
def ZeroSet (F : CompletedLFunction) (s : ℂ) : Prop := F.Λ s = 0

/-- The functional equation closes the zero set under `s ↦ 1 - conj s`
    (the Klein tumble). -/
theorem zeroSet_conjReflect (F : CompletedLFunction) {s : ℂ}
    (hs : ZeroSet F s) : ZeroSet F (1 - starRingEnd ℂ s) := by
  unfold ZeroSet at *
  rw [F.fe (1 - starRingEnd ℂ s)]
  have harg : 1 - starRingEnd ℂ (1 - starRingEnd ℂ s) = s := by
    simp [map_sub]
  rw [harg, hs]
  simp

/-- Real coefficients turn that closure into `reflect` closure `s ↦ 1 - s`. -/
theorem zeroSet_reflect (F : CompletedLFunction) {s : ℂ}
    (hs : ZeroSet F s) : ZeroSet F (reflect s) := by
  have hc : ZeroSet F (starRingEnd ℂ s) := by
    unfold ZeroSet
    rw [F.real_coeff s, hs]
    simp
  have ht := zeroSet_conjReflect F hc
  unfold ZeroSet at ht ⊢
  rw [reflect]
  simpa using ht

/-- The functional equation supplies exactly one half of 42i balance:
    reflection closure is unconditional, and the one-sided barrier is the whole debt. -/
theorem zeroSet_balanced_iff_left_barrier (F : CompletedLFunction) :
    Is42iBalanced (ZeroSet F) ↔ (∀ s : ℂ, ZeroSet F s → 1 / 2 ≤ s.re) := by
  constructor
  · exact fun hbal => hbal.left_barrier
  · intro hb
    exact ⟨fun s hs => zeroSet_reflect F hs, hb⟩

/-- The socket is live: a one-sided barrier on any `CompletedLFunction`'s zero set
    discharges GRH through 42i's core balance theorem, with no extra assumption. -/
theorem grh_of_left_barrier (F : CompletedLFunction)
    (hb : ∀ s : ℂ, ZeroSet F s → 1 / 2 ≤ s.re)
    {s : ℂ} (hs : ZeroSet F s) : s.re = 1 / 2 :=
  onNominalPlane_of_balanced ((zeroSet_balanced_iff_left_barrier F).mpr hb) hs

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
