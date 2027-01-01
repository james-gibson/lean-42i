import FortyTwoI.LanglandsCarrier
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# The completed Riemann zeta as a real `CompletedLFunction`

Step 4 of the prep42i Langlands–GRH plan: instantiate the abstract carrier with
Mathlib's `completedRiemannZeta`, using only checked Mathlib theorems:

- `completedRiemannZeta_one_sub`: `Λ (1 - s) = Λ s`
- `completedRiemannZeta_conj`: `Λ (conj s) = conj (Λ s)`

So `ω = 1`, the functional equation and real-coefficient clauses hold, and the
42i coordinate (`ZeroSet`, `Wobble`, `Is42iBalanced`, `grh_of_left_barrier`)
applies to the completed zeta function itself. No GRH, no `H_bridge`, no external
proof is assumed; the one-sided barrier remains open.
-/

namespace FortyTwoI.LanglandsZeta

open FortyTwoI.Plane
open FortyTwoI.LanglandsCarrier

/-- Mathlib's completed Riemann zeta `Λ` as a `CompletedLFunction` with `ω = 1`. -/
noncomputable def completedZetaCarrier : CompletedLFunction where
  Λ := completedRiemannZeta
  ω := 1
  ω_ne_zero := by norm_num
  real_coeff := by
    intro s
    exact completedRiemannZeta_conj s
  fe := by
    intro s
    have hc := completedRiemannZeta_conj (1 - s)
    have harg : starRingEnd ℂ (1 - s) = 1 - starRingEnd ℂ s := by simp
    rw [harg] at hc
    rw [hc, one_mul]
    simpa using (completedRiemannZeta_one_sub s).symm

/-- The zero set of the completed zeta carrier. -/
def CompletedZetaZeroSet (s : ℂ) : Prop := ZeroSet completedZetaCarrier s

/-- Reflection closure of the completed-zeta zero set is unconditional (42i balance's
    free half). -/
theorem completedZeta_zeroSet_reflect {s : ℂ} (hs : CompletedZetaZeroSet s) :
    CompletedZetaZeroSet (reflect s) :=
  zeroSet_reflect completedZetaCarrier hs

/-- The remaining one-sided barrier for the completed zeta carrier. -/
def CompletedZetaLeftBarrier : Prop :=
  ∀ s : ℂ, CompletedZetaZeroSet s → 1 / 2 ≤ s.re

/-- The 42i socket applied to the real completed zeta carrier: its left barrier
    gives GRH on the critical line (equivalently, zero wobble). -/
theorem completedZeta_grh_of_left_barrier (hb : CompletedZetaLeftBarrier)
    {s : ℂ} (hs : CompletedZetaZeroSet s) : s.re = 1 / 2 :=
  grh_of_left_barrier completedZetaCarrier hb hs

/-- The same conclusion in zero-wobble form. -/
theorem completedZeta_wobble_zero_of_left_barrier (hb : CompletedZetaLeftBarrier)
    {s : ℂ} (hs : CompletedZetaZeroSet s) : Wobble s = 0 :=
  (zeroSet_grh_iff_wobble_zero completedZetaCarrier).mp
    (fun _ ht => completedZeta_grh_of_left_barrier hb ht) s hs

end FortyTwoI.LanglandsZeta
