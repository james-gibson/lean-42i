import FortyTwoI.ModifiedGRH
import FortyTwoI.TrivialSeeds
import FortyTwoI.Lab.PhasorAction

/-!
# Integration: do the published versions live together?

Not a version record. This branch puts the pieces in **one build** to see what breaks — the
branches were cut in isolation, so "verified" has so far meant "verified apart".

Coexistence holds: `ModifiedGRH.lean` is byte-identical on 0.38.0 and 0.39.0, and no `.lean` path
collides with `exp/phasor-action`. What the union *proves* is the interesting part.

## The result

`mGRH_zeta_off_seam_is_real`: instantiate the abstract form at the lab's own zeros and the
conclusion is `s.im = 0` for any zero off the seam. So `ModifiedGrandRiemann` gives the critical
line **minus the real line**, and the whole distance to RH is one datum — that no non-trivial zero
is real. `mGRH_needs_a_perspective` then exhibits a model of the bare shape in which every "zero"
is real and one sits off the seam, so the shape alone cannot exclude it.

That is the experiment's consensus as a theorem: **there is no RH without a perspective.** The
disjunction in `ModifiedGrandRiemann` is not a stylistic hedge — which disjunct holds is extra
data geometry does not supply. `trace_blind_to_mirror` says the same about the record: gap sum and
gap set are tumble-invariant, so the direction is not in the data.

## Where the gap sits, exactly — supplied by importing 0.39.0

`FortyTwoI/TrivialSeeds.lean` is what narrows this. `zero_of_nonpos_re_is_trivial` and
`nontrivial_zero_has_pos_re` already exclude every zero with `re ≤ 0` from being non-trivial, so
the `RealLine` disjunct cannot be met by a trivial seed. The only place it can be met is a real
zero inside the open strip `0 < re < 1`. So the datum needed is not "no real zeros" at large; it is
one specific sentence about one interval. **That is the whole gap, and importing 0.39.0 is what
shrinks it to that size** — the single reason to run these versions together.

## What this file deliberately does not attempt

`RiemannHypothesis → StripRH` is one line and it is the *easy* direction: Mathlib's statement
carries no strip bounds, so it delivers ours for free. The reverse costs, and is **not** written
here because it cannot close from these pieces — from the strip form you must return zeros outside
the window, needing Euler-product nonvanishing (`re > 1`) and the functional equation (`re < 0`),
i.e. a choice of chart. Asserting it with an unfinished proof would be a `sorry` in a lab coat.

Checked against the local mathlib at `fc4f59e5`: the zeta arsenal is thirteen lemmas
(`riemannZeta_conj`, `_one_sub`, `_eulerProduct`, `_neg_nat_eq_bernoulli`, `_zero`, …) and none
excludes a real zero in the open strip. The gap is real, not un-searched.
-/

namespace FortyTwoI.Integration

open FortyTwoI.ModifiedGRH FortyTwoI.Analytic

/-- The shape instantiated at the lab's zeros. -/
theorem mGRH_zeta (h : ModifiedGrandRiemann NontrivialZero) (s : ℂ)
    (hz : NontrivialZero s) : CriticalLine s ∨ RealLine s := h s hz

/-- Off the seam means on the real line: this is where the missing perspective lives. -/
theorem mGRH_zeta_off_seam_is_real (h : ModifiedGrandRiemann NontrivialZero) (s : ℂ)
    (hz : NontrivialZero s) (hseam : s.re ≠ 1 / 2) : s.im = 0 := by
  cases h s hz with
  | inl hc =>
      have hd : Departure s = 0 := (critical_line_iff_departure_zero s).mp hc
      exact absurd (sub_eq_zero.mp hd) hseam
  | inr hr => exact hr

/-- Given the extra datum, the shape yields the whole critical line (`H_pos`). -/
theorem rh_from_mGRH_and_perspective
    (hno : ∀ s : ℂ, NontrivialZero s → s.im ≠ 0)
    (h : ModifiedGrandRiemann NontrivialZero) : H_pos := by
  intro s hz
  cases h s hz with
  | inl hc => exact hc
  | inr hr => exact absurd hr (hno s hz)

/-- A perspective is extra data: all-real "zeros" satisfy the shape. -/
def RealPerspective (s : ℂ) : Prop := s.im = 0

theorem real_perspective_satisfies_mGRH : ModifiedGrandRiemann RealPerspective :=
  fun s hs => Or.inr (show RealLine s from hs)

/-- The consensus, formally: the shape is satisfiable with zeros off the critical line. -/
theorem mGRH_needs_a_perspective :
    ∃ IsZero : ℂ → Prop, ModifiedGrandRiemann IsZero ∧ ∃ s, IsZero s ∧ s.re ≠ 1 / 2 := by
  refine ⟨RealPerspective, real_perspective_satisfies_mGRH, 0, ?_, ?_⟩
  · simp [RealPerspective]
  · norm_num

#print axioms FortyTwoI.Integration.mGRH_zeta
#print axioms FortyTwoI.Integration.mGRH_zeta_off_seam_is_real
#print axioms FortyTwoI.Integration.rh_from_mGRH_and_perspective
#print axioms FortyTwoI.Integration.mGRH_needs_a_perspective
