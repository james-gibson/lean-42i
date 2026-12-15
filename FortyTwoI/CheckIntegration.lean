import FortyTwoI.ModifiedGRH
import FortyTwoI.TrivialSeeds
import FortyTwoI.Lab.PhasorAction
import FortyTwoI.StripFromMathlib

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

## What actually broke — and why it is the result, not a bug report

The first version of this file stated `rh_from_mGRH_and_perspective` with a bare `H_pos`. It failed
to elaborate:

```
error: type expected, got
  (H_pos : (Carrier : Type) → (Carrier → Prop) → (Carrier → ℤ) → Prop)
```

There are two `H_pos` in the corpus. `FortyTwoI/Basic.lean` declares the **perspective-free** one in
the root namespace — `H_pos Carrier IsZero departure := ∀ z, IsZero z → departure z = 0`, a schema
abstract over the carrier, the zero-predicate and the departure map. `FortyTwoI/Analytic.lean`
declares the **ζ instance** — `H_pos := ∀ s, NontrivialZero s → Wobble s = 0`. Both branches build
alone, because each file resolves what it wants. Put them in one build and the name inside a nested
`namespace FortyTwoI.Integration` resolves *outward* to the generic one, which beats `open` — so the
analytic claim silently asks for a proposition of type `(Carrier : Type) → ...`.

That is the consensus showing up in the module graph rather than the mathematics. The abstraction is
not the instance, and the language will not convert one into the other: it just takes the abstract
name and hands you a statement that cannot be your theorem until you say which carrier, which
zero-predicate and which departure you mean. Naming the perspective is not a comment on the formalism,
it is what the formalism requires. Same shape as `ModifiedGrandRiemann` needing an `IsZero` before it
says anything about ζ.

Scope, checked: no published record is misread today. `Check42i.lean` uses bare `H_pos` at file
scope with `open FortyTwoI.Analytic` (no enclosing `FortyTwoI.*` namespace), so it resolves to the
analytic one; `Quadrature.lean` mentions `H_pos` only in a comment; `Analytic.lean` and `Basic.lean`
define their own. The hazard is narrow but real: any *nested* `namespace FortyTwoI.X` that opens
`Analytic` and writes bare `H_pos` will get the generic one, silently, because outward lookup beats
`open`. That is invisible per-branch and appears only in a union. The fix below is to qualify; the
finding is that qualification was needed at all.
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
    (h : ModifiedGrandRiemann NontrivialZero) : FortyTwoI.Analytic.H_pos := by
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


/-- The chart-free statement, tumbled: Mathlib's RH (no strip bound) implies every non-trivial
zero is a KleinTumble fixed point. This is the one-way interface composed with the seam↔tumble
equivalence — "every non-trivial zero is un-tumbled" — built entirely in the lab tree
(v4.36.0/fc4f59e5). The upstream proof term `riemannHypothesis` is not imported (it lives in the
upstream tree); only the chart-free *statement* and our portable interface are used. -/
theorem rh_chartfree_implies_untumbled (h : RiemannHypothesis) :
    ∀ s, NontrivialZero s → FortyTwoI.Lab.PhasorAction.KleinTumble s = s := by
  intro s hz
  exact (FortyTwoI.Lab.PhasorAction.kleinTumble_fixes_iff_on_seam s).2
    (FortyTwoI.StripFromMathlib.strip_from_mathlib h s hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)

/-- The tumbled restatement is exactly the seam condition (perspective made explicit). -/
theorem untumbled_iff_seam :
    (∀ s, NontrivialZero s → FortyTwoI.Lab.PhasorAction.KleinTumble s = s) ↔
    (∀ s, NontrivialZero s → s.re = 1 / 2) := by
  constructor
  · intro h s hz
    exact (FortyTwoI.Lab.PhasorAction.kleinTumble_fixes_iff_on_seam s).1 (h s hz)
  · intro h s hz
    exact (FortyTwoI.Lab.PhasorAction.kleinTumble_fixes_iff_on_seam s).2 (h s hz)

#print axioms FortyTwoI.Integration.mGRH_zeta
#print axioms FortyTwoI.Integration.mGRH_zeta_off_seam_is_real
#print axioms FortyTwoI.Integration.rh_from_mGRH_and_perspective
#print axioms FortyTwoI.Integration.mGRH_needs_a_perspective
#print axioms FortyTwoI.Integration.rh_chartfree_implies_untumbled
#print axioms FortyTwoI.Integration.untumbled_iff_seam
