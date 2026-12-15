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
carries no strip bounds, so it delivers ours for free. The reverse is now written too
(`FortyTwoI.StripFromMathlib.mathlib_from_strip`): Mathlib's own anchors close it, Euler-product
nonvanishing for `re ≥ 1` and the trivial-zero classification for `re ≤ 0`. So the chart is not
ours to choose. What remains genuinely open is the real line: a real zero inside `0 < re < 1`,
which no anchor reaches.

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


/-! ## The bridge, rotated

`H_bridge` says the signed departure is non-negative at every non-trivial zero. The functional
equation's twin `s ↦ 1 - s` is a zero symmetry (`h_zero_symmetry`) and flips the departure
(`departure_one_sub`), so the bridge applied to both twins pins every departure to zero. The Klein
four acts on the zero set, and its trace on `Departure` is a sign character while `Wobble` is
invariant throughout: identity `(+)`, twin `(−)`, conjugation `(+)`, `KleinTumble = twin ∘ conj`
`(−)`.

So "bring everything to zero" is not a separate hypothesis: `H_bridge`, `H_pos`, the seam
condition and the un-tumbled condition are the same proposition, and each rotation lands on it.
What remains open is that proposition itself.
-/

open scoped ComplexConjugate

/-- Trace of the identity. -/
theorem trace_id (s : ℂ) : Departure s = Departure s ∧ Wobble s = Wobble s := ⟨rfl, rfl⟩

/-- Trace of the twin (the tumble): departure flips sign, wobble is invariant. -/
theorem trace_twin (s : ℂ) :
    Departure (1 - s) = -Departure s ∧ Wobble (1 - s) = Wobble s :=
  ⟨departure_one_sub s, wobble_one_sub s⟩

/-- Trace of conjugation: both departure and wobble are invariant (they read only the real part). -/
theorem trace_conj (s : ℂ) :
    Departure (conj s) = Departure s ∧ Wobble (conj s) = Wobble s := by
  have hre : (conj s).re = s.re := Complex.conj_re s
  constructor
  · unfold Departure
    rw [hre]
  · unfold Wobble
    rw [hre]

/-- Trace of the composite `KleinTumble = twin ∘ conj`: departure flips sign, wobble invariant. -/
theorem trace_klein (s : ℂ) :
    Departure (FortyTwoI.Lab.PhasorAction.KleinTumble s) = -Departure s ∧
      Wobble (FortyTwoI.Lab.PhasorAction.KleinTumble s) = Wobble s :=
  FortyTwoI.Lab.PhasorAction.kleinTumble_flips_departure s

/-- The full Klein four preserves the zero level (`KleinTumble = twin ∘ conj`). -/
theorem level_invariant_under_kleinTumble (s : ℂ) (hz : NontrivialZero s) :
    NontrivialZero (FortyTwoI.Lab.PhasorAction.KleinTumble s) := by
  unfold FortyTwoI.Lab.PhasorAction.KleinTumble
  rw [FortyTwoI.Lab.PhasorAction.tumble_eq_twin]
  exact h_zero_symmetry (conj s) (FortyTwoI.Lab.PhasorAction.level_invariant_under_conj s hz)

/-- The bridge is the wobble statement: `H_bridge ↔ H_pos`, by the twin sign flip. -/
theorem h_bridge_iff_h_pos :
    FortyTwoI.Analytic.H_bridge ↔ FortyTwoI.Analytic.H_pos := by
  constructor
  · intro hb s hz
    have h1 : 0 ≤ Departure s := hb s hz
    have h2 : 0 ≤ Departure (1 - s) := hb (1 - s) (h_zero_symmetry s hz)
    rw [departure_one_sub] at h2
    have h0 : Departure s = 0 := by linarith
    exact (departure_eq_zero_iff s).1 h0
  · intro hp s hz
    have h0 : Departure s = 0 := (departure_eq_zero_iff s).2 (hp s hz)
    linarith

/-- The wobble statement is the seam: `Wobble s = 0 ↔ Re s = 1/2`. -/
theorem h_pos_iff_seam :
    FortyTwoI.Analytic.H_pos ↔ ∀ s : ℂ, NontrivialZero s → s.re = 1 / 2 := by
  constructor
  · intro hp s hz
    have h0 : Departure s = 0 := (departure_eq_zero_iff s).2 (hp s hz)
    unfold Departure at h0
    linarith
  · intro h s hz
    have h0 : Departure s = 0 := by
      unfold Departure
      have := h s hz
      linarith
    exact (departure_eq_zero_iff s).1 h0

/-- The chain closes: the bridge is exactly "every non-trivial zero is un-tumbled". -/
theorem h_bridge_iff_untumbled :
    FortyTwoI.Analytic.H_bridge ↔
      ∀ s : ℂ, NontrivialZero s → FortyTwoI.Lab.PhasorAction.KleinTumble s = s :=
  h_bridge_iff_h_pos.trans (h_pos_iff_seam.trans untumbled_iff_seam.symm)

/-- Under the bridge, every rotation of every zero has zero departure: the trace table read at
`H_bridge`. Each rotated point is still a zero, and every zero has zero departure. -/
theorem bridge_zeroes_every_rotation (hb : FortyTwoI.Analytic.H_bridge) (s : ℂ)
    (hz : NontrivialZero s) :
    Departure s = 0 ∧ Departure (1 - s) = 0 ∧
      Departure (conj s) = 0 ∧
      Departure (FortyTwoI.Lab.PhasorAction.KleinTumble s) = 0 := by
  have hp : FortyTwoI.Analytic.H_pos := h_bridge_iff_h_pos.1 hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (departure_eq_zero_iff s).2 (hp s hz)
  · exact (departure_eq_zero_iff (1 - s)).2 (hp (1 - s) (h_zero_symmetry s hz))
  · exact (departure_eq_zero_iff (conj s)).2
      (hp (conj s) (FortyTwoI.Lab.PhasorAction.level_invariant_under_conj s hz))
  · exact (departure_eq_zero_iff _).2
      (hp _ (level_invariant_under_kleinTumble s hz))



/-- The zero-departure locus is a fixed set of the twin: the departure flips sign, so zero is
its only fixed value. The "constant" `Departure s = 0` read as a zero. -/
theorem departure_zero_twin (s : ℂ) : Departure (1 - s) = 0 ↔ Departure s = 0 := by
  rw [departure_one_sub]
  constructor
  · intro h
    exact neg_eq_zero.mp h
  · intro h
    rw [h, neg_zero]

/-- The same for the full Klein tumble: the phase is maintained under the whole Klein four. -/
theorem departure_zero_klein (s : ℂ) :
    Departure (FortyTwoI.Lab.PhasorAction.KleinTumble s) = 0 ↔ Departure s = 0 := by
  rw [(FortyTwoI.Lab.PhasorAction.kleinTumble_flips_departure s).1]
  constructor
  · intro h
    exact neg_eq_zero.mp h
  · intro h
    rw [h, neg_zero]

/-- The zero-departure anchor is exactly the `KleinTumble` fixed locus: the phase is maintained
precisely where the tumble is the identity. -/
theorem departure_zero_iff_klein_fixed (s : ℂ) :
    Departure s = 0 ↔ FortyTwoI.Lab.PhasorAction.KleinTumble s = s := by
  rw [FortyTwoI.Lab.PhasorAction.kleinTumble_fixes_iff_on_seam]
  unfold Departure
  constructor <;> intro h <;> linarith

/-- Tumbling a zero-departure non-trivial zero keeps it a zero with zero departure: the phase
is maintained, not merely bounded. -/
theorem tumble_maintains_phase (s : ℂ) (hz : NontrivialZero s) (h0 : Departure s = 0) :
    NontrivialZero (1 - s) ∧ Departure (1 - s) = 0 :=
  ⟨h_zero_symmetry s hz, (departure_zero_twin s).2 h0⟩


/-- The flip fixes the phase only at zero: `Departure` is odd, so `0` is its only fixed value. -/
theorem tumble_fixes_departure_iff (s : ℂ) :
    Departure (FortyTwoI.Lab.PhasorAction.Tumble s) = Departure s ↔ Departure s = 0 := by
  rw [FortyTwoI.Lab.PhasorAction.tumble_eq_twin, departure_one_sub]
  constructor
  · intro h
    linarith
  · intro h
    rw [h, neg_zero]

/-- Away from zero the flip is observable: it moves the phase. -/
theorem tumble_moves_departure_of_ne_zero (s : ℂ) (h : Departure s ≠ 0) :
    Departure (FortyTwoI.Lab.PhasorAction.Tumble s) ≠ Departure s := by
  intro hs
  exact h ((tumble_fixes_departure_iff s).1 hs)

/-- The magnitude is invariant everywhere, so zero is the only place the flip is unobservable. -/
theorem tumble_fixes_wobble (s : ℂ) :
    Wobble (FortyTwoI.Lab.PhasorAction.Tumble s) = Wobble s :=
  FortyTwoI.Lab.PhasorAction.tumble_keeps_address s


/-! ## The tick clock: 2π is 5 seconds

One turn is 5 seconds, so one quarter tick is 5/4 s, the half turn (the twin) is at 2.5 s, and
the wrap at 5 s is the identity. The register rotation in `TickRotation` is the discrete version
(`rotate⁴ = id`, `neg = rotate²`); here the same clock is read as time, so the phase at tick `k`
is `i^k`. Only the half tick acts as the twin, which is also the only unit rotation the critical
strip admits (`only_halfturn_survives`).
-/

/-- A full turn, in seconds. A chosen unit, not a fact: only the ratio (4 ticks per turn)
matters, so the same structure holds for 5 nanoseconds (`four_ticks_of_period`). -/
def secondsPerTurn : ℝ := 5

/-- One quarter tick, in seconds. -/
noncomputable def tickSeconds : ℝ := 5 / 4

/-- The tick phase after `k` quarter ticks: `i^k`. -/
def tickPhase (k : ℕ) : ℂ := Complex.I ^ k

/-- The clock is scale-free: for any period `T`, four quarter ticks are one turn. The value
`5` is the unit we chose, not a property of the tick. -/
theorem four_ticks_of_period (T : ℝ) : 4 * (T / 4) = T := by linarith

/-- The half turn is half the period, whatever the period is. -/
theorem half_turn_of_period (T : ℝ) : 2 * (T / 4) = T / 2 := by linarith

theorem four_ticks_are_a_turn : 4 * tickSeconds = secondsPerTurn := by
  unfold tickSeconds secondsPerTurn
  norm_num

theorem half_turn_is_two_point_five : 2 * tickSeconds = 5 / 2 := by
  unfold tickSeconds
  norm_num

theorem tickPhase_two : tickPhase 2 = -1 := by
  unfold tickPhase
  rw [pow_two, Complex.I_mul_I]

theorem tickPhase_four : tickPhase 4 = 1 := by
  have h2 : Complex.I ^ 2 = -1 := by
    rw [pow_two, Complex.I_mul_I]
  unfold tickPhase
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
  norm_num

/-- At 2.5 s the tick is the twin: the straight-angle phasor. -/
theorem half_tick_is_twin (s : ℂ) :
    FortyTwoI.Lab.PhasorAction.F (tickPhase 2) s = 1 - s := by
  rw [tickPhase_two]
  exact FortyTwoI.Lab.PhasorAction.twin_is_phasor s

/-- At 5 s the tick is the identity: the clock wraps. -/
theorem full_tick_is_id (s : ℂ) :
    FortyTwoI.Lab.PhasorAction.F (tickPhase 4) s = s := by
  rw [tickPhase_four]
  unfold FortyTwoI.Lab.PhasorAction.F
  ring


/-- The twin pair sums to zero departure: the plane charge involution `q_a + q_b = 0` in
signed form (the invariance condition, not an assumption). -/
theorem departure_pair_sums_to_zero (s : ℂ) :
    Departure s + Departure (1 - s) = 0 := by
  rw [departure_one_sub]
  ring

/-- The Klein pair sums to zero departure: the same invariance through `KleinTumble`. -/
theorem departure_klein_pair_sums_to_zero (s : ℂ) :
    Departure s + Departure (FortyTwoI.Lab.PhasorAction.KleinTumble s) = 0 := by
  rw [(FortyTwoI.Lab.PhasorAction.kleinTumble_flips_departure s).1]
  ring


/-- The calibrated departure is the magnitude of the signed one: `Wobble = |Departure|`. -/
theorem wobble_eq_abs_departure (s : ℂ) : Wobble s = |Departure s| := rfl

/-- A wobble threshold is a threshold on the signed departure: the honeypot's dial,
formally. A legitimate task has neutral wobble; a flexing phasor pushes past `ε`. -/
theorem wobble_trips_iff (ε : ℝ) (s : ℂ) : ε < Wobble s ↔ ε < |Departure s| := by
  rw [wobble_eq_abs_departure]

/-- Neutral wobble is zero departure: alignment is the signed statement, not just the
magnitude one. -/
theorem neutral_wobble_iff (s : ℂ) : Wobble s = 0 ↔ Departure s = 0 :=
  (departure_eq_zero_iff s).symm


/-- The zero phasor is the constant map at the anchor: multiplying by zero leaves the frame where
it started. This is the precise sense in which `0 = 42` is "forced" - the anchor absorbs the
subject, and no relative measurement survives. -/
theorem zero_phasor_is_constant (s t : ℂ) :
    FortyTwoI.Lab.PhasorAction.F 0 s = FortyTwoI.Lab.PhasorAction.F 0 t := by
  unfold FortyTwoI.Lab.PhasorAction.F
  ring

/-- The zero phasor lands on the anchor itself (`1/2` here, `42` on the trust plane). -/
theorem zero_phasor_eq_anchor (s : ℂ) :
    FortyTwoI.Lab.PhasorAction.F 0 s = 1 / 2 := by
  unfold FortyTwoI.Lab.PhasorAction.F
  ring

#print axioms FortyTwoI.Integration.mGRH_zeta
#print axioms FortyTwoI.Integration.mGRH_zeta_off_seam_is_real
#print axioms FortyTwoI.Integration.rh_from_mGRH_and_perspective
#print axioms FortyTwoI.Integration.mGRH_needs_a_perspective
#print axioms FortyTwoI.Integration.rh_chartfree_implies_untumbled
#print axioms FortyTwoI.Integration.untumbled_iff_seam
#print axioms FortyTwoI.Integration.zero_phasor_is_constant
#print axioms FortyTwoI.Integration.zero_phasor_eq_anchor
#print axioms FortyTwoI.Integration.wobble_eq_abs_departure
#print axioms FortyTwoI.Integration.wobble_trips_iff
#print axioms FortyTwoI.Integration.neutral_wobble_iff
#print axioms FortyTwoI.Integration.departure_pair_sums_to_zero
#print axioms FortyTwoI.Integration.departure_klein_pair_sums_to_zero
#print axioms FortyTwoI.Integration.four_ticks_are_a_turn
#print axioms FortyTwoI.Integration.four_ticks_of_period
#print axioms FortyTwoI.Integration.half_turn_of_period
#print axioms FortyTwoI.Integration.half_turn_is_two_point_five
#print axioms FortyTwoI.Integration.tickPhase_two
#print axioms FortyTwoI.Integration.tickPhase_four
#print axioms FortyTwoI.Integration.half_tick_is_twin
#print axioms FortyTwoI.Integration.full_tick_is_id
#print axioms FortyTwoI.Integration.tumble_fixes_departure_iff
#print axioms FortyTwoI.Integration.tumble_moves_departure_of_ne_zero
#print axioms FortyTwoI.Integration.tumble_fixes_wobble
#print axioms FortyTwoI.Integration.departure_zero_twin
#print axioms FortyTwoI.Integration.departure_zero_klein
#print axioms FortyTwoI.Integration.departure_zero_iff_klein_fixed
#print axioms FortyTwoI.Integration.tumble_maintains_phase
#print axioms FortyTwoI.StripFromMathlib.mathlib_from_strip
#print axioms FortyTwoI.StripFromMathlib.strip_iff_mathlib
#print axioms FortyTwoI.Integration.trace_twin
#print axioms FortyTwoI.Integration.trace_conj
#print axioms FortyTwoI.Integration.trace_klein
#print axioms FortyTwoI.Integration.level_invariant_under_kleinTumble
#print axioms FortyTwoI.Integration.h_bridge_iff_h_pos
#print axioms FortyTwoI.Integration.h_pos_iff_seam
#print axioms FortyTwoI.Integration.h_bridge_iff_untumbled
#print axioms FortyTwoI.Integration.bridge_zeroes_every_rotation
