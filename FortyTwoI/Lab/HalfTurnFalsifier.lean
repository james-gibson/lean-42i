import Mathlib

/-!
# The half-turn falsifier: RH pairs, NS doesn't (`exp/half-turn-falsifier`)

"RH allows phased identification on the 180 degree flip. NS doesn't. That seems useful to a
paradoxical falsifier"

The 180-degree flip is the half-turn.

**RH allows it, up to a phase.** The functional equation is `ζ(s) = χ(s)·ζ(1−s)` with `χ ≠ 0`, so
the flip identifies `s` with `1 − s` *phased* by `χ`. A zero at `s` forces a zero at `1 − s`
(`twin_pairs_falsifier`), and with `χ ≠ 0` the pairing is exact (`twin_pair_iff`). So the
falsifier — an off-line zero — is **paired**: it comes with its twin, symmetric about the line.

**NS doesn't.** Time reversal `t ↦ −t` is not a symmetry of a dissipative evolution: `e^{−t}` is
not `e^{t}` (`dissipation_breaks_time_reversal`). So a blow-up has **no forced partner**. The
falsifier is unpaired.

That asymmetry is what a paradoxical falsifier cares about: RH's falsifier is *identifiable*
because the half-turn pairs it; NS's is not, because nothing pairs it.

No `sorry`, no external import.
-/

namespace FortyTwoI.Lab.HalfTurnFalsifier

/-- A phased identification under the half-turn pairs the falsifier: `f s = 0 → f (1−s) = 0`. -/
theorem twin_pairs_falsifier (f χ : ℂ → ℂ)
    (h : ∀ s, f (1 - s) = χ s * f s) {s : ℂ} (hs : f s = 0) :
    f (1 - s) = 0 := by
  rw [h, hs, mul_zero]

/-- With `χ ≠ 0`, the pairing is exact: `f (1−s) = 0 ↔ f s = 0`. -/
theorem twin_pair_iff (f χ : ℂ → ℂ)
    (h : ∀ s, f (1 - s) = χ s * f s) (hχ : ∀ s, χ s ≠ 0) (s : ℂ) :
    f (1 - s) = 0 ↔ f s = 0 := by
  rw [h]
  constructor
  · intro hz
    exact (mul_eq_zero.mp hz).resolve_left (hχ s)
  · intro hz
    rw [hz, mul_zero]

/-- The dissipative evolution breaks time reversal: `e^{−t}` is not `e^{t}`. -/
theorem dissipation_breaks_time_reversal :
    ¬ (∀ t : ℝ, Real.exp (-t) = Real.exp t) := by
  intro h
  have h1 := h 1
  have h2 : (-1 : ℝ) = 1 := Real.exp_injective h1
  norm_num at h2

end FortyTwoI.Lab.HalfTurnFalsifier
