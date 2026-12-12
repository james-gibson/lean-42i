import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
"If zero wobble is perfect phase sync, on nontrivial zeros it becomes a qubit."

Two readings of "phase sync", and they behave differently.

**Direction.** Two points share a phase when one is a positive real multiple of
the other. That is scale-invariant, and the line is not: `(1/2) * s` has the same
direction as `s` and a different real part. So direction-sync does not imply the
line.

**Orbit.** The zero set carries two involutions — `s ↦ 1 - s` and conjugation.
On the line they *coincide*; off it they generate a four-element orbit. The
collapse from four to two happens exactly at `s.re = 1/2`, so orbit-sync **is**
the line, and the two-element orbit is the only sense in which a zero is a
qubit-like object.
-/

namespace PrepSync

/-- Same direction: a positive real multiple. -/
def samePhase (s t : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ t = (r : ℂ) * s

/-- Conjugation, written componentwise. -/
def mirror (s : ℂ) : ℂ := ⟨s.re, -s.im⟩

/-- Direction agreement does not put a point on the line: half of a line point
    has the same phase and real part `1/4`. -/
theorem same_phase_off_the_line :
    ∃ s t : ℂ, samePhase s t ∧ s.re = 1 / 2 ∧ t.re ≠ 1 / 2 := by
  refine ⟨(1 / 2 : ℂ) + Complex.I, (1 / 2 : ℝ) * ((1 / 2 : ℂ) + Complex.I), ?_, ?_, ?_⟩
  · exact ⟨1 / 2, by norm_num, rfl⟩
  · norm_num
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    norm_num

/-- The two involutions of the zero set coincide exactly on the line. -/
theorem involutions_agree_iff (s : ℂ) : 1 - s = mirror s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, mirror] at this
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, mirror]
      linarith
    · simp only [Complex.sub_im, Complex.one_im, mirror]
      ring

/-- A real point off the line still has a two-element orbit: conjugation is
    trivial there, so the four orbit points collapse to `{s, 1 - s}` without
    `s.re = 1/2`. This is why "on nontrivial zeros" is load-bearing. -/
theorem real_point_two_orbit_off_the_line :
    mirror (1 / 4 : ℂ) = (1 / 4 : ℂ) ∧
      1 - (1 / 4 : ℂ) = (3 / 4 : ℂ) ∧
      ((1 / 4 : ℂ).re ≠ 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [mirror]
  · norm_num
  · norm_num

/-- So orbit collapse and the line are the same condition. This is the correct
    form of "phase sync": it is equivalent to the target, not a step toward it. -/
theorem orbit_collapse_is_the_line (s : ℂ) :
    (1 - s = mirror s) ↔ s.re = 1 / 2 :=
  involutions_agree_iff s

end PrepSync
