import FortyTwoI.TickRotation
import FortyTwoI.TruthStatus
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Two claims: that four is the least tick count that returns position *and* phase,
and that two nodes agreeing on a half turn must share a centre.

The second is the interesting one: two half turns about different centres compose
to a translation, and a translation has no fixed point. Agreement is therefore a
statement about the centre, not about the angle.
-/

namespace PrepSync

open FortyTwoI.Rotation
open FortyTwoI.TickRotation
open FortyTwoI.TruthStatus

/-- One tick advances the register and flips the phase. -/
def step (p : Register × Status) : Register × Status :=
  (rotate p.1, complement p.2)

/-- Four ticks return position and phase together. -/
theorem four_ticks_to_sync (p : Register × Status) :
    step (step (step (step p))) = p := by
  obtain ⟨r, s⟩ := p
  show (rotate (rotate (rotate (rotate r))),
      complement (complement (complement (complement s)))) = (r, s)
  rw [rotate_four, complement_involutive, complement_involutive]

/-- Two ticks do not: the phase is back, the position is not. So four is least. -/
theorem two_ticks_are_not_sync :
    step (step (.R0, .verifiedTrue)) ≠ (.R0, .verifiedTrue) := by
  decide

/-- A half turn about a centre. -/
noncomputable def halfTurn (c z : ℂ) : ℂ := 2 * c - z

/-- Two half turns compose to a translation by twice the centre difference. -/
theorem two_half_turns_are_a_translation (a b z : ℂ) :
    halfTurn a (halfTurn b z) = z + 2 * (a - b) := by
  unfold halfTurn
  ring

/-- Different centres: the composite has no fixed point. They cannot agree. -/
theorem disagreement_moves_everything (a b : ℂ) (hab : a ≠ b) :
    ∀ z, halfTurn a (halfTurn b z) ≠ z := by
  intro z hz
  have h1 : 2 * (a - b) = 0 := by
    have hz' : z + 2 * (a - b) = z := by
      simpa [two_half_turns_are_a_translation] using hz
    calc 2 * (a - b) = z + 2 * (a - b) - z := by ring
      _ = z - z := by rw [hz']
      _ = 0 := by ring
  have h2 : a - b = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (by norm_num)
    · exact h
  exact hab (sub_eq_zero.mp h2)

/-- Same centre: every point returns. Agreement is a fixed angle. -/
theorem agreement_is_a_fixed_angle (a : ℂ) (z : ℂ) :
    halfTurn a (halfTurn a z) = z := by
  unfold halfTurn
  ring

end PrepSync
