import Mathlib

/-!
Two consequences of "the angle is the communication agreement", and one limit.

1. A node whose rotational speed is off by `Δ` accumulates phase error `Δ·t`. It is
   detectable once that error exceeds the window, so the detection time is
   `window / Δ`. Four ticks is therefore a *disagreement budget* as well as a sync
   period: one tick is the longest drift that can hide.
2. An angle check is not injective. It separates states by phase, so a node that
   keeps time and lies about content passes. Timing catches an intruder who
   breaks the clock, not one who keeps it.
-/

namespace PrepDrift

/-- Detection latency: with drift rate `Δ > 0` and window `w`, the error has
    exceeded the window by time `w / Δ`. -/
theorem detect_after (w Δ t : ℝ) (hΔ : 0 < Δ) (h : w / Δ ≤ t) :
    w ≤ Δ * t := by
  have h' : w / Δ * Δ ≤ t * Δ := by
    exact mul_le_mul_of_nonneg_right h (le_of_lt hΔ)
  rwa [div_mul_cancel₀ w (ne_of_gt hΔ), mul_comm] at h'

/-- A smaller drift takes longer to surface: detection time is `w / Δ`, and it
    decreases as the drift grows. This is why a smaller window detects sooner. -/
theorem smaller_drift_takes_longer (w Δ₁ Δ₂ : ℝ) (hw : 0 ≤ w)
    (hΔ₁ : 0 < Δ₁) (hle : Δ₁ ≤ Δ₂) :
    w / Δ₂ ≤ w / Δ₁ :=
  div_le_div_of_nonneg_left hw hΔ₁ hle

/-- A node's observable state: whether its phase is on the agreement, and what it
    actually did. -/
structure State where
  phaseOk : Bool
  content : Nat

/-- The angle check reads only the phase. -/
def phaseCheck (s : State) : Bool := s.phaseOk

/-- The angle check cannot separate two states with the same phase and different
    content. A synchronized lie passes it. -/
theorem phase_check_is_not_injective : ¬ Function.Injective phaseCheck := by
  intro hinj
  have h : phaseCheck ⟨true, 0⟩ = phaseCheck ⟨true, 1⟩ := rfl
  have hc : (0 : Nat) = 1 := congrArg State.content (hinj h)
  exact Nat.zero_ne_one hc

/-- So timing agreement is necessary and not sufficient: it verifies the
    schedule, and the prediction has to carry the result to verify the content. -/
theorem timing_agreement_is_not_content_agreement :
    ∃ p q : State, phaseCheck p = phaseCheck q ∧ p.content ≠ q.content :=
  ⟨⟨true, 0⟩, ⟨true, 1⟩, rfl, by decide⟩

end PrepDrift
