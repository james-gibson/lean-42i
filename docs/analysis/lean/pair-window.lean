-- No imports: `omega` is in the prelude.

/-!
Two numbers, two jobs, independent.

* **period** — how long a tick is; large enough for the burst of work.
* **window** — how long an address stays claimable; small when the pair's clocks
  are accurate.

Safety compares the *window* to the leader spacing. Capacity compares the *burst*
to the *period*. Nothing compares the window to the period, so a pair can hold a
generous 5 s or 10 s tick for the work and still shrink the claimable window to
almost nothing. That is the pair agreement: two constraints, neither implying the
other.
-/

namespace PrepPair

/-- A signer at `issued` may address `now` within `w`. Same unit for both. -/
def inWindow (w issued now : Nat) : Prop :=
  issued ≤ now ∧ now - issued ≤ w

/-- The window is `w + 1` addresses. -/
theorem window_has_w_plus_one_addresses (w issued now : Nat) :
    inWindow w issued now ↔ issued ≤ now ∧ now ≤ issued + w := by
  unfold inWindow
  omega

/-- Safety: spacing exceeds window. Nothing else enters the inequality. -/
theorem safety_is_spacing_exceeds_window (w s t u a : Nat)
    (hspace : t + s ≤ u) (hwin : w < s) :
    ¬ (inWindow w t a ∧ inWindow w u a) := by
  unfold inWindow at *
  omega

/-- Accurate clocks: a zero window is safe against any positive spacing. -/
theorem zero_window_any_spacing (s t u a : Nat)
    (hspace : t + s ≤ u) (hs : 0 < s) :
    ¬ (inWindow 0 t a ∧ inWindow 0 u a) := by
  unfold inWindow at *
  omega

/-- The last address of the window: capacity inside the window. -/
theorem window_holds_w_ticks (w issued : Nat) : inWindow w issued (issued + w) := by
  unfold inWindow
  omega

/-- A pair agreement: a burst that fits the period, and a window narrower than the
    leader spacing. No relation between the window and the period is required. -/
structure PairAgreement where
  burst : Nat
  period : Nat
  window : Nat
  spacing : Nat
  fits : burst ≤ period
  safe : window < spacing

/-- A generous period with a tiny window is a valid agreement. Note what is *not*
    in the hypotheses: no relation between `window` and `period`. The two numbers
    do not constrain one another. -/
theorem generous_period_small_window (burst period window spacing : Nat)
    (hfit : burst ≤ period) (hsafe : window < spacing) :
    ∃ a : PairAgreement,
      a.burst = burst ∧ a.period = period ∧ a.window = window ∧ a.spacing = spacing := by
  exact ⟨⟨burst, period, window, spacing, hfit, hsafe⟩, rfl, rfl, rfl, rfl⟩

end PrepPair
