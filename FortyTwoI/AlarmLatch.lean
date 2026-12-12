import FortyTwoI.ThurstonGeometries
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# The alarm latch: pull-low idle, pull-high exposure (`0.33.0`)

The "unexposed pulled low / exposed pulled high" observation as a notation layer.

- `set` (exposure) latches to high; `reset` (invalidation) latches to low.
- `toggle` is one tick: it maps `set ↦ reset` and `reset ↦ set`, i.e. the half-turn
  `e^(iπ) = -1` is the invalidation, and two ticks return (the full turn). On the
  status group, `tick = ·(+i)` is period 4 (`tick⁴ = id`) and `tick²` is exactly the
  invalidation (`·(-1)`).
- The reactant agent isotope is the matched ± pair `AdmissiblePair 1 (-1)`: opposite
  charges summing to zero with neither zero — the alarm fires on its paired partner,
  not on a lone zero (`¬ AdmissiblePair 1 0`).
- Pulled high carries `charge +1` (`R0`), pulled low carries `charge -1` (`R1`).
- The trace is an address index: `Fintype.card (Fin d × Fin k) = d * k` addressed slots.

Honesty line, recorded not discharged: a pull-high alarm is an O(1)-latency
**notification** (event-driven, not polled), but building the trace/wiring is O(n)
and it never shortens the search; the NP split and the search space are untouched.
This is a finite/combinatorial notation layer, not a claim about complexity or about
the ζ plane. The repo-wide `h_pos_sign` `sorry` remains.
-/

namespace FortyTwoI.AlarmLatch

open FortyTwoI.Rotation
open FortyTwoI.TruthStatus

/-- Pull-high (exposure): latches to high. -/
def set : Bool → Bool := fun _ => true
/-- Pull-low (invalidation): latches to low. -/
def reset : Bool → Bool := fun _ => false
/-- One tick (the half-turn on a boolean latch). -/
def toggle : Bool → Bool := Bool.not

/-- Invalidation after exposure sits low. -/
theorem reset_after_set (b : Bool) : reset (set b) = false := rfl

/-- Exposure after invalidation sits high. -/
theorem set_after_reset (b : Bool) : set (reset b) = true := rfl

/-- Set is idempotent (latched high). -/
theorem set_idempotent (b : Bool) : set (set b) = set b := rfl

/-- Reset is idempotent (latched low). -/
theorem reset_idempotent (b : Bool) : reset (reset b) = reset b := rfl

/-- Two ticks return (the full turn `e^(2πi) = 1`). -/
theorem toggle_involutive (b : Bool) : toggle (toggle b) = b := by
  cases b <;> rfl

/-- One tick maps exposure to reset (the half-turn `e^(iπ) = -1`). -/
theorem toggle_set_is_reset (b : Bool) : toggle (set b) = reset b := by
  cases b <;> rfl

/-- One tick maps reset to exposure. -/
theorem toggle_reset_is_set (b : Bool) : toggle (reset b) = set b := by
  cases b <;> rfl

/-- One tick on the status group: multiply by the `+i` direction. -/
noncomputable def tick (s : Status) : Status := mul s .presumedTrue

/-- Four ticks return: the re-verification cycle is period 4. -/
theorem tick_four (s : Status) : tick (tick (tick (tick s))) = s := by
  cases s <;> rfl

/-- Two ticks equal the invalidation (multiply by `-1`, the Euler half-turn). -/
theorem tick_two_invalidation (s : Status) : tick (tick s) = mul s .verifiedFalse := by
  cases s <;> rfl

/-- A reactant isotope pair: opposite charges, neither zero (the matched ± partner). -/
theorem reactant_pair : AdmissiblePair 1 (-1) := opposite_admissible

theorem lone_zero_no_reactant : ¬ AdmissiblePair 1 0 := lone_plus_not_admissible

/-- Pulled high carries charge +1; pulled low carries charge -1. -/
theorem charge_high : charge .R0 = 1 := charge_R0
theorem charge_low : charge .R1 = -1 := charge_R1

/-- The trace-as-address-index: `d × k` addressed slots. -/
theorem trace_card (d k : ℕ) : Fintype.card (Fin d × Fin k) = d * k := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

structure AlarmLatchLayer : Prop where
  reset_after_set : ∀ b : Bool, reset (set b) = false
  toggle_involutive : ∀ b : Bool, toggle (toggle b) = b
  toggle_set_is_reset : ∀ b : Bool, toggle (set b) = reset b
  toggle_reset_is_set : ∀ b : Bool, toggle (reset b) = set b
  tick_four : ∀ s : Status, tick (tick (tick (tick s))) = s
  tick_two_invalidation : ∀ s : Status, tick (tick s) = mul s .verifiedFalse
  reactant_pair : AdmissiblePair 1 (-1)
  lone_zero_no_reactant : ¬ AdmissiblePair 1 0
  charge_high : charge .R0 = 1
  charge_low : charge .R1 = -1
  trace_card : ∀ d k : ℕ, Fintype.card (Fin d × Fin k) = d * k

theorem alarm_latch_layer : AlarmLatchLayer where
  reset_after_set := reset_after_set
  toggle_involutive := toggle_involutive
  toggle_set_is_reset := toggle_set_is_reset
  toggle_reset_is_set := toggle_reset_is_set
  tick_four := tick_four
  tick_two_invalidation := tick_two_invalidation
  reactant_pair := reactant_pair
  lone_zero_no_reactant := lone_zero_no_reactant
  charge_high := charge_high
  charge_low := charge_low
  trace_card := trace_card

end FortyTwoI.AlarmLatch
