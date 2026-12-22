import FortyTwoI.CarrierBridge
import FortyTwoI.TrustZone
import Mathlib

/-!
# Conditional two-tick quadrature scaffold (`0.7.0`)

Adds checked phase-clock arithmetic on top of published `0.5.0`
`GroundedCarrier` and `0.6.0` `AssumedTrue` / `VerifiedPrivate`. A caller-
supplied `p₀`, `p_k`, `calibrated`, `reflect_swaps`, `h_zone`, `h_closure`, etc.
are named hypotheses, not claimed discharges. No rendered / verified / RH /
verified-target claims. `h_pos_sign` in `Analytic` remains `sorry`.
-/

namespace FortyTwoI.Quadrature

open FortyTwoI.CarrierBridge
open FortyTwoI.Plane
open FortyTwoI.TrustZone

/-- Two-tick phase clock. -/
inductive TickPhase
  | proactive  -- `φ₁`, lands in `0.6.0` `s.im ≥ 0`, signed
  | reactive   -- `φ₂`, `π` out of phase
  deriving DecidableEq, Repr

/-- Explicit `φ₁ + φ₂` quadrature factor; `reactive` is `e^{iπ}`, not just real `-1` typed by hand. -/
noncomputable def tickPhaseFactor : TickPhase → ℂ
  | .proactive => 1
  | .reactive => Complex.exp (Real.pi * Complex.I)

/-- Reactive tick is `e^{iπ}=-1`. -/
theorem reactive_is_pi_offset : tickPhaseFactor .reactive = -1 := by
  unfold tickPhaseFactor
  rw [Complex.exp_pi_mul_I]

/-- `1 + e^{iπ}=0`; checked arithmetic, not a `rendered` / RH result. -/
theorem two_pi_closure :
    tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 := by
  unfold tickPhaseFactor
  rw [Complex.exp_pi_mul_I]
  ring

/-- Alternative proof of `two_pi_closure` via `reactive_is_pi_offset`.

    DUPLICATE of `two_pi_closure` - kept for version compatibility, not part of
    the core loop. -/
theorem two_pi_closure_via_offset :
    tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 := by
  rw [reactive_is_pi_offset]
  simp [tickPhaseFactor]

/-- Global plane orientation induced by `null` ordinality (`±1`, caller supplied). -/
structure NullOrdinality where
  sign : Int
  valid : sign = 1 ∨ sign = -1

def NullOrdinality.flip (o : NullOrdinality) : NullOrdinality where
  sign := -o.sign
  valid := by
    rcases o.valid with h | h
    · right; simp [h]
    · left; simp [h]

/-- `tickPhaseFactor` multiplied by `null` ordinality `±1`. -/
noncomputable def orientedTickPhaseFactor (o : NullOrdinality) (t : TickPhase) : ℂ :=
  (o.sign : ℂ) * tickPhaseFactor t

/-- With `o.sign=±1`, `proactive + reactive` cancels under `o`, not just under `null`. -/
theorem oriented_two_pi_closure (o : NullOrdinality) :
    orientedTickPhaseFactor o .proactive + orientedTickPhaseFactor o .reactive = 0 := by
  unfold orientedTickPhaseFactor
  calc
    (o.sign : ℂ) * tickPhaseFactor .proactive + (o.sign : ℂ) * tickPhaseFactor .reactive =
        (o.sign : ℂ) * (tickPhaseFactor .proactive + tickPhaseFactor .reactive) := by ring
    _ = 0 := by rw [two_pi_closure]; simp

/-- Flipping `null` ordinality inverts the signed phase for every point in `ℂ`. -/
theorem null_flip_inverts_plane (o : NullOrdinality) (t : TickPhase) (s : ℂ) :
    orientedTickPhaseFactor o.flip t * s = -(orientedTickPhaseFactor o t * s) := by
  rcases o.valid with h | h <;>
    simp [orientedTickPhaseFactor, NullOrdinality.flip, h]

/--
  Conditional quadrature carrier: `0.5.0` `GroundedCarrier` + caller-supplied
  zeroth-prime anchor `p₀`, active prime `p_k`, and `null` orientation. No `p₀`
  value, no invented prime convention, no concrete `FoldedCarrier`, no `rendered`.
-/
structure QuadratureGroundedCarrier extends GroundedCarrier where
  p₀         : ℕ
  p_k        : ℕ
  prime_p₀   : Nat.Prime p₀
  prime_p_k  : Nat.Prime p_k
  distinct   : p₀ ≠ p_k
  ordinality : NullOrdinality

/-- Checked `p₀`, `p_k` primes + `p₀≠p_k` imply `Nat.Coprime`; no orthogonality claim. -/
theorem quadrature_primes_orthogonal (c : QuadratureGroundedCarrier) :
    Nat.Coprime c.p₀ c.p_k :=
  (Nat.coprime_primes c.prime_p₀ c.prime_p_k).mpr c.distinct

/-- `0.6.0` zone input. -/
def ZoneInput (s : ℂ) : Prop :=
  IsAssumedTrue s ∨ IsVerifiedPrivate s

/-- `0.6.0` + `s.im≥0`, `0<re` derivations, kept separate from `h_closure`. -/
theorem zone_input_positive (s : ℂ) (h_zone : ZoneInput s) : 0 < s.re := by
  rcases h_zone with h | h
  · exact h.1
  · have h42 : 42 ≤ s.re := h.1
    linarith

theorem zone_input_nonneg_im (s : ℂ) (h_zone : ZoneInput s) : 0 ≤ s.im := by
  rcases h_zone with h | h
  · exact h.2.2
  · exact h.2

/--
  Conditional `0.7.0` theorem. Preserves `0.6.0` hypotheses `0 < s.re`, `s.im ≥ 0`
  and `AssumedTrue` / `VerifiedPrivate`, and uses checked `0.5.0` `GroundedCarrier`
  fields `calibrated`, `reflect_swaps`. The **only new analytic link** is explicit
  `h_closure`, `(phase proactive + phase reactive = 0) → s.re = 1 / 2`.
  `two_pi_closure` proves antecedent, not `h_closure`. `h_closure` is not a proof
  of `H_bridge`, `H_zero_symmetry`, `H_pos`, `H_cal`, rendered, verified target,
  `riemann_invariance_42i`, `rendered`, or RH. It remains conditional.
-/
theorem quadrature_invariance_conditional
    (c : QuadratureGroundedCarrier)
    (s : ℂ)
    (h_re : 0 < s.re)
    (h_im : 0 ≤ s.im)
    (h_zone : ZoneInput s)
    (h_closure :
      tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) :
    s.re = 1 / 2 :=
  h_closure two_pi_closure

/-- Same theorem with `0.6.0` zone hypotheses derived from `h_zone`. -/
theorem quadrature_invariance_conditional_of_zone
    (c : QuadratureGroundedCarrier)
    (s : ℂ)
    (h_zone : ZoneInput s)
    (h_closure :
      tickPhaseFactor .proactive + tickPhaseFactor .reactive = 0 → s.re = 1 / 2) :
    s.re = 1 / 2 :=
  quadrature_invariance_conditional c s (zone_input_positive s h_zone) (zone_input_nonneg_im s h_zone) h_zone h_closure

/-- The parity formula: an `n`-fold half-turn is the sign `(-1)^n` - `1` is the
    half turn, `2` is the full turn (the period), and the parity of `n` is the
    value of the rotation. -/
theorem exp_nat_mul_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * Real.pi * Complex.I) = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, add_mul, Complex.exp_add, ih, pow_succ]
    have h1 : Complex.exp (1 * Real.pi * Complex.I) = -1 := by
      rw [one_mul]
      exact Complex.exp_pi_mul_I
    rw [h1]

/-- The sixth clock contains the half-turn: three steps of the sixth root is the
    `π` rotation. With `Z/6 ≅ Z/2 × Z/3`, the 2-torsion is our parity frame and the
    3-torsion is the cubic multiplier's home. -/
theorem sixth_clock_three : (Complex.exp (Real.pi / 3 * Complex.I)) ^ 3 = -1 := by
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (Real.pi / 3 * Complex.I) = Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- ...and six steps return: the full period. -/
theorem sixth_clock_six : (Complex.exp (Real.pi / 3 * Complex.I)) ^ 6 = 1 := by
  rw [← Complex.exp_nat_mul]
  have h : (6 : ℕ) * (Real.pi / 3 * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

end FortyTwoI.Quadrature
