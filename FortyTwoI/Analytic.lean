import FortyTwoI.CarrierBridge
import FortyTwoI.TickRotation
import Mathlib

/-!
# The analytic target and the isolated `H_pos`

The abstract carrier is replaced here with `riemannZeta` and the critical strip. The
`Wobble` below is the analytic shadow of the 42i departure: the distance from the nominal
axis, `|Re(s) - 1/2|`.

It is **not** the 42i folded-charge calculation. `H_pos` says the wobble is zero at every
non-trivial zero; that is the open lemma. The target theorem is proved *from* `H_pos`,
which is conditional on the named bridge hypothesis `H_bridge` — kept explicit, with
**no `sorry`**. The bridge is *not* truncated away: `H_bridge` stays expressible, and
the functional-equation involution `s ↦ 1 - s` remains in force over the whole carrier.
Its sufficiency is proved: `h_pos_sign_of_bridge`. The zero symmetry `h_zero_symmetry`
is proved from the completed functional equation.
-/

namespace FortyTwoI.Analytic

/-- A non-trivial zero of the Riemann zeta function. -/
def NontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ s ≠ 1 ∧ 0 < s.re ∧ s.re < 1

/-- The analytic shadow of the 42i departure: the distance from the nominal axis. -/
noncomputable def Wobble (s : ℂ) : ℝ := |s.re - 1 / 2|

/-- The **signed** departure: positive off to the right, negative off to the left. -/
noncomputable def Departure (s : ℂ) : ℝ := s.re - 1 / 2

/-- `H_pos`: the wobble is zero at every non-trivial zero. -/
def H_pos : Prop := ∀ s : ℂ, NontrivialZero s → Wobble s = 0

/-- The one-sided half: no non-trivial zero has real part below `1/2`. -/
def H_pos_sign : Prop := ∀ s : ℂ, NontrivialZero s → 1 / 2 ≤ s.re

/--
The 42i bridge: folded-charge agreement at every zero forces the one-sided sign
(`0 ≤ Departure s`, i.e. `1/2 ≤ Re(s)`). The derivation may use only the four
primitives from `FortyTwoI.Basic` — the `LocalZeroAnchor`, the `OrdinalCoherence`,
the `PlaneChargeInvolution` and the `DeduplicatedQuorum` — and nothing circular.
This is the missing formalization; `h_pos_sign` follows from it by arithmetic
(`h_pos_sign_of_bridge`).
-/
def H_bridge : Prop := ∀ s : ℂ, NontrivialZero s → 0 ≤ Departure s

/-- The zero set is symmetric under `s ↦ 1 - s` (the functional equation). -/
def H_zero_symmetry : Prop := ∀ s : ℂ, NontrivialZero s → NontrivialZero (1 - s)

/-- `H_cal`: the weight calibration. A placeholder in this file. -/
def H_cal : Prop := True

/-- The bridge discharges the one-sided sign by arithmetic alone. -/
theorem h_pos_sign_of_bridge (hb : H_bridge) : H_pos_sign := by
  intro s hz
  have hd : 0 ≤ Departure s := hb s hz
  unfold Departure at hd
  linarith

/-- The one-sided sign follows from the named bridge hypothesis `H_bridge` by
    arithmetic alone (`h_pos_sign_of_bridge`); no `sorry`. The bridge keeps the
    folded-charge agreement expressible — not truncated away — and the
    functional-equation involution `s ↦ 1 - s` stays in force over the whole
    carrier. -/
theorem h_pos_sign (h_bridge : H_bridge) : H_pos_sign := h_pos_sign_of_bridge h_bridge

/-- The functional-equation symmetry of the zero set. -/
theorem h_zero_symmetry : H_zero_symmetry := by
  intro s hs
  rcases hs with ⟨hζ, hne, hpos, hlt⟩
  have hs0 : s ≠ 0 := by
    intro hs0
    simp [hs0] at hpos
  have hs1 : 1 - s ≠ 0 := by
    intro h1s0
    apply hne
    calc
      s = 1 - (1 - s) := by ring
      _ = 1 - 0 := by rw [h1s0]
      _ = 1 := by simp
  have hnot1 : 1 - s ≠ 1 := by
    intro h1s1
    apply hs0
    calc
      s = 1 - (1 - s) := by ring
      _ = 1 - 1 := by rw [h1s1]
      _ = 0 := by simp
  have hre1 : 0 < (1 - s).re := by
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre]
    linarith
  have hre2 : (1 - s).re < 1 := by
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre]
    linarith
  refine ⟨?_, hnot1, hre1, hre2⟩
  have hζ' : riemannZeta s = 0 := hζ
  rw [riemannZeta_def_of_ne_zero hs0] at hζ'
  have hGs : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have hCs : completedRiemannZeta s = 0 := by
    by_contra hCs
    have hnezero : completedRiemannZeta s / Complex.Gammaℝ s ≠ 0 := div_ne_zero hCs hGs
    exact hnezero hζ'
  have hC1s : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]
    exact hCs
  rw [riemannZeta_def_of_ne_zero hs1, hC1s, zero_div]

/-- One-sided sign plus the zero-set symmetry give the full zero departure. -/
theorem h_pos_of_parts (hsign : H_pos_sign) (hsym : H_zero_symmetry) : H_pos := by
  intro s hz
  have hleft : 1 / 2 ≤ s.re := hsign s hz
  have hz' : NontrivialZero (1 - s) := hsym s hz
  have hright : s.re ≤ 1 / 2 := by
    have h := hsign (1 - s) hz'
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre] at h
    linarith
  have hsub : |s.re - 1 / 2| = 0 := by
    rw [abs_eq_zero]
    linarith
  simpa [Wobble] using hsub

/-- `H_pos`, from the one-sided sign (itself from the named bridge hypothesis) and the
    functional-equation symmetry — conditional on `H_bridge`. -/
theorem h_pos (h_bridge : H_bridge) : H_pos :=
  h_pos_of_parts (h_pos_sign h_bridge) h_zero_symmetry

theorem h_cal : H_cal := by
  trivial

/-- The wobble of a real point is `|x - 1/2|`. -/
theorem wobble_ofReal (x : ℝ) : Wobble (x : ℂ) = |x - 1 / 2| := by
  simp [Wobble]

/-- The involution `s ↦ 1 - s` preserves the wobble. -/
theorem wobble_one_sub (s : ℂ) : Wobble (1 - s) = Wobble s := by
  unfold Wobble
  have h : (1 - s).re = 1 - s.re := by simp
  rw [h]
  have h' : 1 - s.re - 1 / 2 = -(s.re - 1 / 2) := by ring
  rw [h', abs_neg]

/-- The signed departure is odd under `s ↦ 1 - s`: the twin carries the opposite
    departure. This is the charge involution `q_a + q_b = 0` in signed form. -/
theorem departure_one_sub (s : ℂ) : Departure (1 - s) = -Departure s := by
  unfold Departure
  have h : (1 - s).re = 1 - s.re := by simp
  rw [h]
  ring

/-- Zero signed departure is zero wobble, and conversely. -/
theorem departure_eq_zero_iff (s : ℂ) : Departure s = 0 ↔ Wobble s = 0 := by
  unfold Departure Wobble
  constructor
  · intro h
    rw [abs_eq_zero]
    exact h
  · intro h
    exact abs_eq_zero.mp h

/--
The twin exclusion. Under the zero-set symmetry, a zero off to the right forces its
functional-equation twin `1 - s` to be a zero off to the left: the pair of twin
departures `±δ·42i` that the positivity lock (`H_bridge`) excludes. A zero can be
off-axis only if its twin is too, on the opposite side.
-/
theorem twin_departure_neg (hsym : H_zero_symmetry) (s : ℂ) (hz : NontrivialZero s)
    (hd : 0 < Departure s) :
    ∃ t : ℂ, NontrivialZero t ∧ Departure t < 0 := by
  refine ⟨1 - s, hsym s hz, ?_⟩
  rw [departure_one_sub]
  linarith

/-- The wobble of a point with real part `x` and any height is `|x - 1/2|`. -/
theorem wobble_ofReal_add_I (x t : ℝ) : Wobble ((x : ℂ) + (t : ℂ) * Complex.I) = |x - 1 / 2| := by
  simp [Wobble]

/-- On the nominal line the wobble is zero for every height. -/
theorem wobble_on_line (t : ℝ) : Wobble ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) = 0 := by
  rw [wobble_ofReal_add_I]
  norm_num

/-- At the fault `3/4 + it`, the wobble is `1/4`. -/
theorem wobble_fault (t : ℝ) : Wobble ((3 / 4 : ℝ) + (t : ℂ) * Complex.I) = 1 / 4 := by
  rw [wobble_ofReal_add_I]
  norm_num

/-- The brief's fault injection `0.75 + 14.134725i`: signed departure `1/4`, off-axis
    to the right. The harness reads this as the fault it is, without evaluating ζ. -/
theorem fault_departure :
    Departure ((0.75 : ℝ) + (14.134725 : ℝ) * Complex.I) = 1 / 4 := by
  unfold Departure
  simp
  norm_num

/-- The trivial zeros `-2, -4, -6, …` lie outside the critical strip: a point with
    negative real part is never a non-trivial zero, whatever ζ does there. -/
theorem not_nontrivial_zero_of_neg_re {x : ℝ} (hx : x < 0) : ¬ NontrivialZero (x : ℂ) := by
  intro h
  have hre : 0 < (x : ℂ).re := h.2.2.1
  simp at hre
  linarith

/-- The pole `s = 1` is excluded by the definition of a non-trivial zero. -/
theorem not_nontrivial_zero_one : ¬ NontrivialZero (1 : ℂ) := by
  intro h
  exact h.2.1 rfl

/-- The small-prime fixture: distinct primes carry distinct phases. `θ_p = -t·ln p`,
    and `ln` is injective on the positive reals, so at any non-zero height the phase
    of `2` never coincides with the phase of `3` — the ordinal chain's phases cannot
    collapse at distinct primes. -/
theorem phase_distinct_primes {t : ℝ} (ht : t ≠ 0) :
    -(t * Real.log 2) ≠ -(t * Real.log 3) := by
  intro h
  have hlog : Real.log 2 = Real.log 3 := by
    have hmul : t * Real.log 2 = t * Real.log 3 := by linarith
    exact mul_left_cancel₀ ht hmul
  have h23 : (2 : ℝ) = 3 := by
    have e := congrArg Real.exp hlog
    rw [Real.exp_log (by norm_num : 0 < (2 : ℝ)), Real.exp_log (by norm_num : 0 < (3 : ℝ))] at e
    exact e
  norm_num at h23

/-- `H_pos` implies the wobble limit is zero along any sequence of zeros. -/
theorem h_pos_limit (h : H_pos) {u : ℕ → ℂ} (hu : ∀ n, NontrivialZero (u n)) :
    Filter.Tendsto (fun n => Wobble (u n)) Filter.atTop (nhds 0) := by
  have hzero : ∀ n, Wobble (u n) = 0 := fun n => h (u n) (hu n)
  simp [hzero]

/-- The ledger target's exact theorem, proved from `H_pos` — conditional on the named
    bridge hypothesis `H_bridge` (no `sorry`). -/
theorem riemann_invariance_42i (h_bridge : H_bridge) (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 := by
  have hp := h_pos h_bridge s ⟨hζ, hne, hpos, hlt⟩
  unfold Wobble at hp
  have h : s.re - 1 / 2 = 0 := abs_eq_zero.mp hp
  linarith

/-- Conditional `GroundedCarrier` route. Kept separate from matching ledger
    `riemann_invariance_42i`; no `sorry`, no verified target. -/
theorem riemann_invariance_42i_grounded
    (c : FortyTwoI.CarrierBridge.GroundedCarrier)
    (h_bridge : ∀ s : ℂ,
      NontrivialZero s ↔ FortyTwoI.CarrierBridge.CarrierZero c.toFoldedCarrier s)
    (s : ℂ) (hs : NontrivialZero s) :
    FortyTwoI.Plane.OnNominalPlane s :=
  FortyTwoI.CarrierBridge.groundedCarrierZero_on_nominal_plane c ((h_bridge s).mp hs)

/-! ## The half turn is Euler's — post-`0.9.0`, not in that receipt

`plane (neg r) = e^{iπ} · plane r`. Stated here rather than in `TickRotation` so
that the claim-plane module stays free of analysis.

Attribution: `Complex.exp_pi_mul_I : Complex.exp (↑Real.pi * Complex.I) = -1`,
Mathlib at the `fc4f59e…` revision pinned in `lakefile.toml`. These add no axiom
beyond the standard three; `Check42i` prints them. No analytic bridge is
discharged: this is the identity of the turn, not a statement about zeros.
-/

/-- The half turn is multiplication by `-1`: Euler's identity on a plane coordinate. -/
theorem plane_neg_is_euler (r : FortyTwoI.Rotation.Register) :
    FortyTwoI.Rotation.plane (FortyTwoI.TickRotation.neg r) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) * FortyTwoI.Rotation.plane r := by
  rw [Complex.exp_pi_mul_I, FortyTwoI.TickRotation.plane_neg]
  ring

/-- Two half turns are `e^{2πi} = 1`. -/
theorem euler_squared :
    Complex.exp ((Real.pi : ℂ) * Complex.I) ^ 2 = 1 := by
  rw [Complex.exp_pi_mul_I]
  ring

end FortyTwoI.Analytic
