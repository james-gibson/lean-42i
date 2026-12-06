import Mathlib

/-!
# The analytic target and the isolated `H_pos`

The abstract carrier is replaced here with `riemannZeta` and the critical strip. The
`Wobble` below is the analytic shadow of the 42i departure: the distance from the nominal
axis, `|Re(s) - 1/2|`.

It is **not** the 42i folded-charge calculation. `H_pos` says the wobble is zero at every
non-trivial zero; that is the open lemma. The target theorem is proved *from* `H_pos`, so
the only `sorry` is in `h_pos`. The 42i derivation — why the folded charges force the
wobble to zero — is the missing bridge.
-/

namespace FortyTwoI.Analytic

/-- A non-trivial zero of the Riemann zeta function. -/
def NontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ s ≠ 1 ∧ 0 < s.re ∧ s.re < 1

/-- The analytic shadow of the 42i departure: the distance from the nominal axis. -/
noncomputable def Wobble (s : ℂ) : ℝ := |s.re - 1 / 2|

/-- `H_pos`: the wobble is zero at every non-trivial zero. -/
def H_pos : Prop := ∀ s : ℂ, NontrivialZero s → Wobble s = 0

/-- The one-sided half: no non-trivial zero has real part below `1/2`. -/
def H_pos_sign : Prop := ∀ s : ℂ, NontrivialZero s → 1 / 2 ≤ s.re

/-- The zero set is symmetric under `s ↦ 1 - s` (the functional equation). -/
def H_zero_symmetry : Prop := ∀ s : ℂ, NontrivialZero s → NontrivialZero (1 - s)

/-- `H_cal`: the weight calibration. A placeholder in this file. -/
def H_cal : Prop := True

/-- The one-sided sign. This is the hard analytic half. -/
theorem h_pos_sign : H_pos_sign := by
  sorry

/-- The functional-equation symmetry of the zero set. -/
theorem h_zero_symmetry : H_zero_symmetry := by
  sorry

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

/-- `H_pos`, from the two parts. -/
theorem h_pos : H_pos := h_pos_of_parts h_pos_sign h_zero_symmetry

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

/-- `H_pos` implies the wobble limit is zero along any sequence of zeros. -/
theorem h_pos_limit (h : H_pos) {u : ℕ → ℂ} (hu : ∀ n, NontrivialZero (u n)) :
    Filter.Tendsto (fun n => Wobble (u n)) Filter.atTop (nhds 0) := by
  have hzero : ∀ n, Wobble (u n) = 0 := fun n => h (u n) (hu n)
  simp [hzero]

/-- The ledger target's exact theorem, proved from `H_pos`. -/
theorem riemann_invariance_42i (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 := by
  have hp := h_pos s ⟨hζ, hne, hpos, hlt⟩
  unfold Wobble at hp
  have h : s.re - 1 / 2 = 0 := abs_eq_zero.mp hp
  linarith

end FortyTwoI.Analytic
