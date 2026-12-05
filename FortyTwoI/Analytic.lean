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

/-- `H_cal`: the weight calibration. A placeholder in this file. -/
def H_cal : Prop := True

/-- The open positivity lemma. The `sorry` is the gap. -/
theorem h_pos : H_pos := by
  sorry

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

/-- The pole `s = 1` has wobble `1/2`. -/
theorem wobble_pole : Wobble (1 : ℂ) = 1 / 2 := by
  rw [wobble_ofReal]
  norm_num

/-- A trivial zero, `s = -2`, has wobble `5/2`. -/
theorem wobble_trivial : Wobble (-2 : ℂ) = 5 / 2 := by
  rw [wobble_ofReal]
  norm_num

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
  have : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
  simpa [hzero] using this

/-- The ledger target's exact theorem, proved from `H_pos`. -/
theorem riemann_invariance_42i (s : ℂ)
    (hζ : riemannZeta s = 0) (hne : s ≠ 1)
    (hpos : 0 < s.re) (hlt : s.re < 1) : s.re = 1 / 2 := by
  have hp := h_pos s ⟨hζ, hne, hpos, hlt⟩
  unfold Wobble at hp
  have h : s.re - 1 / 2 = 0 := abs_eq_zero.mp hp
  linarith

end FortyTwoI.Analytic
