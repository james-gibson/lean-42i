import FortyTwoI.Analytic

/-!
# Ring 0/1 ↔ Ring 3 wobble bridge (vanishing vs. Li-modulus wobble)

Self-contained, zero-`sorry` bridge between the two wobble conventions:

- `Wobble_0 s = |s.re − 1/2|` is the **vanishing** geometric wobble (Ring 0/1):
  `Wobble_0 s = 0 ↔ s.re = 1/2` (`wobble_0_eq_zero_iff`), definitionally the same
  as `FortyTwoI.Analytic.Wobble` (`Wobble_0_eq_analytic_Wobble`).
- `Wobble_Li s = ‖1 − 1/s‖` is the **non-vanishing** Li-modulus wobble (Ring 3):
  `Wobble_Li s = 1 ↔ s.re = 1/2` for `s ≠ 0` (`wobble_Li_eq_one_iff`).
- `wobble_0_eq_zero_iff_wobble_Li_eq_one` connects them exactly.
- Off-line signs: `Wobble_Li s > 1` for `s.re < 1/2` (`one_lt_wobble_Li_of_re_lt_half`)
  and `Wobble_Li s < 1` for `s.re > 1/2` (`wobble_Li_lt_one_of_half_lt_re`), so the
  mirror partner `1 − s` of an off-line pair `s` on the right is the one with Li
  modulus strictly above 1.

All statements are pure complex arithmetic; no `H_pos_sign`, no `H_bridge`, no RH.
-/

namespace FortyTwoI

/-- Vanishing geometric wobble: equals 0 iff `s.re = 1/2`. -/
noncomputable def Wobble_0 (s : ℂ) : ℝ := |s.re - 1 / 2|

/-- Non-vanishing Li-modulus wobble: equals 1 iff `s.re = 1/2` (for `s ≠ 0`). -/
noncomputable def Wobble_Li (s : ℂ) : ℝ := ‖(1 : ℂ) - 1 / s‖

/-- `Wobble_0` is definitionally the analytic wobble of `FortyTwoI.Analytic`. -/
theorem Wobble_0_eq_analytic_Wobble (s : ℂ) :
    Wobble_0 s = FortyTwoI.Analytic.Wobble s := rfl

/-- Vanishing wobble is 0 iff `s` lies on the critical line `Re(s) = 1/2`. -/
lemma wobble_0_eq_zero_iff (s : ℂ) :
    Wobble_0 s = 0 ↔ s.re = 1 / 2 := by
  unfold Wobble_0
  simp [sub_eq_zero]

/-- Core complex norm identity: for `s ≠ 0`, `‖1 - 1/s‖ = 1 ↔ Re(s) = 1/2`. -/
lemma wobble_Li_eq_one_iff {s : ℂ} (hs : s ≠ 0) :
    Wobble_Li s = 1 ↔ s.re = 1 / 2 := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by
    field_simp [hs]
  rw [h1, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hs)]
  -- Compare squared norms: ‖s - 1‖² = ‖s‖² ↔ s.re = 1/2
  have hsq : ‖s - 1‖ = ‖s‖ ↔ ‖s - 1‖ ^ 2 = ‖s‖ ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h
      nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  rw [hsq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im]
  constructor <;> intro h <;> linarith

/-- Bridge lemma connecting the vanishing Ring 0/1 wobble to the
    non-vanishing Ring 3 Li-modulus wobble. -/
theorem wobble_0_eq_zero_iff_wobble_Li_eq_one {s : ℂ} (hs : s ≠ 0) :
    Wobble_0 s = 0 ↔ Wobble_Li s = 1 := by
  rw [wobble_0_eq_zero_iff, wobble_Li_eq_one_iff hs]

/-- For `Re(s) < 1/2` (and `s ≠ 0`), the Li modulus strictly exceeds 1. -/
lemma one_lt_wobble_Li_of_re_lt_half {s : ℂ} (hs : s ≠ 0) (hre : s.re < 1 / 2) :
    1 < Wobble_Li s := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by field_simp [hs]
  rw [h1, norm_div, one_lt_div (norm_pos_iff.mpr hs)]
  have hsq : ‖s‖ ^ 2 < ‖s - 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (s - 1), norm_nonneg s]

/-- Sign counterpart: for `Re(s) > 1/2`, `Wobble_Li s < 1`; hence the mirror
    `1 - s` (with `Re(1 - s) < 1/2`) is the partner whose Li modulus exceeds 1. -/
lemma wobble_Li_lt_one_of_half_lt_re {s : ℂ} (hs : s ≠ 0) (hre : 1 / 2 < s.re) :
    Wobble_Li s < 1 := by
  unfold Wobble_Li
  have h1 : (1 : ℂ) - 1 / s = (s - 1) / s := by field_simp [hs]
  rw [h1, norm_div, div_lt_one (norm_pos_iff.mpr hs)]
  have hsq : ‖s - 1‖ ^ 2 < ‖s‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (s - 1), norm_nonneg s]

end FortyTwoI
