/-
# A power of two rotated by Euler's identity

Euler's identity `exp (π · i) = −1` used as the exponent of `2` gives
`2 ^ exp (π · i) = 2⁻¹ = 1 / 2`, the nominal axis `Re = 1 / 2` of 42i.
At that point `Wobble = 0` and `Departure = 0`, so the coordinate at which
`RhStatement` asks every nontrivial zero to sit is `2 ^ exp (π · i)`.

This is a coordinate identity, **not** a proof of `RhStatement`: it does not
show that nontrivial zeros actually have real part `1 / 2`.
-/

import FortyTwoI.Analytic
import FortyTwoI.Plane
import FortyTwoI.WobbleBridge
import FortyTwoI.QuarterTurn
import FortyTwoI.Analytic.LiConverse

open Real Complex FortyTwoI.Analytic FortyTwoI.Analytic.LiConverse FortyTwoI.QuarterTurn

namespace FortyTwoI.Analytic.EulerTwo

/-- The Euler rotation exponent: `exp (π · i) = −1`. -/
theorem euler_rotation : Complex.exp (Real.pi * Complex.I) = (-1 : ℂ) :=
  Complex.exp_pi_mul_I

/-- A power of two rotated around Euler's identity lands on `1 / 2`. -/
theorem two_pow_euler_id_eq_half : (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) = 1 / 2 := by
  rw [euler_rotation]
  norm_num [Complex.cpow_neg]

/-- Zero wobble at `2 ^ exp (π · i)`. -/
theorem wobble_two_pow_euler_id_zero :
    FortyTwoI.Analytic.Wobble ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) = 0 := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Analytic.Wobble
  norm_num

/-- Zero departure at `2 ^ exp (π · i)`. -/
theorem departure_two_pow_euler_id_zero :
    FortyTwoI.Analytic.Departure ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) = 0 := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Analytic.Departure
  norm_num

/-- The nominal axis is fixed by the half-turn reflection at `2 ^ exp (π · i)`. -/
theorem lineReflect_two_pow_euler_id :
    FortyTwoI.Plane.reflect ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) =
      (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) := by
  rw [two_pow_euler_id_eq_half]
  unfold FortyTwoI.Plane.reflect
  norm_num

/-- The nominal point is fixed by the Klein tumble. -/
theorem kleinTumble_two_pow_euler_id :
    FortyTwoI.ConjugateWaveClosure.kleinTumble
      ((2 : ℂ) ^ Complex.exp (Real.pi * Complex.I)) =
      (2 : ℂ) ^ Complex.exp (Real.pi * Complex.I) := by
  rw [two_pow_euler_id_eq_half]
  rw [FortyTwoI.ConjugateWaveClosure.kleinTumble_eq]
  have hstar : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal ((1 / 2 : ℝ))
  rw [hstar]
  norm_num


/-- Half of Euler's rotation is the quarter turn: `exp (π·i/2) = i`, where
    `cos (π/2) = 0`. -/
theorem half_euler_rotation : Complex.exp (Real.pi * Complex.I / 2) = Complex.I := by
  rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

theorem cos_half_euler_zero : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two

/-- At a `cos = 0` quarter turn on the unit circle, the Li pair contribution is
    `2` — its maximal positive value, the opposite of the negative-dominance
    condition `cos (n·arg z) ≥ 1/2`. -/
theorem liPair_re_eq_two_of_cos_zero {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ}
    (hcos : Real.cos ((n : ℝ) * Complex.arg z) = 0) : (liPair z n).re = 2 := by
  rw [liPair_def, inv_pow, liPair_re_eq, re_pow_eq_norm_pow_mul_cos, hz]
  norm_num [hcos]

theorem zeta6_cos : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three

theorem zeta6_half :
    (Complex.exp (Real.pi * Complex.I / 3) + Complex.exp (-(Real.pi * Complex.I / 3))) / 2 = 1 / 2 := by
  have hconj : (starRingEnd ℂ) (Complex.exp ((Real.pi / 3) * Complex.I)) =
      Complex.exp (-(Real.pi / 3) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    have hdiv : ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) := by norm_num
    rw [map_mul, hdiv, Complex.conj_ofReal (Real.pi / 3)]
    simp
  rw [show Real.pi * Complex.I / 3 = (Real.pi / 3) * Complex.I by ring]
  rw [show -((Real.pi / 3) * Complex.I) = (-(Real.pi / 3)) * Complex.I by ring, ← hconj]
  rw [Complex.add_conj]
  have hdivC : ((Real.pi : ℂ) / 3) = ((Real.pi / 3 : ℝ) : ℂ) := by norm_num
  have hexp_re : (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)).re = 1 / 2 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos (Real.pi / 3), ← Complex.ofReal_sin (Real.pi / 3)]
    simp [Real.cos_pi_div_three]
  rw [hdivC, hexp_re]
  norm_num

theorem no_fold_gt_two_preserves_strip {a b : ℂ} {n : ℕ} (hnpos : 0 < n)
    (hn : a ^ n = 1) (h2 : a ^ 2 ≠ 1) :
    ¬ ∀ s : ℂ, inStrip s → inStrip (affine a b s) := by
  intro h
  have him : a.im ≠ 0 := by
    intro him0
    have ha : a = (a.re : ℂ) := by apply Complex.ext <;> simp [him0]
    have hrpow : |a.re| ^ n = 1 := by
      have hcast : ((a.re ^ n : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_pow, ← ha, hn]
      have hreal : a.re ^ n = 1 := Complex.ofReal_injective hcast
      rw [← abs_pow, hreal, abs_one]
    have habs : |a.re| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) hnpos.ne').mp hrpow
    rcases le_total 0 a.re with hnonneg | hneg
    · have hre : a.re = 1 := by rwa [abs_of_nonneg hnonneg] at habs
      exact h2 (by rw [ha, hre]; norm_num)
    · have hre : a.re = -1 := by linarith [abs_of_nonpos hneg]
      exact h2 (by rw [ha, hre]; norm_num)
  by_cases himpos : 0 < a.im
  · let t : ℝ := (a.re * (1/2 : ℝ) + b.re - 2) / a.im
    let s : ℂ := ((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs : inStrip s := by
      constructor <;> simp [s]
      norm_num
    have hre : (affine a b s).re = a.re * (1/2 : ℝ) + b.re - a.im * t := by
      simp [affine, s, Complex.mul_re, Complex.add_re]
      ring
    have hbig : (affine a b s).re = 2 := by
      rw [hre]
      dsimp [t]
      field_simp [him]
      ring
    have hlt := (h _ hs).2
    rw [hbig] at hlt
    norm_num at hlt
  · have himneg : a.im < 0 := lt_of_le_of_ne (le_of_not_gt himpos) him
    let t : ℝ := (a.re * (1/2 : ℝ) + b.re + 1) / a.im
    let s : ℂ := ((1/2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hs : inStrip s := by
      constructor <;> simp [s]
      norm_num
    have hre : (affine a b s).re = a.re * (1/2 : ℝ) + b.re - a.im * t := by
      simp [affine, s, Complex.mul_re, Complex.add_re]
      ring
    have hsmall : (affine a b s).re = -1 := by
      rw [hre]
      dsimp [t]
      field_simp [him]
      ring
    have hpos := (h _ hs).1
    rw [hsmall] at hpos
    norm_num at hpos

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false in
theorem strip_symm_of_re_formula {a : ℝ} {f : ℂ → ℂ}
    (hf : ∀ s : ℂ, (f s).re = 2 * a - s.re) :
    (∀ s : ℂ, inStrip s → inStrip (f s)) ↔ a = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2a : 2 * a < 1 := by linarith
      let ε : ℝ := (1 - 2 * a) / 2
      have hεpos : 0 < ε := by dsimp [ε]; linarith
      by_cases hε1 : ε < 1
      · let s : ℂ := ((1 - ε : ℝ) : ℂ)
        have hs : inStrip s := by
          constructor <;> simp [s] <;> linarith
        have hle := (h _ hs).1
        rw [hf] at hle
        dsimp [s] at hle
        dsimp [ε] at hle
        linarith
      · let s : ℂ := ((1 / 2 : ℝ) : ℂ)
        have hs : inStrip s := by constructor <;> simp [s] <;> norm_num
        have hle := (h _ hs).1
        rw [hf] at hle
        dsimp [s] at hle
        dsimp [ε] at hε1
        linarith
    · have h2a : 1 < 2 * a := by linarith
      let ε : ℝ := (2 * a - 1) / 2
      have hεpos : 0 < ε := by dsimp [ε]; linarith
      by_cases hε1 : ε < 1
      · let s : ℂ := (ε : ℂ)
        have hs : inStrip s := by
          constructor <;> simp [s] <;> linarith
        have hlt := (h _ hs).2
        rw [hf] at hlt
        dsimp [s] at hlt
        dsimp [ε] at hlt
        linarith
      · let s : ℂ := ((1 / 2 : ℝ) : ℂ)
        have hs : inStrip s := by constructor <;> simp [s] <;> norm_num
        have hlt := (h _ hs).2
        rw [hf] at hlt
        dsimp [s] at hlt
        dsimp [ε] at hε1
        linarith
  · intro ha s hs
    constructor <;> rw [hf, ha] <;> linarith [hs.1, hs.2]

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false in
theorem seam_7_13_not_strip_symm {f : ℂ → ℂ}
    (hf : ∀ s : ℂ, (f s).re = (14 / 13 : ℝ) - s.re) :
    ¬ ∀ s : ℂ, inStrip s → inStrip (f s) := by
  intro h
  let s : ℂ := ((1 / 100 : ℝ) : ℂ)
  have hs : inStrip s := by constructor <;> simp [s] <;> norm_num
  have hlt := (h _ hs).2
  rw [hf] at hlt
  dsimp [s] at hlt
  norm_num at hlt


/-- Opposing tan phases cancel identically, so a pair of opposite rotations
    carries no zero-locus information by itself. -/
theorem opposing_tans_cancel (x : ℝ) : Real.tan x + Real.tan (-x) = 0 := by
  rw [Real.tan_neg, add_neg_cancel]

/-- Rotating by `e` instead of `4` does not put `tan = 1`: `tan (π/e) ≠ 1`. -/
theorem tan_pi_div_e_ne_one : Real.tan (Real.pi / Real.exp 1) ≠ 1 := by
  intro h
  have hlt : -(Real.pi / 2) < Real.pi / Real.exp 1 := by
    have : 0 < Real.pi / Real.exp 1 := div_pos Real.pi_pos (Real.exp_pos 1)
    linarith [Real.pi_pos]
  have hgt : Real.pi / Real.exp 1 < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
    have he : 2 < Real.exp 1 := Real.exp_one_gt_two
    nlinarith [Real.pi_pos]
  have harctan := congrArg Real.arctan (h.trans Real.tan_pi_div_four.symm)
  rw [Real.arctan_tan hlt hgt,
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at harctan
  have heq : Real.exp 1 = 4 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at harctan
    linarith
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  linarith

end FortyTwoI.Analytic.EulerTwo


